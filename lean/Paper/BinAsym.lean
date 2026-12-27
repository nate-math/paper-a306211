module

public import Paper.Ratios

@[expose] public section

/-! Relative asymptotics at a biased cutoff on either side of the center. -/

open Real Finset Filter Topology
open scoped goldenRatio
noncomputable section
namespace RunAppend

theorem full_sum (b : ℕ) : partialB b b = 2^b := by
  rw [partialB,parts,Nat.sum_range_choose]
  push_cast; rfl

theorem full_variance (b : ℕ) :
    ∑ i ∈ range (b+1), (2*(i:ℝ)-b)^2 * (b.choose i:ℝ) = (b:ℝ)*2^b := by
  have h₁ := first_identity b b
  have h₂ := moment_identity b b
  rw [sub_self,zero_mul] at h₁
  calc
    _ = 4*moment2 b b - 4*(b:ℝ)*moment b b + (b:ℝ)^2*partialB b b := by
      rw [moment2,moment,partial_sum,mul_sum,mul_sum,mul_sum,
        ←sum_sub_distrib,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [←full_sum]
      linear_combination 2*h₂ - ((b:ℝ)+1)*h₁

theorem part_full_bound {b J : ℕ} (hb : 0 < b) (hJ : (1:ℝ)/2 < (J:ℝ)/b) :
    |partialB b J / 2^b - 1| ≤ 1/(b:ℝ) / (2*((J:ℝ)/b)-1)^2 := by
  have hp : (0:ℝ) < b := by positivity
  have he : 0 < 2*((J:ℝ)/b)-1 := by linarith
  have hg : (b:ℝ) < 2*(J:ℝ) := by linarith [(lt_div_iff₀ hp).mp hJ]
  have hu : 0 < (2:ℝ)^b := by positivity
  have hl : partialB b J ≤ 2^b := by unfold partialB; exact_mod_cast parts_le b (J+1)
  have hx : (2^b-partialB b J)*(2*(J:ℝ)-b)^2 ≤ (b:ℝ)*2^b := by
    rcases le_or_gt b J with h|h
    · have hf : (2:ℝ)^b ≤ partialB b J := by
        rw [←full_sum]
        exact Nat.cast_le.mpr (parts_mono b (Nat.succ_le_succ h))
      rw [le_antisymm hl hf,sub_self,zero_mul]
      positivity
    let d := b-J
    have hd : b+1 = J+1+d := by unfold d; omega
    rw [←full_variance,←full_sum,partial_sum,partial_sum,hd,sum_range_add _ (J+1) d,sum_range_add _ (J+1) d,
      add_sub_cancel_left,sum_mul]
    refine (sum_le_sum ?_).trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => by positivity))
    intro i _
    rw [mul_comm]
    push_cast
    gcongr; linarith [Nat.cast_nonneg (α:=ℝ) i]
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one hu).mpr hl)),neg_sub,one_sub_div hu.ne',
    div_le_div_iff₀ hu (pow_pos he 2),show 2*((J:ℝ)/b)-1 = (2*(J:ℝ)-b)/b by field_simp]
  field_simp
  simpa only [mul_comm ((2:ℝ)^b)] using hx

variable {b m J : ℕ → ℕ} {u x : ℝ}
theorem part_full_limit (hb : Tendsto b atTop atTop)
    (h : Tendsto (fun i => (J i:ℝ)/b i) atTop (𝓝 u)) (hu : 1/2 < u) :
    Tendsto (fun i => partialB (b i) (J i)/2^(b i)) atTop (𝓝 1) := by
  have he := ((tendsto_natCast_atTop_atTop.comp hb).const_div_atTop (1:ℝ)).div
    (((h.const_mul 2).sub_const 1).pow 2) (pow_ne_zero 2 (by linarith))
  rw [zero_div] at he
  refine const_approach ?_ he
  filter_upwards [hb.eventually (eventually_gt_atTop 0), h.eventually (lt_mem_nhds hu)] with i hi hj
  exact part_full_bound hi hj

theorem part_end_limit (hb : Tendsto b atTop atTop)
    (h : Tendsto (fun i => (J i:ℝ)/b i) atTop (𝓝 u)) (hu : u < 1/2) :
    Tendsto (fun i => ((b i).choose (J i):ℝ)/partialB (b i) (J i)) atTop
      (𝓝 ((1-2*u)/(1-u))) := by
  have ha := average_limit hb h
  rw [min_eq_left hu.le] at ha
  refine (((ha.const_mul 2).const_sub 1).div (h.const_sub 1) (by linarith)).congr' ?_
  filter_upwards [hb.eventually (eventually_gt_atTop 0), h.eventually
    (gt_mem_nhds (by linarith : u < 1))] with i hi hj
  have he : J i < b i := by
    exact_mod_cast (div_lt_one (by positivity : (0:ℝ) < b i)).mp hj
  exact (last_fraction he).symm

theorem move_limit (hm : Tendsto m atTop atTop)
    (h : Tendsto (fun i => (b i:ℝ)/m i) atTop (𝓝 x)) (hx : 1 < x) :
    Tendsto (fun i => ((b i).choose (m i+1):ℝ)/((b i).choose (m i):ℝ))
      atTop (𝓝 (x-1)) := by
  have hu := ((tendsto_natCast_atTop_atTop.comp hm).const_div_atTop (1:ℝ)).const_add 1
  rw [add_zero] at hu
  have he := (h.sub_const 1).div hu one_ne_zero
  rw [div_one] at he
  refine he.congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 0),h.eventually (lt_mem_nhds hx)] with i hi hv
  have h₁ : (0:ℝ) < m i := by positivity
  have h₂ : m i < b i := by exact_mod_cast (one_lt_div h₁).mp hv
  have h₃ : (0:ℝ) < (b i).choose (m i) := Nat.cast_pos.mpr (Nat.choose_pos h₂.le)
  simp only [Pi.div_apply,Function.comp_apply]
  rw [div_sub_one h₁.ne',one_add_div h₁.ne',div_div_div_cancel_right₀ h₁.ne']
  field_simp
  linarith [bin_move (b i) (m i)]

theorem entropy_linear {x y : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    |entropy y - entropy x - (y-x)*(log x-log (x-1))| ≤ 4*(y-x)^2 := by
  have hd (t : ℝ) (ht : 2 ≤ t) :
      HasDerivAt (fun v => entropy v-(v-x)*(log x-log (x-1)))
        (log t-log (t-1)-(log x-log (x-1))) t := by
    convert (entropy_deriv (by linarith : 1 < t)).sub
      (((hasDerivAt_id' t).sub_const x).mul_const (log x-log (x-1))) using 1
    ring
  have h := arc_bound (convex_Ici (2:ℝ)) hx hy hd (C:=4*|y-x|) (by
    intro t ht h
    change 2 ≤ t at ht
    have h₁ := log_span (x:=t) (y:=x) (by linarith) (by linarith)
    have h₂ := log_span (x:=t-1) (y:=x-1) (by linarith) (by linarith)
    rw [sub_sub_sub_cancel_right] at h₂
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith)
  rw [sub_self,zero_mul,sub_zero,sub_right_comm, mul_assoc, ←sq,sq_abs] at h
  exact h

theorem choose_centered (hm : Tendsto m atTop atTop) (hx : 2 < x)
    (h : Tendsto (fun i => (b i:ℝ)/m i) atTop (𝓝 x))
    (hd : Tendsto (fun i => √(m i:ℝ)*((b i:ℝ)/m i-x)) atTop (𝓝 0)) :
    Tendsto (fun i => log ((b i).choose (m i):ℝ) -
      ((m i:ℝ)*entropy x+((b i:ℝ)-m i*x)*(log x-log (x-1))-log (m i)/2)) atTop
      (𝓝 (prefactor x)) := by
  have he : ∀ᶠ i in atTop, 0 < m i ∧ 2*m i < b i := by
    filter_upwards [hm.eventually (eventually_gt_atTop 0),
      h.eventually (lt_mem_nhds hx)] with i hi hu
    exact ⟨hi,by exact_mod_cast (lt_div_iff₀ (by positivity : (0:ℝ) < m i)).mp hu⟩
  have hr : Tendsto (fun i => remBin (b i) (m i)) atTop (𝓝 0) := by
    refine approach_zero ?_ ((tendsto_natCast_atTop_atTop.comp hm).const_div_atTop 1)
    filter_upwards [he] with i hi
    exact remBin_bound hi.1 (by omega)
  have hc : ContinuousAt prefactor x := by
    have ht : x ≠ 0 := by linarith
    have hu : x-1 ≠ 0 := by linarith
    exact (((continuousAt_log ht).sub (continuousAt_log hu |>.comp
      (f:=fun y => y-1) (continuousAt_id.sub continuousAt_const))).sub
        continuousAt_const).div_const _
  have hp := ((hc.tendsto.comp h).add hr)
  rw [add_zero] at hp
  have hh := (hd.pow 2).const_mul 4
  norm_num at hh
  refine approach ?_ hh hp
  filter_upwards [he,h.eventually (lt_mem_nhds hx)] with i hi hu
  have hm' := hi.1
  have hmR : (0:ℝ) < m i := by positivity
  simp only [Function.comp_apply,choose_log hm' (by omega : m i < b i)]
  rw [mul_pow,sq_sqrt hmR.le]
  have hv := mul_le_mul_of_nonneg_left (entropy_linear hx.le hu.le) hmR.le
  rw [←abs_of_pos hmR,←abs_mul] at hv
  rw [abs_of_pos hmR] at hv
  have hw : (m i:ℝ)*((b i:ℝ)/m i) = (b i:ℝ) := mul_div_cancel₀ _ hmR.ne'
  convert hv using 1
  · congr 1
    linear_combination (log x-log (x-1)) * hw
  · ring

end RunAppend
