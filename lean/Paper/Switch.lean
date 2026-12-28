module

public import Paper.Ratios

@[expose] public section

noncomputable section BinAsym

/-! Relative asymptotics at a biased cutoff on either side of the center. -/

open Real Finset Filter Topology
open scoped goldenRatio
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

end BinAsym

noncomputable section Switch

/-! The logarithmic displacement of the exchange of dominant scales.
The relative estimate holds in the larger window d = o(√m). -/

open Real Filter Topology
namespace RunAppend

def switchR := (crossing-1)/(crossing-2)
def switchU := 1/(crossing-1)
def switchT := (1-2*switchU)/(1-switchU)
def switchD := exp (prefactor (crossing-1)) * (crossing-2) / switchT
def displacement (n k : ℕ) := (n:ℝ)-crossing*2^k-k-3
def switchV (n k : ℕ) := displacement n k + log ((2:ℝ)^k)/(2*log (2/switchR))
def switchRatio (n k : ℕ) := 2*switchD*(switchR/2)^switchV n k

theorem switchR_bounds : 1 < switchR ∧ switchR < 2 := by
  have h : 0 < crossing-2 := by linarith [crossing_bounds.1]
  rw [switchR,lt_div_iff₀ h,div_lt_iff₀ h]
  constructor <;> linarith [crossing_bounds.1]

theorem switchU_bounds : 0 < switchU ∧ switchU < 1/2 := by
  have h : 0 < crossing-1 := by linarith [crossing_bounds.1]
  exact ⟨one_div_pos.mpr h,(div_lt_iff₀ h).mpr (by linarith [crossing_bounds.1])⟩

theorem switchT_pos : 0 < switchT :=
  div_pos (by linarith [switchU_bounds.2]) (by linarith [switchU_bounds.2])

theorem switchD_pos : 0 < switchD :=
  div_pos (mul_pos (exp_pos _) (by linarith [crossing_bounds.1])) switchT_pos

theorem switchRatio_pos (n k : ℕ) : 0 < switchRatio n k :=
  mul_pos (mul_pos (by norm_num) switchD_pos)
    (rpow_pos_of_pos (by linarith [switchR_bounds.1]) _)

theorem switch_log (n k : ℕ) :
    log (switchRatio n k) =
      log 2 + prefactor (crossing-1) + log (crossing-2) - log switchT +
        displacement n k * (log (crossing-1)-log (crossing-1-1)-log 2) -
        log ((2:ℝ)^k)/2 := by
  have h : 0 < crossing-2 := by linarith [crossing_bounds.1]
  have h' : 0 < crossing-1 := by linarith
  have hr := zero_lt_one.trans switchR_bounds.1
  have hl : 0 < log (2/switchR) := log_pos ((one_lt_div hr).mpr switchR_bounds.2)
  have he : log (switchR/2) = -log (2/switchR) := by rw [←Real.log_inv,inv_div]
  rw [switchRatio,Real.log_mul (mul_pos (by norm_num) switchD_pos).ne'
    (rpow_pos_of_pos (by positivity : 0 < switchR/2) _).ne',
    log_mul (by norm_num) switchD_pos.ne',log_rpow (by positivity),he,
    switchV,add_mul,show log ((2:ℝ)^k)/(2*log (2/switchR)) * -log (2/switchR) =
      -log ((2:ℝ)^k)/2 by field_simp,log_div (by norm_num) hr.ne',switchR,
    log_div h'.ne' h.ne',switchD,log_div (by positivity) switchT_pos.ne',
    log_mul (exp_pos _).ne' h.ne',log_exp,show crossing-1-1=crossing-2 by ring]
  ring

theorem disp_birth {n k : ℕ} (h : birth k ≤ n) :
    ((n-birth k:ℕ):ℝ) = (2:ℝ)^k*(crossing-1) + displacement n k := by
  rw [Nat.cast_sub h,birth,displacement]
  push_cast; ring

theorem disp_next {n k : ℕ} (h : birth (k+1) ≤ n) :
    ((n-birth (k+1):ℕ):ℝ) = (2:ℝ)^k*(crossing-2) + displacement n k - 1 := by
  rw [Nat.cast_sub h,birth,displacement]
  push_cast
  rw [pow_succ]; ring

variable {n k : ℕ → ℕ}

theorem switch_phase (hk : Tendsto k atTop atTop)
    (hd : Tendsto (fun i => displacement (n i) (k i)/√((2:ℝ)^k i)) atTop (𝓝 0)) :
    Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 crossing) := by
  have he := ((hd.div_atTop (root_top.comp hk)).add ((shift_dyadic 3).comp hk)).add_const crossing
  rw [zero_add,zero_add] at he
  refine he.congr fun i => ?_
  simp only [Function.comp_apply,displacement,phaseX]
  rw [div_div,Real.mul_self_sqrt (by positivity)]
  field_simp
  ring

theorem switch_choose (hk : Tendsto k atTop atTop)
    (hd : Tendsto (fun i => displacement (n i) (k i)/√((2:ℝ)^k i)) atTop (𝓝 0)) :
    Tendsto (fun i => log ((n i-birth (k i)).choose (2^k i):ℝ) -
      ((2:ℝ)^k i*((crossing-2)*log 2)+
        displacement (n i) (k i)*(log (crossing-1)-log (crossing-1-1))-
        log ((2:ℝ)^k i)/2)) atTop (𝓝 (prefactor (crossing-1))) := by
  have hx := switch_phase hk hd
  have ht : 1 < crossing := by linarith [crossing_bounds.1]
  have hm : Tendsto (fun i => (2:ℕ)^k i) atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R:=ℝ)]
    push_cast; exact dyadic_top.comp hk
  have hu := phase_born hk ht hx
  have hr : Tendsto (fun i => ((n i-birth (k i):ℕ):ℝ)/((2^k i:ℕ):ℝ))
      atTop (𝓝 (crossing-1)) := by
    push_cast; exact phase_birth hk ht hx
  have he : entropy (crossing-1) = (crossing-2)*log 2 := by
    rw [entropy,show crossing-1-1=crossing-2 by ring,crossing_formula]
  refine (choose_centered hm (by linarith [crossing_bounds.1]) hr ?_).congr' ?_
  · refine hd.congr' ?_
    filter_upwards [hu] with i hi
    push_cast
    rw [disp_birth hi.le]
    field_simp
    rw [Real.sq_sqrt (by positivity)]
    ring
  · filter_upwards [hu] with i hi
    push_cast
    rw [disp_birth hi.le,he]
    ring

theorem switch_limit (hk : Tendsto k atTop atTop)
    (hd : Tendsto (fun i => displacement (n i) (k i)/√((2:ℝ)^k i)) atTop (𝓝 0)) :
    Tendsto (fun i => (scaleB (n i) (k i)/scaleB (n i) (k i+1))/switchRatio (n i) (k i))
      atTop (𝓝 1) := by
  have hx := switch_phase hk hd
  have ht : 1 < crossing := by linarith [crossing_bounds.1]
  have ht' : 1 < crossing/2 := by linarith [crossing_bounds.1]
  have hk' : Tendsto (fun i => k i+1) atTop atTop := (tendsto_add_atTop_nat 1).comp hk
  have hm : Tendsto (fun i => (2:ℕ)^k i) atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R:=ℝ)]
    push_cast; exact dyadic_top.comp hk
  have hr : Tendsto (fun i => ((n i-birth (k i):ℕ):ℝ)/((2^k i:ℕ):ℝ))
      atTop (𝓝 (crossing-1)) := by
    push_cast; exact phase_birth hk ht hx
  have hu : 1/2 < 1/(crossing/2-1) := by
    rw [lt_div_iff₀ (by linarith : 0 < crossing/2-1)]
    linarith [crossing_bounds.2]
  have he := (part_end_limit (birth_top hk ht hx) (cutoff_limit hk ht hx) switchU_bounds.2).log
    switchT_pos.ne'
  have hf := (part_full_limit (birth_top hk' ht' (phase_half hx))
    (cutoff_limit hk' ht' (phase_half hx)) hu).log one_ne_zero
  have ha := (move_limit hm hr (by linarith [crossing_bounds.1])).log
    (by linarith [crossing_bounds.1])
  have hb := (((switch_choose hk hd).sub (tendsto_const_nhds (x:=prefactor (crossing-1)))).add
    (ha.sub (tendsto_const_nhds (x:=log (crossing-1-1))))).sub
    ((he.sub (tendsto_const_nhds (x:=log switchT))).add hf)
  change Tendsto _ _ (𝓝 (_ + _ - (log switchT - log switchT + log 1))) at hb
  rw [sub_self,sub_self,sub_self,log_one,zero_add,sub_zero] at hb
  have hc : Tendsto (fun i => log ((scaleB (n i) (k i)/scaleB (n i) (k i+1)) /
      switchRatio (n i) (k i))) atTop (𝓝 0) := by
    refine hb.congr' ?_
    filter_upwards [phase_born hk' ht' (phase_half hx),hm.eventually (eventually_gt_atTop 0),
      hr.eventually (lt_mem_nhds (by linarith [crossing_bounds.1] : 2 < crossing-1))] with i hi hp hv
    have hb' : 2*2^k i < n i-birth (k i) := by
      exact_mod_cast (lt_div_iff₀ (by positivity : (0:ℝ) < ((2^k i:ℕ):ℝ))).mp hv
    have h₁ : (0:ℝ) < (n i-birth (k i)).choose (2^k i) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h₂ : (0:ℝ) < (n i-birth (k i)).choose (2^k i+1) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    rw [log_div (div_pos (scaleB_pos _ _) (scaleB_pos _ _)).ne' (switchRatio_pos _ _).ne',
      log_div (scaleB_pos _ _).ne' (scaleB_pos _ _).ne',switch_log,scale_partial,scale_partial,
      log_div h₂.ne' h₁.ne',log_div h₂.ne' (partial_pos _ _).ne',
      log_div (partial_pos _ _).ne' (by positivity),Real.log_pow 2 (n i-birth (k i+1)),
      disp_next hi.le,show crossing-1-1=crossing-2 by ring]
    ring
  have hh := Real.continuous_exp.continuousAt.tendsto.comp hc
  rw [exp_zero] at hh
  exact hh.congr fun i => exp_log (div_pos
    (div_pos (scaleB_pos _ _) (scaleB_pos _ _)) (switchRatio_pos _ _))

end RunAppend

end Switch
