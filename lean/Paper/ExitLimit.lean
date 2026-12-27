module

public import Paper.ShiftCDF

@[expose] public section

/-! Asymptotic contribution of each of the two exits, at a prescribed
normalized logarithmic width z. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
namespace RunAppend

def passMass (y z : ℝ) := 2/√5 *
  (τ*(1-Φ (y+τ*z/σ)) + φ*Φ (y-z/σ))
def retainedMass (y z : ℝ) := passMass y z / shape y
def mismatch (y z : ℝ) := 1 - retainedMass y z

theorem passMass_zero (y : ℝ) : passMass y 0 = shape y := by
  simp only [passMass,shape,mul_zero,zero_div,add_zero,sub_zero,tau_eq]; ring

theorem retained_zero (y : ℝ) : retainedMass y 0 = 1 := by
  rw [retainedMass,passMass_zero,div_self (zero_lt_one.trans_le (shape_bounds y).1).ne']

theorem mismatch_zero (y : ℝ) : mismatch y 0 = 0 := by
  rw [mismatch,retained_zero,sub_self]

variable {n k t : ℕ → ℕ} {z : ℝ}

theorem Centered.west_limit (g : Centered n k) (h j : ℕ)
    (ht : Tendsto (fun i => (t i:ℝ)/rootM (k i)) atTop (𝓝 z)) :
    Tendsto (fun i => west (birth (k i)) (edgeCut (k i) (t i)) (n i-h) j -
      (1-Φ (peak (n i) (k i)+τ*z/σ))) atTop (𝓝 0) := by
  let b (i : ℕ) := n i-h-birth (k i)
  let m (i : ℕ) := edgeCut (k i) (t i)-(j+1)
  have hz := g.zone h j
  have hb : Tendsto (fun i => ((b i:ℝ)-((n i-birth (k i):ℕ):ℝ))/rootM (k i)) atTop (𝓝 0) := by
    refine ((rootM_top.comp g.top).const_div_atTop (-(h:ℝ))).congr' ?_
    filter_upwards [hz] with i hi
    obtain ⟨hs,hl,_,_⟩ := hi
    have := small_k hs
    have hu : h ≤ n i-birth (k i) := by unfold birth; omega
    unfold b
    rw [Nat.sub_right_comm,Nat.cast_sub hu]
    simp only [sub_right_comm _ (h:ℝ),sub_self,zero_sub,Function.comp_apply]
  have hd := cut_small g.top ht
  have hm : Tendsto (fun i => ((2:ℝ)^(k i)-(m i:ℝ))/rootM (k i)) atTop (𝓝 z) := by
    have he := ht.add ((rootM_top.comp g.top).const_div_atTop ((j:ℝ)-3))
    rw [add_zero] at he
    refine he.congr' ?_
    filter_upwards [hz,hd] with i hi hu
    have := hi.row
    simp only [m,edgeCut,Function.comp_apply]
    rw [←add_div,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast; ring
  have hu : ∀ᶠ i in atTop, b i ≤ 6*m i := by
    filter_upwards [hz,
      (ht.div_atTop (rootM_top.comp g.top)).eventually
        (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with i hi he
    change (t i:ℝ)/rootM (k i)/rootM (k i) < 1/4 at he
    rw [div_div,←sq,rootM_sq,div_lt_iff₀ (by positivity)] at he
    have hd : 4*t i ≤ 2^(k i) := by
      exact_mod_cast (by linarith : 4*(t i:ℝ) ≤ (2:ℝ)^(k i))
    obtain ⟨_,_,hh,hj⟩ := hi
    unfold b m birth edgeCut; omega
  have he := g.cdf_shift hb hm hu
  simp only [zero_add] at he
  refine he.congr' ?_
  filter_upwards [hz,hd] with i hi hu
  have := hi.row
  rw [west,belowCut,ite_eq_left (by unfold edgeCut; omega)]

theorem Centered.south_limit (g : Centered n k) (h j : ℕ)
    (ht : Tendsto (fun i => (t i:ℝ)/rootM (k i)) atTop (𝓝 z)) :
    Tendsto (fun i => south (rim (k i)) (rim (k i)+k i+t i) (n i-h) j -
      Φ (peak (n i) (k i)-z/σ)) atTop (𝓝 0) := by
  let b (i : ℕ) := n i-h-(rim (k i)+k i+t i)
  let m (i : ℕ) := rim (k i)-(j+1)
  have hz := g.zone h j
  have hd := cut_small g.top ht
  have hb : Tendsto (fun i => ((b i:ℝ)-((n i-birth (k i):ℕ):ℝ))/rootM (k i)) atTop (𝓝 (-z)) := by
    have he := ((rootM_top.comp g.top).const_div_atTop (2-(h:ℝ))).sub ht
    rw [zero_sub] at he
    refine he.congr' ?_
    filter_upwards [hz,hd] with i hi hu
    obtain ⟨hs,hl,_,_⟩ := hi
    have := small_k hs
    simp only [b,rim,birth,Function.comp_apply]
    rw [←sub_div,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast; ring
  have hm : Tendsto (fun i => ((2:ℝ)^(k i)-(m i:ℝ))/rootM (k i)) atTop (𝓝 0) := by
    refine ((rootM_top.comp g.top).const_div_atTop (j:ℝ)).congr' ?_
    filter_upwards [hz] with i hi
    have := hi.row
    simp only [m,rim,Function.comp_apply]
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hu : ∀ᶠ i in atTop, b i ≤ 6*m i := by
    filter_upwards [hz] with i hi
    obtain ⟨_,_,hh,hj⟩ := hi
    unfold b m rim; omega
  have he := (g.cdf_shift hb hm hu).neg
  simp only [mul_zero,add_zero,neg_zero,neg_div,←sub_eq_add_neg] at he
  refine he.congr' ?_
  filter_upwards [hz,hd] with i hi hu
  obtain ⟨hs,hl,_,hj⟩ := hi
  have := small_k hs
  rw [south,ite_eq_left (by unfold rim; omega),belowCut,ite_eq_left (by unfold rim; omega)]
  unfold b m; ring

theorem Centered.passage_limit (g : Centered n k) (h j : ℕ)
    (ht : Tendsto (fun i => (t i:ℝ)/rootM (k i)) atTop (𝓝 z)) :
    Tendsto (fun i => passage (k i) (t i) (n i-h) j -
      passMass (peak (n i) (k i)) z) atTop (𝓝 0) := by
  have he := (((g.west_limit h j ht).const_mul τ).add
    ((g.south_limit h j ht).const_mul φ)).const_mul (2/√5)
  simp only [mul_zero,zero_add] at he
  exact he.congr fun i => by unfold passage passMass; ring

end RunAppend
