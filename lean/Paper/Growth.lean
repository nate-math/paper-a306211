module

public import Paper.Spectrum

@[expose] public section

/-! Two-sided growth estimates and the rate of convergence of successive
length ratios. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
namespace RunAppend

theorem L_pos {n : ℕ} (hn : 0 < n) : 0 < lengthR n := by
  unfold lengthR L
  exact_mod_cast lt_of_lt_of_le hn (generation_length n)

theorem length_top : Tendsto L atTop atTop := tendsto_atTop_mono generation_length tendsto_id
theorem lengthR_top : Tendsto lengthR atTop atTop := tendsto_natCast_atTop_atTop.comp length_top

theorem shape_lipschitz (x y : ℝ) : |shape y-shape x| ≤ |y-x| := by
  rw [shape,shape,← mul_sub,sub_sub_sub_cancel_left,abs_mul,
    abs_of_pos (by positivity : (0:ℝ) < 2/√5),abs_sub_comm]
  exact (mul_le_of_le_one_left (abs_nonneg _) factor_bounds.2).trans (Φ_lipschitz x y)

theorem Active.step {n k : ℕ} (h : Active n k) (hu : 10*n < 54*2^k) :
    Active (n+1) k := by
  have := h.size
  obtain ⟨hk,h₁,_⟩ := h
  exact ⟨hk,by omega,by omega⟩

theorem peak_step {n k : ℕ} (h : Active n k) :
    peak (n+1) k = peak n k + 1/(σ*√((2:ℝ)^k)) := by
  rw [peak,peak,show n+1-birth k=n-birth k+1 by have := h.time.1; omega,Y_step]
  push_cast
  rfl

theorem scaled_delta {n k : ℕ} (h : Active n k) (hu : 10*n < 54*2^k) :
    |scaledL (n+1) k - scaledL n k| ≤ (2*profileLConst+1)/√((2:ℝ)^k) := by
  have h₁ := length_profile h
  have h₂ := length_profile (h.step hu)
  have h₃ := shape_lipschitz (peak n k) (peak (n+1) k)
  rw [peak_step h,add_sub_cancel_left,abs_of_pos (by have := sigma_pos; positivity : 0 < 1/(σ*√((2:ℝ)^k)))] at h₃
  rw [peak_step h] at h₂
  have h₄ : 1/(σ*√((2:ℝ)^k)) ≤ 1/√((2:ℝ)^k) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact le_mul_of_one_le_left (by positivity) (by linarith [sigma_bounds.1])
  rw [add_div,mul_div_assoc]
  simp only [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

theorem ample : ∀ᶠ k : ℕ in atTop,
    profileLConst / √((2:ℝ)^k) ≤ 1/2 ∧ profileFConst / √((2:ℝ)^k) ≤ 1 := by
  exact ((root_top.const_div_atTop profileLConst).eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
    ((root_top.const_div_atTop profileFConst).eventually (ge_mem_nhds zero_lt_one))

theorem scaled_bounds : ∀ᶠ n : ℕ in atTop,
    scaledL n (scale n) ∈ Icc (1/2:ℝ) 4 ∧
    √((2:ℝ)^(scale n)) * scaledF n (scale n) ≤ 3 := by
  filter_upwards [scale_top.eventually ample,eventually_ge_atTop 700] with n hn h
  have hs := (select_scale h).1
  have hl := abs_le.mp (length_profile hs)
  have hf := abs_le.mp (fives_profile hs)
  have hx := shape_bounds (peak n (scale n))
  have hy := (gaussian_bounds (peak n (scale n))).1
  exact ⟨⟨by linarith,by linarith⟩, by linarith⟩

theorem growth_bounds :
    ∀ᶠ n in atTop, normL n ∈ Icc (1/2:ℝ) (6^α*4) := by
  filter_upwards [scaled_bounds,eventually_ge_atTop 700] with n hn h
  have hx := phase_bounds (select_scale h).1
  rw [normL_eq n (scale n)]
  have hp : 1 ≤ phaseX n (scale n)^α :=
    one_le_rpow (by linarith [hx.1]) alpha_pos.le
  have hh : 0 ≤ scaledL n (scale n) := by linarith [hn.1.1]
  refine ⟨hn.1.1.trans (le_mul_of_one_le_left hh hp),?_⟩
  exact mul_le_mul (rpow_le_rpow (by linarith [hx.1]) (by linarith [hx.2]) alpha_pos.le)
    hn.1.2 hh (by positivity)

theorem root_ratio {n k : ℕ} (h : Active n k) : √(n:ℝ) ≤ 3 * √((2:ℝ)^k) := by
  have ht : (n:ℝ) ≤ 9 * (2:ℝ)^k := by exact_mod_cast (by have := h.2; omega : n ≤ 9*2^k)
  rw [sqrt_le_left (by positivity),mul_pow, sq_sqrt (by positivity)]
  norm_num; exact ht

theorem scaled_ratio {n k : ℕ} (hn : 0 < n) : lengthR (n+1)/lengthR n =
    φ * (scaledL (n+1) k / scaledL n k) := by
  have hx := L_pos hn
  have hp := goldenRatio_pos
  rw [scaledL,scaledL,pow_succ,ρ]
  field_simp

def ratioC := 12*(2*profileLConst+1)
theorem ratioC_pos : 0 < ratioC := by
  have := profileLConst_pos; unfold ratioC; positivity

theorem length_ratio_rate :
    ∀ᶠ n : ℕ in atTop, |lengthR (n+1)/lengthR n - φ| ≤ ratioC / √(n:ℝ) := by
  filter_upwards [scaled_bounds,eventually_ge_atTop 700] with n h h₁
  obtain ⟨ha,hb⟩ := select_scale h₁
  let k := scale n
  have hp : 0 < scaledL n k := lt_of_lt_of_le (by norm_num) h.1.1
  have hu : 1/2 ≤ scaledL n k := h.1.1
  have he := scaled_delta ha hb
  have hm : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ht := root_ratio ha
  have hg := profileLConst_pos
  rw [scaled_ratio (k:=k) (by omega), ←mul_sub_one,div_sub_one hp.ne',abs_mul,
    abs_of_pos goldenRatio_pos,abs_div,abs_of_pos hp]
  calc
    _ ≤ 2 * (((2*profileLConst+1)/√((2:ℝ)^k))/(1/2)) := by
      exact mul_le_mul goldenRatio_lt_two.le (div_le_div₀ (by positivity) he (by norm_num) hu)
        (by positivity) (by norm_num)
    _ = 4*(2*profileLConst+1)/√((2:ℝ)^k) := by ring
    _ ≤ _ := by
      unfold ratioC
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      change √(n:ℝ) ≤ 3 * √((2:ℝ)^k) at ht
      nlinarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4*(2*profileLConst+1))]

theorem length_ratio : Tendsto (fun n => lengthR (n+1)/lengthR n) atTop (𝓝 φ) :=
  const_approach length_ratio_rate
    ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _)

theorem fives_fraction_cap :
    ∀ᶠ n : ℕ in atTop, √(n:ℝ)*F n ≤ 18 * lengthR n := by
  filter_upwards [scaled_bounds,eventually_ge_atTop 700] with n hn h
  let k := scale n
  have hs : 0 ≤ scaledF n k :=
    mul_nonneg (pow_nonneg goldenRatio_pos.le _) (mul_nonneg (pow_nonneg rho_pos.le _) (F_nn n))
  have he := mul_le_mul_of_nonneg_right (root_ratio (select_scale h).1) hs
  have hz : √(n:ℝ)*scaledF n k ≤ 18 * scaledL n k := by
    unfold k at *
    linarith [hn.1.1, hn.2]
  have := goldenRatio_pos
  have := rho_pos
  apply le_of_mul_le_mul_left _ (by positivity : 0 < φ^k*ρ^n)
  unfold scaledF scaledL at hz
  linarith only [hz]

end RunAppend
