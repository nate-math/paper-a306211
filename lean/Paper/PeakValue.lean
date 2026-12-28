module

public import Paper.Numbers
public import Paper.Uniform
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! A certified enclosure of the peak and of the sharp density constant. -/

open Real Finset Set
open scoped goldenRatio
noncomputable section
namespace RunAppend

private def P₁₀ (x : ℝ) := 1 - x^2/2 + x^4/8 - x^6/48 + x^8/384 - x^10/3840
private def A₁₁ (x : ℝ) := x - x^3/6 + x^5/40 - x^7/336 + x^9/3456 - x^11/42240

private theorem exp_poly {x : ℝ} (h : x ∈ Icc (0:ℝ) 0.2) :
    |exp (-(x^2)/2) - P₁₀ x| ≤ 0.0000000000002 := by
  have hx : |-(x^2)/2| ≤ 0.02 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg x,h.1,h.2]
  have he : ∑ m ∈ range 6, (-(x^2)/2)^m / (m.factorial:ℝ) = P₁₀ x := by
    norm_num [sum_range_succ,Nat.factorial,P₁₀]
    ring
  rw [← he]
  apply (Real.exp_bound (hx.trans (by norm_num)) (by decide : 0 < 6)).trans
  calc
    _ ≤ (0.02:ℝ)^6 * ((6:ℕ).succ / (((6:ℕ).factorial:ℝ) * (6:ℕ))) := by gcongr
    _ ≤ _ := by norm_num [Nat.factorial]

private theorem poly_deriv (x : ℝ) : HasDerivAt A₁₁ (P₁₀ x) x := by
  have h := hasDerivAt_id' x
  convert ((((h.sub ((h.pow 3).div_const 6)).add ((h.pow 5).div_const 40)).sub
    ((h.pow 7).div_const 336)).add ((h.pow 9).div_const 3456)).sub
    ((h.pow 11).div_const 42240) using 1
  · rfl
  · unfold P₁₀
    norm_num
    ring

private theorem cdf_poly {x : ℝ} (h : x ∈ Icc (0:ℝ) 0.2) :
    |√(2*π) * (Φ x - 1/2) - A₁₁ x| ≤ 0.0000000000002 * x := by
  let f (t : ℝ) := √(2*π) * (Φ t - 1/2) - A₁₁ t
  have hd (t : ℝ) : HasDerivAt f (exp (-(t^2)/2) - P₁₀ t) t := by
    convert (((Φ_deriv t).sub_const (1/2)).const_mul (√(2*π))).sub (poly_deriv t) using 1
    unfold density
    rw [mul_div_cancel₀ _ (by positivity : √(2*π) ≠ 0)]
  have hz : f 0 = 0 := by norm_num [f,Φ_zero,A₁₁]
  have hh := arc_bound (convex_Icc 0 0.2) (left_mem_Icc.mpr (by norm_num)) h
    (fun t _ => hd t) (fun _ ht _ => exp_poly ht)
  rw [hz,sub_zero,sub_zero,abs_of_nonneg h.1] at hh
  exact hh

private theorem normal_const :
    5.3091238828 < (φ + 1/2)*√(2*π) ∧ (φ + 1/2)*√(2*π) < 5.30912388286 := by
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 2*π)
  have hp := Real.sqrt_nonneg (2*π)
  have hl : 2.50662827463 < √(2*π) := by nlinarith [Real.pi_gt_d20]
  have hu : √(2*π) < 2.50662827464 := by nlinarith [Real.pi_lt_d20]
  have hφ := goldenRatio_pos
  constructor
  · calc
      _ < ((1.6180339887498:ℝ)+1/2)*2.50662827463 := by norm_num
      _ ≤ _ := by gcongr
                  · exact phi_tight.1.le
  · calc
      _ ≤ ((1.6180339887500:ℝ)+1/2)*2.50662827464 := by
        gcongr
        · exact phi_tight.2.le
      _ < _ := by norm_num

private def checkPivot (x : ℝ) := x*5.3091238828 - x*A₁₁ x - P₁₀ x

private theorem pivot_poly {x : ℝ} (h : x ∈ Icc (0:ℝ) 0.2) :
    |√(2*π) * pivot x - checkPivot x| ≤ 0.00000000002 := by
  have hs : √(2*π) * density x = exp (-(x^2)/2) := by
    rw [density, mul_div_cancel₀ _ (by positivity : √(2*π) ≠ 0)]
  have hm : √(2*π) * pivot x - checkPivot x =
      x * ((φ + 1/2) * √(2*π) - 5.3091238828) -
      x * (√(2*π) * (Φ x - 1/2) - A₁₁ x) - (exp (-(x^2)/2) - P₁₀ x) := by
    rw [pivot,tau_eq,checkPivot,← hs]
    ring
  have ha := abs_le.mp (cdf_poly h)
  have he := abs_le.mp (exp_poly h)
  have hq : x^2 ≤ 0.04 := by nlinarith [h.1,h.2]
  rw [hm,abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left ha.1 h.1, mul_le_mul_of_nonneg_left ha.2 h.1,
    mul_le_mul_of_nonneg_left normal_const.1.le h.1, mul_le_mul_of_nonneg_left normal_const.2.le h.1,
    he.1,he.2,h.2]

theorem yStar_tight : 0.19180927585 < yStar ∧ yStar < 0.19180927590 := by
  have hz : pivot yStar = 0 := sub_eq_zero.mpr yStar_eq
  have hp : 0 < √(2*π) := by positivity
  constructor
  · apply pivot_strict.lt_iff_lt.mp
    rw [hz,← mul_lt_mul_iff_right₀ hp, mul_zero]
    have hl := (abs_le.mp (pivot_poly (x:=0.19180927585) ⟨by norm_num,by norm_num⟩)).2
    have hd : checkPivot 0.19180927585 < -0.00000000002 := by
      norm_num [checkPivot,A₁₁,P₁₀]
    linarith
  · apply pivot_strict.lt_iff_lt.mp
    rw [hz,← mul_lt_mul_iff_right₀ hp, mul_zero]
    have hu := (abs_le.mp (pivot_poly (x:=0.19180927590) ⟨by norm_num,by norm_num⟩)).1
    have hd : 0.00000000002 < checkPivot 0.19180927590 := by
      norm_num [checkPivot,A₁₁,P₁₀]
    linarith

private theorem peak_factor_tight : 5.41022271549 < √(5*φ*c) ∧ √(5*φ*c) < 5.41022271550 := by
  have hp := goldenRatio_pos
  have hc := c_pos
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 5*φ*c)
  have he : 5*φ*c = 15*φ+5 := by
    rw [c,tau_eq]; nlinarith [goldenRatio_sq]
  have hn := Real.sqrt_nonneg (5*φ*c)
  constructor <;> nlinarith [phi_tight.1,phi_tight.2]

theorem sharp_tight : 0.5188654506 < sharp ∧ sharp < 0.5188654508 := by
  have hy := yStar_pos
  unfold sharp
  constructor
  · calc
      _ < (5.41022271549:ℝ)/2 * 0.19180927585 := by norm_num
      _ ≤ _ := by
        gcongr
        · exact peak_factor_tight.1.le
        · exact yStar_tight.1.le
  · calc
      _ ≤ (5.41022271550:ℝ)/2 * 0.19180927590 := by
        gcongr
        · exact peak_factor_tight.2.le
        · exact yStar_tight.2.le
      _ < _ := by norm_num

end RunAppend
