module

public import Paper.Rate
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! The normal density and the coordinates of a peak. -/

open Real
open scoped goldenRatio
noncomputable section
namespace RunAppend

def density (x : ℝ) := exp (-(x^2)/2) / √(2*π)
def gaussian (x : ℝ) := √φ * density x
def Y (b m : ℕ) : ℝ := ((b:ℝ)-τ*m)/(σ*√(m:ℝ))
def dev (b m : ℕ) : ℝ := σ * Y b m

theorem density_pos (x : ℝ) : 0 < density x := by unfold density; positivity
theorem gaussian_pos (x : ℝ) : 0 < gaussian x :=
  mul_pos (sqrt_pos.mpr goldenRatio_pos) (density_pos _)

theorem density_deriv (x : ℝ) : HasDerivAt density (-x*density x) x := by
  have hd := (((((hasDerivAt_id' x).pow 2).neg).div_const 2).exp).div_const (√(2*π))
  convert hd using 1 <;> try rfl
  simp only [density,Pi.neg_apply,Pi.pow_apply]
  ring

theorem gaussian_log (x : ℝ) : log (gaussian x) = prefactor τ - x^2/2 := by
  have hp := goldenRatio_pos
  rw [gaussian,density,log_mul (by positivity) (by positivity),log_sqrt hp.le,
    log_div (x:=exp _) (by positivity) (by positivity),log_sqrt (by positivity),log_exp,prefactor,tau_sub,tau_log]
  ring

theorem density_bound (x : ℝ) : density x ≤ 1 := by
  rw [density,div_le_one (by positivity)]
  refine (exp_le_one_iff.mpr (by nlinarith)).trans ?_
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  linarith [Real.pi_gt_three]

theorem density_moment (x : ℝ) : (1+x^2)*density x ≤ 2 := by
  have he := Real.add_one_le_exp (x^2/2)
  have h : 1+x^2 ≤ 2*exp (x^2/2) := by linarith
  refine (mul_le_mul_of_nonneg_right h (density_pos x).le).trans ?_
  rw [density, mul_assoc,←mul_div_assoc, ←exp_add,show x^2/2 + -(x^2)/2 = 0 by ring,exp_zero]
  exact mul_le_of_le_one_right (by norm_num) (by
    rw [div_le_one (by positivity),Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Real.pi_gt_three])

theorem density_slope (x : ℝ) : |-x*density x| ≤ 2 := by
  rw [abs_mul,abs_neg,abs_of_pos (density_pos _)]
  have h : |x| ≤ 1+x^2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x+1),sq_nonneg (x-1)]
  exact (mul_le_mul_of_nonneg_right h (density_pos x).le).trans (density_moment _)

theorem density_lipschitz (x y : ℝ) : |density y-density x| ≤ 2*|y-x| :=
  arc_bound convex_univ (Set.mem_univ _) (Set.mem_univ _)
    (fun t _ => density_deriv t) (fun t _ _ => density_slope t)

theorem gaussian_bounds (x : ℝ) : gaussian x ≤ 2 ∧ (1+x^2)*gaussian x ≤ 4 := by
  have hp := goldenRatio_pos
  have h : √φ ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [goldenRatio_lt_two]
  unfold gaussian
  constructor
  · exact (mul_le_of_le_one_right (by positivity) (density_bound x)).trans h
  · rw [mul_left_comm]
    exact (mul_le_mul h (density_moment x) (mul_nonneg (by positivity)
      (density_pos _).le) (by norm_num)).trans (by norm_num)

theorem gaussian_lipschitz (x y : ℝ) : |gaussian y-gaussian x| ≤ 4*|y-x| := by
  have hp := goldenRatio_pos
  have h : √φ ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [goldenRatio_lt_two]
  rw [gaussian,gaussian,←mul_sub,abs_mul,abs_of_pos (sqrt_pos.mpr hp)]
  exact (mul_le_mul h (density_lipschitz x y) (abs_nonneg _) (by norm_num)).trans
    (le_of_eq (by ring))

theorem Y_step (b m : ℕ) : Y (b+1) m = Y b m + 1/(σ*√(m:ℝ)) := by
  rw [Y,Y,Nat.cast_add,Nat.cast_one,←add_div]; ring

theorem dev_eq {m : ℕ} (hm : 0 < m) (b : ℕ) :
    dev b m = √(m:ℝ) * ((b:ℝ)/m-τ) := by
  have hs := sigma_pos
  unfold dev Y
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem dev_sq (b m : ℕ) : (dev b m)^2 = σ^2*(Y b m)^2 := by rw [dev,mul_pow]

theorem dev_scale {m : ℕ} (hm : 0 < m) (b : ℕ) :
    (dev b m)^2 = (m:ℝ)*((b:ℝ)/m-τ)^2 := by
  rw [dev_eq hm,mul_pow,Real.sq_sqrt (by positivity)]

theorem Y_sq_le (b m : ℕ) : (Y b m)^2 ≤ (dev b m)^2 := by
  rw [dev_sq]; nlinarith [mul_le_mul_of_nonneg_right
    (show 1 ≤ σ^2 by nlinarith [sigma_bounds.1]) (sq_nonneg (Y b m))]

theorem Y_rate {m : ℕ} (hm : 0 < m) (b : ℕ) :
    (Y b m)^2/2 = (m:ℝ)*(((b:ℝ)/m-τ)^2/(2*σ^2)) := by
  have hs := sigma_pos
  have he := dev_scale hm b
  rw [dev_sq] at he
  rw [←mul_div_assoc,←he]
  field_simp

theorem zone_nat {b m : ℕ} (hm : 0 < m) (hz : (b:ℝ)/m ∈ Zone) :
    3*m ≤ 2*b ∧ b ≤ 6*m ∧ m < b := by
  obtain ⟨hl,hu⟩ := hz
  rw [le_div_iff₀ (by positivity : (0:ℝ) < m)] at hl
  rw [div_le_iff₀ (by positivity : (0:ℝ) < m)] at hu
  have hb : 3*m ≤ 2*b := by exact_mod_cast (by linarith : 3*(m:ℝ) ≤ 2*b)
  exact ⟨hb,by exact_mod_cast hu,by omega⟩

theorem nat_zone {b m : ℕ} (hm : 0 < m) (h : 3*m ≤ 2*b) (h' : b ≤ 6*m) :
    (b:ℝ)/m ∈ Zone := by
  constructor
  · rw [le_div_iff₀ (by positivity : (0:ℝ) < m)]
    linarith [show 3*(m:ℝ) ≤ 2*b by exact_mod_cast h]
  · rw [div_le_iff₀ (by positivity : (0:ℝ) < m)]
    exact_mod_cast h'

end RunAppend
