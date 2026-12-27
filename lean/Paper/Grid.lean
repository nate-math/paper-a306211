module

public import Paper.CDF
public import Paper.Local
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

/-! On a short interval, weighted errors are dominated by an increment
of arctan. Summing them needs no truncation of the normal tails. -/

open Real Set
open scoped goldenRatio
noncomputable section
namespace RunAppend

theorem mv_real (f f' : ℝ → ℝ) (h : ∀ x, HasDerivAt f (f' x) x) {x y : ℝ} (hl : x < y) :
    ∃ t ∈ Ioo x y, f y - f x = f' t * (y-x) := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f f' hl
    ((continuous_iff_continuousAt.mpr fun t => (h t).continuousAt).continuousOn) (fun t _ => h t)
  exact ⟨t,ht,((eq_div_iff (by linarith : y-x ≠ 0)).mp he).symm⟩

theorem nearby_sq {x y : ℝ} (h : |x-y| ≤ 1) : 1+x^2 ≤ 3*(1+y^2) := by
  rw [abs_le] at h
  nlinarith [sq_nonneg (x-2*y),mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]

theorem near_ata {x h : ℝ} (hh : 0 < h) (hl : h ≤ 1) :
    h ≤ 3*(1+x^2)*(arctan (x+h)-arctan x) := by
  obtain ⟨u,hu,he⟩ := mv_real _ _ hasDerivAt_arctan (show x < x+h by linarith)
  have h' : |u-x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hu.1,hu.2]
  rw [he,add_sub_cancel_left,←mul_assoc]
  refine le_mul_of_one_le_left hh.le ?_
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
  exact nearby_sq h'

theorem density_damped (x : ℝ) : (1+x^2)*|-x*density x| ≤ exp 600 := by
  rw [abs_mul,abs_neg,abs_of_pos (density_pos _),←mul_assoc]
  have h₁ : (1+x^2)*|x| ≤ (1+|x|)^5 := by
    have h : 1+x^2 ≤ (1+|x|)^2 := by nlinarith [sq_abs x,abs_nonneg x]
    rw [show (5:ℕ)=2+3 by rfl,pow_add]
    refine mul_le_mul h ?_ (abs_nonneg _) (by positivity)
    exact (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans
      (le_self_pow₀ (by simp) (by decide))
  have h₂ : density x ≤ exp (0-x^2/81) := by
    rw [density]
    refine (div_le_self (exp_pos _).le (one_le_sqrt.mpr (by linarith [pi_gt_three]))).trans ?_
    exact exp_le_exp.mpr (by nlinarith)
  rw [mul_comm]
  refine (mul_le_mul h₂ h₁ (by positivity) (exp_pos _).le).trans ?_
  simpa using damp 0 x

theorem Φ_short {x h : ℝ} (hh : 0 < h) (hl : h ≤ 1) :
    (1+x^2)*|Φ (x+h) - Φ x - h*density x| ≤ 3*exp 600*h^2 := by
  obtain ⟨u,hu,he⟩ := mv_real _ _ Φ_deriv (show x < x+h by linarith)
  obtain ⟨v,hv,hv'⟩ := mv_real _ _ density_deriv hu.1
  have h' : |x-v| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hu.2,hv.1,hv.2]
  have hu' : 0 < u-x := by linarith [hu.1]
  rw [he,add_sub_cancel_left,mul_comm (density u),←mul_sub,abs_mul,abs_of_pos hh,hv',
    abs_mul,abs_of_pos hu']
  calc
    _ ≤ 3*(1+v^2)*(h*(|-v*density v| * h)) := by
      have := nearby_sq h'
      have : u-x ≤ h := by linarith [hu.2]
      gcongr
    _ = 3*((1+v^2)*|-v*density v|)*h^2 := by ring
    _ ≤ _ := by have := density_damped v; gcongr

theorem sigma_q : q * √φ = 1/σ := by
  have hp := goldenRatio_pos
  have hs := sigma_pos
  have hq := q_pos
  have he : (q * √φ * σ)^2 = 1 := by
    rw [mul_pow,mul_pow,sq_sqrt hp.le,sigma_sq,show q^2*φ*φ^3=(τ*q)^2 by unfold τ; ring,tau_q]
    norm_num
  rw [eq_div_iff hs.ne']
  nlinarith [show 0 < q * √φ * σ by positivity]

theorem step_small {m : ℕ} (hm : 0 < m) :
    0 < 1/(σ*√(m:ℝ)) ∧ 1/(σ*√(m:ℝ)) ≤ 1 := by
  have hs := sigma_bounds.1
  have hs' := sigma_pos
  have hh : 1 ≤ √(m:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hm)
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by nlinarith)⟩

end RunAppend
