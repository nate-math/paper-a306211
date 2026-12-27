module

public import Paper.Grid
public import Paper.Weighted

@[expose] public section

/-! A quantitative central limit theorem by summing the local estimates
in generation time, using the exact difference of the binomial tails. -/

open Real
open scoped goldenRatio
noncomputable section
namespace RunAppend

def residue (b m : ℕ) := √(m:ℝ)*(lower b m + Φ (Y b m) - 1)
def gridC := 9 * (exp 600 + localC)
def cdfC := 44 + gridC * π

theorem gridC_pos : 0 < gridC := by
  have := localC_pos; unfold gridC; positivity
theorem cdfC_pos : 0 < cdfC := by
  have := gridC_pos; unfold cdfC; positivity

theorem grid_unit {m : ℕ} (hm : 0 < m) :
    √(m:ℝ) * (1/(σ*√(m:ℝ))) = 1/σ := by have := sigma_pos; field_simp

theorem grid_first {m : ℕ} (hm : 0 < m) (x : ℝ) :
    let h := 1/(σ*√(m:ℝ))
    (1+x^2)*|√(m:ℝ)*(Φ (x+h)-Φ x-h*density x)| ≤ 3*exp 600*h := by
  let h := 1/(σ*√(m:ℝ))
  have hh : 0 < h := (step_small hm).1
  have hu : √(m:ℝ)*h ≤ 1 := by
    rw [show √(m:ℝ)*h = 1/σ from grid_unit hm,div_le_one sigma_pos]
    linarith [sigma_bounds.1]
  dsimp only
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _),mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (Φ_short (x:=x) hh (step_small hm).2)
    (sqrt_nonneg (m:ℝ))).trans ?_
  change √(m:ℝ)*(3*exp 600*h^2) ≤ 3*exp 600*h
  nlinarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 3*exp 600*h)]

theorem grid_second {b m : ℕ} (hm : 0 < m) (hz : (b:ℝ)/m ∈ Zone) :
    let h := 1/(σ*√(m:ℝ))
    (1+(Y b m)^2)*|√(m:ℝ)*(h*density (Y b m)-q*mass b m)| ≤ 3*localC*h := by
  have hs := sigma_pos
  have hl := localC_pos
  have hq := q_pos
  have he : √(m:ℝ)*(1/(σ*√(m:ℝ))*density (Y b m)-q*mass b m) =
      q*(gaussian (Y b m)-√(m:ℝ)*mass b m) := by
    rw [mul_sub,←mul_assoc,grid_unit hm,←sigma_q,gaussian]; ring
  dsimp only
  rw [he,abs_mul,abs_of_pos q_pos,abs_sub_comm,mul_left_comm]
  have h₁ := local_limit hm hz
  rw [mul_assoc] at h₁
  refine (mul_le_mul_of_nonneg_left ((le_div_iff₀' (by positivity : 0 < √(m:ℝ))).mpr h₁)
    q_pos.le).trans ?_
  field_simp
  nlinarith [q_lt,sigma_bounds.2]

theorem residue_step {b m : ℕ} (hm : 0 < m) (hz : (b:ℝ)/m ∈ Zone) :
    |residue (b+1) m - residue b m| ≤
      gridC * (arctan (Y (b+1) m) - arctan (Y b m)) := by
  let x := Y b m
  let h := 1/(σ*√(m:ℝ))
  let u := √(m:ℝ)*(Φ (x+h)-Φ x-h*density x)
  let v := √(m:ℝ)*(h*density x-q*mass b m)
  have he : residue (b+1) m - residue b m = u+v := by
    unfold residue u v x h
    rw [lower_step,Y_step]
    ring
  have ha : (1+x^2)*|u| ≤ 3*exp 600*h := grid_first hm x
  have hb : (1+x^2)*|v| ≤ 3*localC*h := grid_second hm hz
  have hr : h ≤ 3*(1+x^2)*(arctan (x+h)-arctan x) :=
    near_ata (step_small hm).1 (step_small hm).2
  rw [he,Y_step,gridC]
  change |u+v| ≤ 9 * (exp 600 + localC) * (arctan (x+h)-arctan x)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+x^2)
  have hl := localC_pos
  have hu := mul_le_mul_of_nonneg_left (abs_add_le u v) (by positivity : 0 ≤ 1+x^2)
  have hh := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 3*(exp 600+localC))
  linarith only [ha,hb,hu,hh]

theorem residue_early {b m : ℕ} (hm : 0 < m) (hb : b ≤ 2*m) :
    |residue b m| ≤ 44 := by
  have hs : 1 ≤ √(m:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hm)
  have he := sq_sqrt (show 0 ≤ (m:ℝ) by positivity)
  have hh : √(m:ℝ) ≤ (m:ℝ) := by nlinarith
  have hp : √(m:ℝ)*(1-lower b m) ≤ 40 :=
    (mul_le_mul hh (upper_late hb) (sub_nonneg.mpr (lower_le _ _))
      (by positivity)).trans (small_geom m)
  have hx : √(m:ℝ) ≤ 4*(-Y b m) := by
    have ht : (b:ℝ) ≤ 2*m := by exact_mod_cast hb
    rw [Y,←neg_div,←mul_div_assoc,le_div_iff₀ (mul_pos sigma_pos (by positivity)),
        mul_left_comm,←sq,he]
    nlinarith [tau_bounds.1,sigma_bounds.2]
  have hc := mul_le_mul_of_nonneg_right hx (Φ_bounds (Y b m)).1
  have hd := (mills (Y b m)).1.trans (density_bound _)
  unfold residue
  rw [abs_le]
  constructor <;> linarith [mul_nonneg (sqrt_nonneg (m:ℝ)) (Φ_bounds (Y b m)).1,
    mul_nonneg (sqrt_nonneg (m:ℝ)) (sub_nonneg.mpr (lower_le b m))]

theorem residue_le {b m : ℕ} (hm : 0 < m) (hb : b ≤ 6*m) :
    |residue b m| ≤ 44 + gridC*(π/2+arctan (Y b m)) := by
  induction b with
  | zero =>
    refine (residue_early hm (by omega : 0 ≤ 2*m)).trans (le_add_of_nonneg_right ?_)
    exact mul_nonneg gridC_pos.le (by linarith [neg_pi_div_two_lt_arctan (Y 0 m)])
  | succ b ih =>
    by_cases h : b+1 ≤ 2*m
    · refine (residue_early hm h).trans (le_add_of_nonneg_right ?_)
      exact mul_nonneg gridC_pos.le (by linarith [neg_pi_div_two_lt_arctan (Y (b+1) m)])
    have hs := residue_step hm (nat_zone hm (by omega : 3*m ≤ 2*b) (by omega))
    have he := abs_add_le (residue b m) (residue (b+1) m-residue b m)
    rw [add_sub_cancel] at he
    linarith [ih (by omega)]

/-- Uniform in b, for the range needed in a doubling cycle. -/
theorem cdf_approx {b m : ℕ} (hm : 0 < m) (hb : b ≤ 6*m) :
    |lower b m - (1-Φ (Y b m))| ≤ cdfC/√(m:ℝ) := by
  have hh := residue_le hm hb
  rw [le_div_iff₀' (by positivity : 0 < √(m:ℝ)),←abs_of_nonneg (sqrt_nonneg (m:ℝ)),
    ←abs_mul,show lower b m-(1-Φ (Y b m))=lower b m+Φ (Y b m)-1 by ring]
  refine hh.trans ?_
  unfold cdfC
  have := gridC_pos
  gcongr
  linarith [arctan_lt_pi_div_two (Y b m)]

end RunAppend
