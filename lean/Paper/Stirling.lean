module

public import Paper.Gold
public import Mathlib.Analysis.SpecialFunctions.Stirling

@[expose] public section

/-! Stirling's formula with a uniform logarithmic error. We keep the
dependence on the aspect ratio explicit. -/

open Real Stirling Filter Topology
open scoped goldenRatio
noncomputable section
namespace RunAppend

def remFact (n : ℕ) := log (stirlingSeq n) - log (√π)

theorem tail_log_stirling {k n : ℕ} (hk : 0 < k) (h : k ≤ n) :
    log (stirlingSeq k) - log (stirlingSeq n) ≤ 1/(12*k) - 1/(12*n) := by
  induction h with
  | refl => simp
  | @step n hn ih =>
    change k ≤ n at hn
    have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hx := log_stirlingSeq_sdiff_le n
    have he : 1 / (12 * (n:ℝ) * (n + 1)) = 1/(12*n) - 1/(12*(n+1)) := by
      field_simp
      ring
    rw [he] at hx
    rw [Nat.cast_succ]
    linarith

theorem remFact_bound {k : ℕ} (hk : 0 < k) : 0 ≤ remFact k ∧ remFact k ≤ 1/(12*k) := by
  constructor
  · exact sub_nonneg.mpr (log_le_log (by positivity) (sqrt_pi_le_stirlingSeq hk.ne'))
  · have h := tendsto_stirlingSeq_sqrt_pi.log (by positivity)
    apply le_of_tendsto ((tendsto_const_nhds (x:=log (stirlingSeq k))).sub h)
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (tail_log_stirling hk hn).trans (sub_le_self _ (by positivity))

theorem factorial_log {n : ℕ} (hn : 0 < n) :
    log (n.factorial : ℝ) = n * log n - n + log n / 2 + log (2*π) / 2 + remFact n := by
  rw [remFact,log_stirlingSeq_formula,log_sqrt pi_pos.le,log_div (by positivity) (by positivity),
      log_exp,log_mul (by positivity : (2:ℝ) ≠ 0) pi_pos.ne',
      log_mul (by positivity : (2:ℝ) ≠ 0) (by positivity)]
  ring

def remBin (b m : ℕ) := remFact b - remFact m - remFact (b-m)

theorem remBin_bound {b m : ℕ} (hm : 0 < m) (hb : 3*m ≤ 2*b) :
    |remBin b m| ≤ 1/(m:ℝ) := by
  have h₁ := remFact_bound (k:=b) (by omega)
  have h₂ := remFact_bound hm
  have h₃ := remFact_bound (k:=b-m) (by omega)
  have h₄ : 1/(12*(b:ℝ)) ≤ 1/(m:ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (by omega : m ≤ 12*b)
  have h₅ : 1/(12*((b-m:ℕ):ℝ)) ≤ 1/(6*(m:ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (by omega : 6*m ≤ 12*(b-m))
  have hz : 1/(12*(m:ℝ)) + 1/(6*(m:ℝ)) ≤ 1/(m:ℝ) := by
    field_simp; norm_num
  unfold remBin
  rw [abs_le]
  constructor <;> linarith [show (0:ℝ) ≤ 1/(m:ℝ) by positivity]

def entropy (t : ℝ) := t*log t - (t-1)*log (t-1)
def prefactor (t : ℝ) := (log t - log (t-1) - log (2*π))/2
def rate (t : ℝ) := (t+1)*log φ - entropy t

theorem choose_log {b m : ℕ} (hm : 0 < m) (hb : m < b) :
    log (b.choose m : ℝ) =
      (m:ℝ)*entropy (b/m:ℝ) - log m/2 + prefactor (b/m:ℝ) + remBin b m := by
  have hp : 0 < b-m := by omega
  have hb' : 0 < b := by omega
  have hc : 0 < (b.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hb.le
  have he : (b.choose m : ℝ) * m.factorial * (b-m).factorial = b.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hb.le
  have he' := congrArg Real.log he
  rw [log_mul (by positivity) (by positivity),log_mul hc.ne' (by positivity),
    factorial_log hb', factorial_log hm, factorial_log hp] at he'
  have ht : (b:ℝ)/m-1 = ((b-m:ℕ):ℝ)/m := by
    rw [Nat.cast_sub hb.le]; field_simp
  rw [entropy,prefactor,ht,log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity),remBin]
  have hq : (m:ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub hb.le] at he' ⊢
  rw [mul_sub (m:ℝ), ←mul_assoc (m:ℝ), ←mul_assoc (m:ℝ) ((b-m:ℝ)/m),
      mul_div_cancel₀ _ hq,mul_div_cancel₀ _ hq]
  linarith

theorem mass_pos {b m : ℕ} (hb : m ≤ b) : 0 < mass b m :=
  mul_pos (pow_pos rho_pos _) (by exact_mod_cast Nat.choose_pos hb)

theorem mass_log {b m : ℕ} (hm : 0 < m) (hb : m < b) :
    log (√(m:ℝ) * mass b m) =
      prefactor (b/m:ℝ) + remBin b m - (m:ℝ)*rate (b/m:ℝ) := by
  have hp : (0:ℝ) < m := by positivity
  rw [log_mul (by positivity) (mass_pos hb.le).ne',log_sqrt hp.le,mass,
    log_mul (pow_pos rho_pos _).ne' (by exact_mod_cast (Nat.choose_pos hb.le).ne'),
    Real.log_pow,ρ,log_inv,choose_log hm hb,rate,Nat.cast_add]
  have h : (m:ℝ)*((b:ℝ)/m) = b := mul_div_cancel₀ _ hp.ne'
  linear_combination log φ * h

end RunAppend
