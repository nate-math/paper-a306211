module

public import Paper.Curve
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! Rational enclosures for the logarithms used in the printed constants. -/

open Real Finset
open scoped goldenRatio
noncomputable section
namespace RunAppend

private def polyLog (a : ℝ) (n : ℕ) :=
  ∑ i ∈ range n, ((a-1)/(a+1))^(2*i+1) / (2*(i:ℝ)+1)

private def errLog (a : ℝ) (n : ℕ) :=
  |(a-1)/(a+1)|^(2*n+1) / (1-((a-1)/(a+1))^2)

private theorem checkLog (a : ℝ) (n : ℕ) {l u : ℝ} (ha : 0 < a)
    (hl : l/2 < polyLog a n - errLog a n)
    (hu : polyLog a n + errLog a n < u/2) : l < log a ∧ log a < u := by
  have h : |(a-1)/(a+1)| < 1 := by
    rw [abs_div,abs_of_pos (show 0 < a+1 by linarith),div_lt_iff₀ (by linarith)]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have he : (1+(a-1)/(a+1))/(1-(a-1)/(a+1)) = a := by
    have h' : 0 < 1-(a-1)/(a+1) := sub_pos.mpr (abs_lt.mp h).2
    apply (div_eq_iff h'.ne').mpr
    field_simp
    ring
  have hf := sum_range_sub_log_div_le h n
  rw [he] at hf
  change |1/2*log a - polyLog a n| ≤ errLog a n at hf
  constructor <;> linarith [(abs_le.mp hf).1,(abs_le.mp hf).2]

set_option maxHeartbeats 1000000 in
theorem two_log_tight : 0.6931471805598 < log 2 ∧ log 2 < 0.6931471805601 := by
  apply checkLog 2 15 <;> norm_num [polyLog,errLog,sum_range_succ]

theorem ln_phiLo : 0.4812118250594 < log 1.6180339887498 ∧ log 1.6180339887498 < 0.4812118250597 := by
  apply checkLog 1.6180339887498 11 <;> norm_num [polyLog,errLog,sum_range_succ]

theorem ln_phiHi : 0.4812118250595 < log 1.6180339887500 ∧ log 1.6180339887500 < 0.4812118250598 := by
  apply checkLog 1.6180339887500 11 <;> norm_num [polyLog,errLog,sum_range_succ]

theorem ln_cLo : -0.1003635798434 < log 0.90450849718745 ∧ log 0.90450849718745 < -0.1003635798431 := by
  apply checkLog 0.90450849718745 5 <;> norm_num [polyLog,errLog,sum_range_succ]

theorem ln_cHi : -0.1003635798434 < log 0.9045084971875 ∧ log 0.9045084971875 < -0.1003635798431 := by
  apply checkLog 0.9045084971875 5 <;> norm_num [polyLog,errLog,sum_range_succ]

theorem ln_powLo : 0.1995998657921 < log 1.2209141309 ∧ log 1.2209141309 < 0.1995998657925 := by
  apply checkLog 1.2209141309 7 <;> norm_num [polyLog,errLog,sum_range_succ]

theorem ln_powHi : 0.1995998658740 < log 1.220914131 ∧ log 1.220914131 < 0.1995998658744 := by
  apply checkLog 1.220914131 7 <;> norm_num [polyLog,errLog,sum_range_succ]

theorem ln_expLo : 0.4365921874033 < log 1.5474248890 ∧ log 1.5474248890 < 0.4365921874037 := by
  apply checkLog 1.5474248890 10 <;> norm_num [polyLog,errLog,sum_range_succ]

theorem ln_expHi : 0.4365921875325 < log 1.5474248892 ∧ log 1.5474248892 < 0.4365921875330 := by
  apply checkLog 1.5474248892 10 <;> norm_num [polyLog,errLog,sum_range_succ]

theorem ln_firstLo : 0.0961048364809 < log 1.10087446975 ∧ log 1.10087446975 < 0.0961048364812 := by
  apply checkLog 1.10087446975 5 <;> norm_num [polyLog,errLog,sum_range_succ]

theorem ln_secondLo : -0.1614906703964 < log 0.85087446975 ∧ log 0.85087446975 < -0.1614906703961 := by
  apply checkLog 0.85087446975 6 <;> norm_num [polyLog,errLog,sum_range_succ]

theorem ln_firstHi : 0.0961048365263 < log 1.1008744698 ∧ log 1.1008744698 < 0.0961048365267 := by
  apply checkLog 1.1008744698 5 <;> norm_num [polyLog,errLog,sum_range_succ]

theorem ln_secondHi : -0.1614906703377 < log 0.8508744698 ∧ log 0.8508744698 < -0.1614906703373 := by
  apply checkLog 0.8508744698 6 <;> norm_num [polyLog,errLog,sum_range_succ]

end RunAppend
