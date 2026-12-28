module

public import Paper.LogEnclosures
public import Paper.Limits

@[expose] public section

/-! Decimal enclosures for the endpoints of the two growth spectra. -/

open Real
open scoped goldenRatio
noncomputable section
namespace RunAppend

theorem phi_tight : 1.6180339887498 < φ ∧ φ < 1.6180339887500 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hp := Real.sqrt_nonneg 5
  unfold goldenRatio
  constructor <;> nlinarith

theorem phi_log_tight : 0.4812118250594 < log φ ∧ log φ < 0.4812118250598 :=
  ⟨ln_phiLo.1.trans (Real.log_lt_log (by norm_num) phi_tight.1),
   (Real.log_lt_log goldenRatio_pos phi_tight.2).trans ln_phiHi.2⟩

private theorem cross_delta {t : ℝ} (h : 5 ≤ t) (h' : t ≤ 6) :
    t*(G t-G (t/2)) =
      (t-1)*log ((t-1)/4) - (t-2)*log ((t-2)/4) - (t-4)*log 2 := by
  have hp : 0 < t := by linarith
  rw [G_high (by linarith : 3 ≤ t), G_low (by linarith : t/2 ≤ 3), Ecurve,entropy,
      show t-1-1=t-2 by ring, Real.log_div (by linarith : t-1 ≠ 0) (by norm_num),
      Real.log_div (by linarith : t-2 ≠ 0) (by norm_num), log_four]
  field_simp
  ring

theorem crossing_tight : 5.4034978790 < crossing ∧ crossing < 5.4034978792 := by
  constructor
  · have h := cross_delta (t:=5.4034978790) (by norm_num) (by norm_num)
    rw [show ((5.4034978790:ℝ)-1)/4 = 1.10087446975 by norm_num,
      show ((5.4034978790:ℝ)-2)/4 = 0.85087446975 by norm_num] at h
    have hm : G (5.4034978790/2) < G 5.4034978790 := by
      linarith [ln_firstLo.1,ln_secondLo.2,two_log_tight.2]
    rcases lt_trichotomy 5.4034978790 crossing with h'|h'|h'
    · exact h'
    · rw [h',crossing_eq] at hm
      exact (lt_irrefl _ hm).elim
    · exact (not_lt_of_ge hm.le (crossing_right h' (by linarith [c_bounds.1]))).elim
  · have h := cross_delta (t:=5.4034978792) (by norm_num) (by norm_num)
    rw [show ((5.4034978792:ℝ)-1)/4 = 1.1008744698 by norm_num,
      show ((5.4034978792:ℝ)-2)/4 = 0.8508744698 by norm_num] at h
    have hm : G 5.4034978792 < G (5.4034978792/2) := by
      linarith [ln_firstHi.2,ln_secondHi.1,two_log_tight.1]
    rcases lt_trichotomy crossing 5.4034978792 with h'|h'|h'
    · exact h'
    · rw [←h',crossing_eq] at hm
      exact (lt_irrefl _ hm).elim
    · exact (not_lt_of_ge hm.le (crossing_left (by linarith [c_bounds.2]) h')).elim

theorem floor_tight : 0.43659218744 < floorG ∧ floorG < 0.43659218747 := by
  have h : 0 < crossing/2 := by linarith [crossing_bounds.1]
  have h' : 0 < crossing/2-1 := by linarith [crossing_bounds.1]
  rw [floorG, crossing_eq, G_low (by linarith [crossing_bounds.2] : crossing/2 ≤ 3)]
  constructor
  · rw [lt_div_iff₀ h]
    linarith [mul_lt_mul_of_pos_left two_log_tight.1 h', crossing_tight.1]
  · rw [div_lt_iff₀ h]
    linarith [mul_lt_mul_of_pos_left two_log_tight.2 h', crossing_tight.2]

theorem five_base_tight : 1.5474248890 < exp floorG ∧ exp floorG < 1.5474248892 := by
  rw [← Real.log_lt_log_iff (by norm_num) (Real.exp_pos _),
    ← Real.log_lt_log_iff (Real.exp_pos _) (by norm_num), Real.log_exp]
  constructor <;> linarith [ln_expLo.2,ln_expHi.1,floor_tight.1,floor_tight.2]

theorem five_exponent_tight :
    0.9072765146 < floorG / log φ ∧ floorG / log φ < 0.9072765147 := by
  have hp := Real.log_pos one_lt_goldenRatio
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith [phi_log_tight.1,phi_log_tight.2,floor_tight.1,floor_tight.2]

theorem c_tight : 3.6180339887498 < c ∧ c < 3.61803398875 := by
  rw [c,tau_eq]
  constructor <;> linarith [phi_tight.1,phi_tight.2]

theorem center_65_tight : 64.885 < c * 2^4 + 4 + 3 ∧ c * 2^4 + 4 + 3 < 64.895 := by
  constructor <;> linarith [c_tight.1,c_tight.2]

private theorem c_log_tight : 1.2859307812760 < log c ∧ log c < 1.2859307812773 := by
  have hp : 0 < c := by linarith [c_bounds.1]
  have hl := ln_cLo.1.trans (Real.log_lt_log (by norm_num)
    (by linarith [c_tight.1] : (0.90450849718745:ℝ) < c/4))
  have hu := (Real.log_lt_log (by positivity : 0 < c/4)
    (by linarith [c_tight.2] : c/4 < 0.9045084971875)).trans ln_cHi.2
  rw [Real.log_div hp.ne' (by norm_num),log_four] at hl hu
  constructor <;> linarith [two_log_tight.1,two_log_tight.2]

theorem alpha_tight : 0.694241913629 < α ∧ α < 0.694241913632 := by
  have hp : 0 < log 2 := by linarith [two_log_tight.1]
  rw [α,Real.logb, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith [phi_log_tight.1,phi_log_tight.2,two_log_tight.1,two_log_tight.2]

private theorem ca_log_tight : 0.89274704638 < log (c^α) ∧ log (c^α) < 0.89274704640 := by
  rw [Real.log_rpow (by linarith [c_bounds.1] : 0 < c)]
  constructor
  · calc
      _ < (0.694241913629:ℝ)*1.2859307812760 := by norm_num
      _ < _ := mul_lt_mul_of_pos_of_nonneg' alpha_tight.1 c_log_tight.1.le (by norm_num) alpha_pos.le
  · calc
      _ < (0.694241913632:ℝ)*1.2859307812773 :=
        mul_lt_mul_of_pos_of_nonneg' alpha_tight.2 c_log_tight.2.le
          (by linarith [c_log_tight.1]) (by norm_num)
      _ < _ := by norm_num

private theorem ca_tight : 2.4418282618 < c^α ∧ c^α < 2.4418282620 := by
  have hp : 0 < c := by linarith [c_bounds.1]
  have hq : 0 < c^α/2 := by positivity
  have h₁ : log 1.2209141309 < log (c^α/2) := by
    rw [Real.log_div (by positivity) (by norm_num)]
    linarith [ln_powLo.2,ca_log_tight.1,two_log_tight.2]
  have h₂ : log (c^α/2) < log 1.220914131 := by
    rw [Real.log_div (by positivity) (by norm_num)]
    linarith [ln_powHi.1,ca_log_tight.2,two_log_tight.1]
  rw [Real.log_lt_log_iff (by norm_num) hq] at h₁
  rw [Real.log_lt_log_iff hq (by norm_num)] at h₂
  constructor <;> linarith

private theorem sqrt5_tight : 2.236067977499 < √5 ∧ √5 < 2.236067977500 := by
  have h := Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))
  have hp := Real.sqrt_nonneg 5
  constructor <;> nlinarith

theorem endpoint_tight : 3.53384705 < endpoint ∧ endpoint < 3.53384707 := by
  have hp := goldenRatio_pos
  have hq : 0 < c := by linarith [c_bounds.1]
  unfold endpoint
  constructor
  · calc
      _ < (2:ℝ) * 1.6180339887498 * 2.4418282618 / 2.236067977500 := by norm_num
      _ ≤ _ := by
        gcongr
        · exact phi_tight.1.le
        · exact ca_tight.1.le
        · exact sqrt5_tight.2.le
  · calc
      _ ≤ (2:ℝ) * 1.6180339887500 * 2.4418282620 / 2.236067977499 := by
        gcongr
        · exact phi_tight.2.le
        · exact ca_tight.2.le
        · exact sqrt5_tight.1.le
      _ < _ := by norm_num

theorem upper_endpoint_tight : 5.7178846 < φ * endpoint ∧ φ * endpoint < 5.7178847 := by
  have hp : 0 < endpoint := by linarith [endpoint_tight.1]
  constructor
  · calc
      _ < (1.6180339887498:ℝ) * 3.53384705 := by norm_num
      _ ≤ _ := by gcongr
                  · exact phi_tight.1.le
                  · exact endpoint_tight.1.le
  · calc
      _ ≤ (1.6180339887500:ℝ) * 3.53384707 := by
        gcongr
        · exact phi_tight.2.le
        · exact endpoint_tight.2.le
      _ < _ := by norm_num

end RunAppend
