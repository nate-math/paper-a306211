module

public import Paper.Normal

@[expose] public section

/-! A uniform local limit theorem with a summable error.
The constants in this module are intentionally generous. -/

open Real
open scoped goldenRatio
noncomputable section
namespace RunAppend

theorem exp_span {u v B : ℝ} (hu : u ≤ B) (hv : v ≤ B) :
    |exp u - exp v| ≤ exp B * |u-v| := by
  have h (a b : ℝ) (ha : a ≤ B) : exp a - exp b ≤ exp B * |a-b| := by
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (b-a)) (exp_pos a).le
    rw [←exp_add,add_sub_cancel] at he
    refine le_trans (b:=exp a*(a-b)) (by linarith) ?_
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ha) (abs_nonneg _))
  have hvu := h v u hv
  rw [abs_sub_comm v] at hvu
  exact abs_le.mpr ⟨by linarith, h u v hu⟩

theorem damp (a u : ℝ) :
    exp (a - u^2/81) * (1+|u|)^5 ≤ exp (a+600) := by
  have hp := add_one_le_exp |u|
  rw [add_comm |u|] at hp
  calc
    _ ≤ exp (a-u^2/81) * (exp |u|)^5 := by gcongr
    _ = exp (a-u^2/81 + (5:ℕ)*|u|) := by rw [exp_add,Real.exp_nat_mul]
    _ ≤ _ := by
      apply exp_le_exp.mpr
      push_cast
      nlinarith [sq_nonneg (2*|u| - 405),sq_abs u]

theorem log_gap {b m : ℕ} (hm : 0 < m) (hz : (b:ℝ)/m ∈ Zone) :
    √(m:ℝ)*|log (√(m:ℝ)*mass b m) - log (gaussian (Y b m))| ≤
      13 * (1+|dev b m|)^3 := by
  obtain ⟨hb,_,hl⟩ := zone_nat hm hz
  have h₁ := prefactor_span hz
  have h₂ := remBin_bound hm hb
  have h₃ := rate_taylor hz
  have ha : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hs : 1 ≤ √(m:ℝ) := Real.one_le_sqrt.mpr ha
  have ht : √(m:ℝ) ≤ (m:ℝ) := by nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (m:ℝ))]
  have hr : √(m:ℝ) * |remBin b m| ≤ 1 :=
    (mul_le_mul ht h₂ (abs_nonneg _) (by positivity)).trans_eq
      (mul_one_div_cancel (by positivity))
  have hd : |dev b m| = √(m:ℝ)*|(b:ℝ)/m-τ| := by
    rw [dev_eq hm,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  have hd' : |dev b m|^3 = √(m:ℝ)*m*|(b:ℝ)/m-τ|^3 := by
    rw [hd,mul_pow,pow_succ (√(m:ℝ)) 2,sq_sqrt (by positivity)]; ring
  rw [mass_log hm hl,gaussian_log, Y_rate hm, ← abs_of_nonneg (sqrt_nonneg (m:ℝ)),
    ←abs_mul, abs_le]
  have a := mul_le_mul_of_nonneg_left (abs_le.mp h₁).1 (sqrt_nonneg (m:ℝ))
  have a' := mul_le_mul_of_nonneg_left (abs_le.mp h₁).2 (sqrt_nonneg (m:ℝ))
  have e := mul_le_mul_of_nonneg_left (abs_le.mp h₃).1
    (show 0 ≤ √(m:ℝ)*m by positivity)
  have e' := mul_le_mul_of_nonneg_left (abs_le.mp h₃).2
    (show 0 ≤ √(m:ℝ)*m by positivity)
  rw [← abs_of_nonneg (sqrt_nonneg (m:ℝ)),←abs_mul,abs_le] at hr
  have h : 2*|dev b m| + 1 + 10*|dev b m|^3 ≤ 13*(1+|dev b m|)^3 := by
    nlinarith [abs_nonneg (dev b m),show 0 ≤ |dev b m|^3 by positivity]
  rw [hd',hd] at h
  rw [hd]
  constructor <;> linarith only [a,a',e,e',hr,h]

theorem log_ceiling {b m : ℕ} (hm : 0 < m) (hz : (b:ℝ)/m ∈ Zone) :
    log (√(m:ℝ)*mass b m) ≤ prefactor τ+12-(dev b m)^2/81 ∧
    log (gaussian (Y b m)) ≤ prefactor τ+12-(dev b m)^2/81 := by
  obtain ⟨hb,_,hl⟩ := zone_nat hm hz
  have h₁ := prefactor_span hz
  have h₂ := (remBin_bound hm hb).trans (one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast hm : (1:ℝ) ≤ m))
  have h₃ := mul_le_mul_of_nonneg_left (rate_lower hz) (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  have h₄ : |(b:ℝ)/m-τ| ≤ 5 := by
    rw [abs_le]; constructor <;> linarith [hz.1,hz.2,tau_bounds.1,tau_bounds.2]
  constructor
  · rw [mass_log hm hl,dev_scale hm]
    linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).2]
  · rw [gaussian_log,dev_sq]
    have he : σ^2 ≤ 6 := by nlinarith [sigma_bounds.1,sigma_bounds.2]
    nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg (Y b m))]

def localC := 13 * exp (prefactor τ + 12 + 600)
theorem localC_pos : 0 < localC := by unfold localC; positivity

/-- Uniform, with an integrable weight on the error. -/
theorem local_limit {b m : ℕ} (hm : 0 < m) (hz : (b:ℝ)/m ∈ Zone) :
    √(m:ℝ) * (1 + (Y b m)^2) * |√(m:ℝ) * mass b m - gaussian (Y b m)| ≤ localC := by
  have hp := mass_pos (zone_nat hm hz).2.2.le
  obtain ⟨h₁,h₂⟩ := log_ceiling hm hz
  have he := exp_span h₁ h₂
  rw [exp_log (by positivity),exp_log (gaussian_pos _)] at he
  have h₃ := log_gap hm hz
  have h₄ : 1 + (Y b m)^2 ≤ (1+|dev b m|)^2 := by
    nlinarith [sq_abs (dev b m),Y_sq_le b m,abs_nonneg (dev b m)]
  calc
    _ ≤ √(m:ℝ) * (1 + |dev b m|)^2 *
        (exp (prefactor τ+12-(dev b m)^2/81) *
        |log (√(m:ℝ)*mass b m) - log (gaussian (Y b m))|) := by gcongr
    _ = exp (prefactor τ+12-(dev b m)^2/81) * (1+|dev b m|)^2 *
        (√(m:ℝ) * |log (√(m:ℝ)*mass b m) - log (gaussian (Y b m))|) := by ring
    _ ≤ exp (prefactor τ+12-(dev b m)^2/81) * (1+|dev b m|)^2 *
        (13*(1+|dev b m|)^3) := by gcongr
    _ = 13 * (exp (prefactor τ+12-(dev b m)^2/81) * (1+|dev b m|)^5) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (damp _ _) (by norm_num)

theorem point_error {b m : ℕ} (hm : 0 < m) (hz : (b:ℝ)/m ∈ Zone) :
    |√(m:ℝ)*mass b m - gaussian (Y b m)| ≤ localC / √(m:ℝ) := by
  rw [le_div_iff₀ (by positivity : 0 < √(m:ℝ)),mul_comm]
  refine le_trans ?_ (local_limit hm hz)
  gcongr
  exact le_mul_of_one_le_right (by positivity) (by nlinarith)

end RunAppend
