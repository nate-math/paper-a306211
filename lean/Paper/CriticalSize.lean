module

public import Paper.Critical

@[expose] public section

/-! Explicit integer window lengths at any prescribed point of the critical scale. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
namespace RunAppend

def criticalSize (u : ℝ) (N : ℕ) := ⌊φ^(u*√(timeN N))⌋₊

variable {u : ℝ}

theorem criticalSize_pos (hu : 0 ≤ u) (N : ℕ) : 0 < criticalSize u N :=
  Nat.le_floor (by push_cast; exact one_le_rpow one_lt_goldenRatio.le (mul_nonneg hu (sqrt_nonneg _)))

theorem criticalSize_small (u : ℝ) : ∀ᶠ N in atTop, 4*criticalSize u N ≤ N := by
  filter_upwards [eventually_ge_atTop 16,
    (tendsto_sqrt_atTop.comp time_top).eventually (eventually_ge_atTop (2*u)),
    time_top.eventually (eventually_ge_atTop 0)] with N hn he hp
  have hi : 2*u ≤ √(timeN N) := he
  have hl : 2*(u*√(timeN N)) ≤ timeN N := by
    nlinarith [sq_sqrt hp,mul_le_mul_of_nonneg_right hi (sqrt_nonneg (timeN N))]
  have hh : (criticalSize u N:ℝ)^2 ≤ N := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.floor_le (rpow_nonneg goldenRatio_pos.le _)) 2).trans ?_
    rw [←rpow_mul_natCast goldenRatio_pos.le,←time_power (by omega : 0 < N)]
    apply rpow_le_rpow_of_exponent_le one_lt_goldenRatio.le
    push_cast; linarith
  have ht : (16:ℝ) ≤ N := by exact_mod_cast hn
  exact_mod_cast (by nlinarith [sq_nonneg ((criticalSize u N:ℝ)-4)]
    : 4*(criticalSize u N:ℝ) ≤ N)

theorem criticalSize_valid (hu : 0 ≤ u) :
    ∀ᶠ N in atTop, 0 < criticalSize u N ∧ criticalSize u N ≤ N :=
  (criticalSize_small u).mono fun N hn => ⟨criticalSize_pos hu N,by omega⟩

theorem criticalSize_scale (hu : 0 ≤ u) :
    Tendsto (fun N => logWidth N (criticalSize u N)) atTop (𝓝 u) := by
  refine const_approach ?_ ((tendsto_sqrt_atTop.comp time_top).const_div_atTop (logb φ 2))
  filter_upwards [time_top.eventually (eventually_gt_atTop 0)] with N hn
  have hh := criticalSize_pos hu N
  have hp := goldenRatio_pos
  have hr := rpow_pos_of_pos hp (u*√(timeN N))
  have hl : (criticalSize u N:ℝ) ≤ φ^(u*√(timeN N)) := Nat.floor_le hr.le
  have hc : (1:ℝ) ≤ criticalSize u N := by exact_mod_cast hh
  have he : φ^(u*√(timeN N)) ≤ 2*criticalSize u N := by
    have hd : φ^(u*√(timeN N)) < (criticalSize u N:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have h₁ := logb_le_logb_of_le one_lt_goldenRatio (by positivity) hl
  have h₂ := logb_le_logb_of_le one_lt_goldenRatio hr he
  rw [logb_mul (by norm_num) (by positivity)] at h₂
  rw [logb_rpow_eq_mul_logb_of_pos hp,logb_self_eq_one one_lt_goldenRatio,mul_one] at h₁ h₂
  change |timeN (criticalSize u N)/√(timeN N)-u| ≤ logb φ 2/√(timeN N)
  rw [div_sub' (by positivity),abs_div,abs_of_pos (sqrt_pos.mpr hn)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold timeN at *
  rw [abs_le]
  constructor <;> linarith [logb_nonneg one_lt_goldenRatio (show (1:ℝ) ≤ 2 by norm_num)]

theorem critical_example (hu : 0 < u) (y : ℝ) :
    mismatch y (u*√c) ∈ Ioo (0:ℝ) 1 ∧
    Tendsto (fun k => TV (peakPrefix y k) (criticalSize u (peakPrefix y k))) atTop
      (𝓝 (mismatch y (u*√c))) ∧
    Tendsto (fun k => seeFive (peakPrefix y k) (criticalSize u (peakPrefix y k))) atTop
      (𝓝 (mismatch y (u*√c))) :=
  ⟨mismatch_mem _ (mul_pos hu (sqrt_pos.mpr c_pos)),
    critical_windows (criticalSize_valid hu.le) (criticalSize_scale hu.le) y⟩

end RunAppend
