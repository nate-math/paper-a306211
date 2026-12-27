module

public import Paper.Inserted

@[expose] public section

/-! Uniform estimates for twos and fours in arbitrary prefixes.
The terms of cubic order retain the distance from the preceding join. -/
open Real Filter Topology
open scoped goldenRatio
noncomputable section
namespace RunAppend

def main2 (x : ℝ) := x^3/6*cubicCoeff x
def main4 (x : ℝ) := x^4/48 - x^3/6*logb 2 x
def adjust4 (N : ℕ) :=
  timeN N^3*((shiftN N-1)/12-1/2-wave (logTime N)/4) + timeN (offset N)^3/12

theorem prefix_two :
    ∀ᶠ N in atTop, |counts 2 N - main2 (timeN N)| ≤ 720*rem2 (timeN N) := by
  filter_upwards [near_previous] with N h
  have hn : 2 ≤ loc N := by have := h.large; unfold previous at this; omega
  have he := added_le (by have := h.large; omega : 0 < previous N) 2 (offset N)
  have ha := he.2.1.trans ((le_abs_self _).trans h.step_two)
  rw [offset_count hn,main2,abs_le]
  constructor <;> linarith [h.scale,he.1,abs_le.mp h.two,show 0 ≤ rem2 (timeN N) by
    unfold rem2; positivity]

theorem prefix_four_refined :
    ∀ᶠ N in atTop, |counts 4 N - (main4 (timeN N)+adjust4 N)| ≤ 3000*rem2 (timeN N) := by
  filter_upwards [near_previous,offset_four] with N h hu
  have hn : 2 ≤ loc N := by have := h.large; unfold previous at this; omega
  have he := h.four
  rw [previous_cast (by omega),cubicCoeff,abs_le] at he
  rw [abs_le,logTime] at hu
  rw [offset_count hn,main4,adjust4,shiftN,logTime,abs_le]
  constructor <;> linarith [h.scale,show 0 ≤ rem2 (timeN N) by unfold rem2; positivity]

theorem small_sq_log : Tendsto (fun x : ℝ => (logb 2 x)^2/x) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero).div_const
    (log 2)
  have h' := h.pow 2
  norm_num at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [←sqrt_eq_rpow,div_pow,div_pow,sq_sqrt hx.le,logb,div_pow,div_right_comm]

theorem rem2_small :
    ∀ᶠ N in atTop, 3000*rem2 (timeN N) ≤ timeN N^3 := by
  filter_upwards [time_top.eventually (eventually_gt_atTop 0),
    time_top.eventually (small_sq_log.eventually
      (ge_mem_nhds (by norm_num : (0:ℝ) < 1/3000)))] with N hp hh
  have he := (div_le_iff₀ hp).mp hh
  unfold rem2
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg (timeN N))]

theorem offset_cube : ∀ᶠ N in atTop,
    0 ≤ timeN (offset N)^3 ∧ timeN (offset N)^3 ≤ timeN N^3 := by
  filter_upwards [loc_top.eventually (eventually_gt_atTop 0)] with N hn
  have hp := offset_pos hn
  exact ⟨pow_nonneg (time_nonneg hp) _,pow_le_pow_left₀ (time_nonneg hp)
    (time_mono hp (offset_le N)) _⟩

theorem adjust_bound : ∀ᶠ N in atTop, |adjust4 N| ≤ (clockE+7)*timeN N^3 := by
  filter_upwards [clock_shift,offset_cube,time_top.eventually (eventually_gt_atTop 0)]
    with N hh ho hp
  have he : |(shiftN N-1)/12-1/2-wave (logTime N)/4| ≤ clockE+7 := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hh,abs_le.mp (wave_bound (logTime N)),clockE_nn]
  have hi := mul_le_mul_of_nonneg_left (abs_le.mp he).1 (pow_nonneg hp.le 3)
  have hu : (shiftN N-1)/12-1/2-wave (logTime N)/4 ≤ clockE+6.5 := by
    linarith [abs_le.mp hh,abs_le.mp (wave_bound (logTime N)),clockE_nn]
  rw [adjust4,abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hu (pow_nonneg hp.le 3),pow_pos hp 3]

theorem prefix_four :
    ∀ᶠ N in atTop, |counts 4 N - main4 (timeN N)| ≤ (clockE+8)*timeN N^3 := by
  filter_upwards [prefix_four_refined,rem2_small,adjust_bound] with N hf hr ha
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hf,abs_le.mp ha]

theorem prefix_two_simple :
    ∀ᶠ N in atTop, |counts 2 N - timeN N^3/6*logTime N| ≤ 6*timeN N^3 := by
  filter_upwards [prefix_two,rem2_small,time_top.eventually (eventually_gt_atTop 0)]
    with N ht he hp
  have hw := abs_le.mp (wave_bound (logTime N))
  have h₁ := mul_le_mul_of_nonneg_left hw.1 (pow_nonneg hp.le 3)
  have h₂ := mul_le_mul_of_nonneg_left hw.2 (pow_nonneg hp.le 3)
  rw [main2,cubicCoeff,←logTime,abs_le] at ht
  rw [abs_le]
  constructor <;> linarith [pow_pos hp 3]

theorem prefix_even_sum :
    ∀ᶠ N in atTop, |counts 2 N + counts 4 N - timeN N^4/48| ≤ (clockE+14)*timeN N^3 := by
  filter_upwards [prefix_four,prefix_two_simple] with N hf ht
  rw [main4,←logTime,abs_le] at hf
  rw [abs_le]
  constructor <;> linarith [abs_le.mp ht]

theorem two_equiv :
    Tendsto (fun N => counts 2 N/(timeN N^3*logTime N)) atTop (𝓝 (1/6)) := by
  refine const_approach ?_ (logTime_top.const_div_atTop 6)
  filter_upwards [prefix_two_simple,time_top.eventually (eventually_gt_atTop 0),
    logTime_top.eventually (eventually_gt_atTop 0)] with N ht hp hl
  rw [div_sub' (by positivity : timeN N^3*logTime N ≠ 0),abs_div,abs_of_pos (by positivity :
    0 < timeN N^3*logTime N),div_le_iff₀ (by positivity)]
  have he : 6/logTime N*(timeN N^3*logTime N) = 6*timeN N^3 := by field_simp
  rw [he,abs_le]
  constructor <;> linarith [abs_le.mp ht]

theorem four_equiv :
    Tendsto (fun N => counts 4 N/timeN N^4) atTop (𝓝 (1/48)) := by
  have he := (time_top.const_div_atTop (clockE+8)).add
    (((logb_small 2).comp time_top).div_const 6)
  norm_num at he
  refine const_approach ?_ he
  filter_upwards [prefix_four,time_top.eventually (eventually_gt_atTop 0),
    logTime_top.eventually (eventually_gt_atTop 0)] with N ht hp hl
  rw [div_sub' (by positivity : timeN N^4 ≠ 0),abs_div,abs_of_pos (by positivity :
    0 < timeN N^4),div_le_iff₀ (by positivity)]
  have h₁ : ((clockE+8)/timeN N+logb 2 (timeN N)/timeN N/6)*timeN N^4 =
      (clockE+8)*timeN N^3 + timeN N^3/6*logTime N := by
    rw [logTime]; field_simp
  rw [h₁,abs_le]
  rw [main4,←logTime,abs_le] at ht
  constructor <;> linarith [mul_pos (pow_pos hp 3) hl]

end RunAppend
