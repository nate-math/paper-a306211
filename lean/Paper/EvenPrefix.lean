module

public import Paper.ClockNear

@[expose] public section

noncomputable section Inserted

/-! Counting a prefix of the newly appended run lengths. Its natural
time is log_φ B, even if B is a very small fraction of the generation. -/
open Real Filter Topology
open scoped goldenRatio
namespace RunAppend

def offset (N : ℕ) := N-L (previous N)
def added (i a B : ℕ) : ℝ := ((R (W a)).take B).count i

theorem previous_succ {N : ℕ} (hn : 0 < loc N) : previous N+1 = loc N :=
  Nat.sub_add_cancel hn

theorem offset_pos {N : ℕ} (hn : 0 < loc N) : 0 < offset N :=
  Nat.sub_pos_of_lt (loc_lower hn)

theorem offset_le (N : ℕ) : offset N ≤ N := Nat.sub_le _ _

theorem R_nested {a b : ℕ} (ha : 4 ≤ a) (h : a ≤ b) : R (W a) <+: R (W b) := by
  induction h with
  | refl => exact List.prefix_refl _
  | @step b hb ih =>
    rw [block_rule b (ha.trans hb)]
    exact ih.trans (List.prefix_append _ _)

theorem step_len {a : ℕ} (ha : 0 < a) : L (a+1) = L a+(R (W a)).length := by
  rw [L,W_pos_step ha,List.length_append,L]

theorem jump_at {a : ℕ} (ha : 0 < a) (i : ℕ) :
    jump i a = ((R (W a)).count i:ℝ) := by
  simp [jump,cum,countAt,cnt,W_pos_step ha,List.count_append]

theorem added_le {a : ℕ} (ha : 0 < a) (i B : ℕ) :
    0 ≤ added i a B ∧ added i a B ≤ jump i a ∧ added i a B ≤ B := by
  rw [jump_at ha]
  refine ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (prefix_count (List.take_prefix _ _) _),
    Nat.cast_le.mpr (List.count_le_length.trans ?_)⟩
  rw [List.length_take]
  exact min_le_left _ _

theorem offset_size {N : ℕ} (hn : 2 ≤ loc N) : offset N ≤ (R (W (previous N))).length := by
  have h := loc_upper N
  rw [←previous_succ (by omega : 0 < loc N),step_len (by unfold previous; omega)] at h
  unfold offset; omega

theorem offset_count {N : ℕ} (hn : 2 ≤ loc N) (i : ℕ) :
    counts i N = cum i (previous N) + added i (previous N) (offset N) := by
  have hu : N ≤ L (previous N+1) := by rw [previous_succ (by omega)]; exact loc_upper _
  rw [counts,hist,initial_split (by unfold previous; omega : 0 < previous N)
    (loc_lower (by omega : 0 < loc N)).le hu,List.count_append]
  simp [cum,countAt,cnt,added,offset]

theorem length_step_lower :
    ∀ᶠ n in atTop, 3*L n ≤ 2*L (n+1) := by
  filter_upwards [eventually_gt_atTop 0,
    length_ratio.eventually (le_mem_nhds (by linarith [phi_bounds.1] : (3:ℝ)/2 < φ))]
    with n hn he
  have h : 3*lengthR n ≤ 2*lengthR (n+1) := by linarith [(le_div_iff₀ (L_pos hn)).mp he]
  unfold lengthR at h
  exact_mod_cast h

theorem covers_two_steps :
    ∀ᶠ n : ℕ in atTop, L n ≤ (R (W (n+2))).length := by
  filter_upwards [length_step_lower,(tendsto_add_atTop_nat 1).eventually length_step_lower,
    (tendsto_add_atTop_nat 2).eventually length_step_lower] with n ha hb hc
  change 3*L (n+1) ≤ 2*L (n+2) at hb
  rw [step_len (by omega : 0 < n+2)] at hc
  omega

theorem added_compare {a B : ℕ} (ha : 4 ≤ a) (hb : B ≤ (R (W a)).length)
    (hB : 4 ≤ previous B) (hc : L (loc B) ≤ (R (W (loc B+2))).length) (i : ℕ) :
    jump i (previous B) ≤ added i a B ∧ added i a B ≤ jump i (loc B+2) := by
  have h₁ : loc B ≤ a := loc_iff.mpr (hb.trans (R_length_bound _))
  have h₂ : B ≤ (R (W (loc B+2))).length := (loc_upper B).trans hc
  have h₃ : 0 < loc B := by unfold previous at hB; omega
  rw [jump_at (by omega : 0 < previous B),jump_at (by omega : 0 < loc B+2)]
  constructor
  · have he := (R_nested hB (by unfold previous; omega : previous B ≤ a)).take B
    have hl : (R (W (previous B))).length ≤ B := (R_length_bound _).trans (loc_lower h₃).le
    rw [List.take_of_length_le hl] at he
    exact Nat.cast_le.mpr (prefix_count he _)
  · apply Nat.cast_le.mpr
    apply prefix_count
    rcases le_total a (loc B+2) with h|h
    · exact (List.take_prefix _ _).trans (R_nested ha h)
    have he := (R_nested (by unfold previous at hB; omega) h).take B
    have hl := he.eq_of_length (by simp [List.length_take,min_eq_left hb,min_eq_left h₂])
    rw [←hl]
    exact List.take_prefix _ _

theorem added_estimate :
    ∀ᶠ B in atTop, ∀ a, 4 ≤ a → B ≤ (R (W a)).length →
      |12*added 4 a B - timeN B^3| ≤ 13000*timeN B^2*logTime B := by
  filter_upwards [near_loc,loc_top.eventually covers_two_steps] with B he hc
  intro a ha hb
  have h₁ := he (previous B) le_rfl (by unfold previous; omega)
  have h₂ := he (loc B+2) (by unfold previous; omega) le_rfl
  have h₃ := added_compare ha hb (le_trans (by decide) h₁.large) hc 4
  rw [abs_le,logTime]
  constructor <;> linarith [abs_le.mp h₁.step_four,abs_le.mp h₂.step_four]

theorem time_nonneg {B : ℕ} (hb : 0 < B) : 0 ≤ timeN B :=
  logb_nonneg one_lt_goldenRatio (by exact_mod_cast hb)

theorem time_sq_log_top :
    Tendsto (fun N => timeN N^2*logTime N) atTop atTop :=
  by simpa only [sq] using (time_top.atTop_mul_atTop₀ time_top).atTop_mul_atTop₀ logTime_top

theorem offset_four :
    ∀ᶠ N in atTop, |12*added 4 (previous N) (offset N) - timeN (offset N)^3| ≤
      13000*timeN N^2*logTime N := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp added_estimate
  filter_upwards [near_previous,time_sq_log_top.eventually
    (eventually_ge_atTop (12*(b:ℝ)+timeN b^3))] with N hn hh
  have hp : 5 ≤ loc N := by have := hn.large; unfold previous at this; omega
  have ho := offset_pos (by omega : 0 < loc N)
  by_cases h : b ≤ offset N
  · refine (hb _ h _ (le_trans (by decide) hn.large) (offset_size (by omega))).trans ?_
    have he := time_mono ho (offset_le N)
    have ht := time_nonneg ho
    have hu : 0 ≤ logTime N := zero_le_one.trans hn.log
    by_cases ht' : 0 < timeN (offset N)
    · have hl : logTime (offset N) ≤ logTime N :=
        logb_le_logb_of_le (by norm_num) ht' he
      exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by gcongr) hu)
    · rw [le_antisymm (le_of_not_gt ht') ht]
      simp; positivity
  · have h₁ := added_le (by have := hn.large; omega : 0 < previous N) 4 (offset N)
    have h₂ : (offset N:ℝ) ≤ b := Nat.cast_le.mpr (by omega)
    have h₃ : 0 ≤ timeN (offset N) := time_nonneg ho
    have h₄ : timeN (offset N)^3 ≤ timeN b^3 := by gcongr; exact time_mono ho (by omega)
    have h₅ := pow_nonneg h₃ 3
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) b]

end RunAppend

end Inserted

noncomputable section EvenPrefix

/-! Uniform estimates for twos and fours in arbitrary prefixes.
The terms of cubic order retain the distance from the preceding join. -/
open Real Filter Topology
open scoped goldenRatio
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

end EvenPrefix

noncomputable section Occurrence

/-! Connecting count functions to positions in the one-based OEIS sequence. -/
open Real Filter Topology Finset
namespace RunAppend

theorem initial_next (N : ℕ) : initial (N+1) = initial N ++ [term (N+1)] := by
  have he := List.take_add_one (l:=initial (N+1)) (i:=N)
  rw [initial_take (le_refl _),initial_take (Nat.le_succ N),initial_term (Nat.lt_succ_self N)] at he
  exact he

theorem hist_next (i N : ℕ) :
    hist i (N+1) = hist i N + if term (N+1)=i then 1 else 0 := by
  simp [hist,initial_next,List.count_singleton]

def indices (i N : ℕ) := (range N).filter fun j => term (j+1)=i

theorem indices_card (i N : ℕ) : (indices i N).card = hist i N := by
  unfold indices
  rw [card_filter]
  induction N with
  | zero => simp [hist,initial]
  | succ n ih => rw [sum_range_succ,ih,hist_next]

open scoped Classical in
def chance (i N : ℕ) (P : ℕ → Prop) :=
  (((indices i N).filter fun j => P (j+1)).card : ℝ)/(indices i N).card

theorem chance_cut (i N m : ℕ) (h : m ≤ N) {P : ℕ → Prop}
    (hp : ∀ j : ℕ, 0 < j → (P j ↔ j ≤ m)) :
    chance i N P = counts i m / counts i N := by
  classical
  have he : ((indices i N).filter fun j => P (j+1)) = indices i m := by
    ext j
    simp only [indices,mem_filter,mem_range,hp _ (Nat.succ_pos _)]
    constructor
    · rintro ⟨⟨_,ht⟩,hle⟩; exact ⟨by omega,ht⟩
    · rintro ⟨hl,ht⟩; exact ⟨⟨by omega,ht⟩,by omega⟩
  rw [chance,he,indices_card,indices_card]
  rfl

theorem hit_count (j : ℕ) : j ≤ hist 4 (L (11+j)) := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    simp only [hist,initial_full] at *
    rw [←Nat.add_assoc,W_pos_step (by omega),List.count_append]
    have := List.count_pos_iff.mpr (next_all (11+j) 4 (by omega) (by decide) (by decide))
    omega

theorem four_exists (j : ℕ) : ∃ N, j ≤ hist 4 N := ⟨_,hit_count j⟩

/-- A306222, with fourPosition 0 set to 0. -/
def fourPosition (j : ℕ) := Nat.find (four_exists j)

theorem fourPosition_le {j N : ℕ} : fourPosition j ≤ N ↔ j ≤ hist 4 N :=
  ⟨fun h => (Nat.find_spec (four_exists j)).trans (hist_mono _ h),Nat.find_min' (four_exists _)⟩

theorem fourPosition_ge (j : ℕ) : j ≤ fourPosition j :=
  (fourPosition_le.mp le_rfl).trans (hist_le _ _)

theorem fourPosition_top : Tendsto fourPosition atTop atTop :=
  tendsto_atTop_mono fourPosition_ge tendsto_id

theorem fourPosition_spec {j : ℕ} (hj : 0 < j) :
    term (fourPosition j)=4 ∧ hist 4 (fourPosition j)=j ∧ hist 4 (fourPosition j-1)=j-1 := by
  have he := fourPosition_ge j
  have hl : hist 4 (fourPosition j-1) < j :=
    lt_of_not_ge (mt fourPosition_le.mpr (by omega))
  have hu : j ≤ hist 4 (fourPosition j) := fourPosition_le.mp le_rfl
  have h := hist_next 4 (fourPosition j-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ fourPosition j)] at h
  split at h <;> omega

theorem fourPosition_first : fourPosition 1 = 60 := by
  have he : hist 4 59 = 0 ∧ hist 4 60 = 1 := by decide +kernel
  have hh : ¬fourPosition 1 ≤ 59 := mt fourPosition_le.mp (by omega)
  have hu := fourPosition_le.mpr (by omega : 1 ≤ hist 4 60)
  omega

end RunAppend

end Occurrence
