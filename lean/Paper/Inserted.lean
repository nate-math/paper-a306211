module

public import Paper.ClockNear
public import Paper.Extrema
public import Paper.Pieces

@[expose] public section

/-! Counting a prefix of the newly appended run lengths. Its natural
time is log_φ B, even if B is a very small fraction of the generation. -/
open Real Filter Topology
open scoped goldenRatio
noncomputable section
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
