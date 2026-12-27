module

public import Paper.CriticalSize

@[expose] public section

/-! Monotonicity for ordinary windows, including both ends of the
word. Every nonempty set of avoiding starts loses at least one start
at the next length, unless the new count is already zero. -/
open Real Filter Topology
open scoped goldenRatio
noncomputable section
namespace RunAppend
open Finset

open scoped Classical in
def clearStarts (s : ℕ) (x : Word) :=
  (range (samples s x)).filter (fun i => window x s i ∈ avoid)

theorem clearStarts_count (s : ℕ) (x : Word) :
    ordinary s avoid x = ((clearStarts s x).card:ℝ) := by
  classical
  rw [ordinary,startsIn,clearStarts]
  simp only [testWord,sum_boole]

theorem clearStarts_step (s : ℕ) (x : Word) (i : ℕ) (hi : i ∈ clearStarts (s+1) x) :
    i ∈ clearStarts s x ∧ i+1 ∈ clearStarts s x := by
  simp only [clearStarts,mem_filter,mem_range,samples] at hi ⊢
  have hl : (window x (s+1) i).take s = window x s i := by
    rw [window,window,List.take_take,min_eq_left (by omega)]
  have hr : (window x (s+1) i).drop 1 = window x s (i+1) := by
    rw [window,window,List.drop_take,List.drop_drop,Nat.add_sub_cancel]
  refine ⟨⟨by omega,?_⟩,⟨by omega,?_⟩⟩
  · rw [←hl]
    exact fun he => hi.2 (List.mem_of_mem_take he)
  · rw [←hr]
    exact fun he => hi.2 (List.mem_of_mem_drop he)

theorem clearStarts_loss (s : ℕ) (x : Word) (h : (clearStarts (s+1) x).Nonempty) :
    ordinary (s+1) avoid x + 1 ≤ ordinary s avoid x := by
  have hl : clearStarts (s+1) x ⊆ clearStarts s x :=
    fun i hi => (clearStarts_step _ _ _ hi).1
  have hh : clearStarts (s+1) x ⊂ clearStarts s x := by
    let b := clearStarts (s+1) x
    refine (ssubset_iff_of_subset hl).mpr
      ⟨b.max' h+1,(clearStarts_step _ _ _ (max'_mem b h)).2,?_⟩
    intro hi
    have he : b.max' h + 1 ≤ b.max' h := le_max' b _ hi
    omega
  rw [clearStarts_count,clearStarts_count]
  exact_mod_cast (Nat.succ_le_of_lt (card_lt_card hh))

theorem avoid_antitone (x : Word) : Antitone (fun s => empirical s avoid x) := by
  classical
  apply antitone_nat_of_succ_le
  intro s
  by_cases h : (clearStarts (s+1) x).Nonempty
  · have hp : 0 < samples (s+1) x := by
      obtain ⟨i,hi⟩ := h
      exact (Nat.zero_le i).trans_lt (mem_range.mp (mem_filter.mp hi).1)
    have he : (samples s x:ℝ) = (samples (s+1) x:ℝ)+1 := by
      exact_mod_cast (by unfold samples at *; omega : samples s x = samples (s+1) x+1)
    rw [empirical,empirical,he,div_le_div_iff₀ (by positivity) (by positivity)]
    have hm : ordinary (s+1) avoid x ≤ (samples (s+1) x:ℝ) :=
      (sum_test _ (window x (s+1)) _).2
    linarith [mul_le_mul_of_nonneg_right (clearStarts_loss s x h)
      (Nat.cast_nonneg (α:=ℝ) (samples (s+1) x))]
  · rw [empirical,clearStarts_count,not_nonempty_iff_eq_empty.mp h,card_empty,
      Nat.cast_zero,zero_div]
    exact (empirical_mem _ _ _).1

theorem seeFive_mono (N : ℕ) : Monotone (seeFive N) :=
  fun _ _ h => sub_le_sub_left (avoid_antitone _ h) 1

theorem window_larger {N s : ℕ} (hs : 0 < s) {u : ℝ} (h : u ≤ logWidth N s)
    (ht : 0 < timeN N) : criticalSize u N ≤ s := by
  apply Nat.floor_le_of_le
  rw [←time_power hs]
  exact rpow_le_rpow_of_exponent_le one_lt_goldenRatio.le ((le_div_iff₀ (sqrt_pos.mpr ht)).mp h)

end RunAppend
