module

public import Paper.GapStarts
public import Paper.Avoid

@[expose] public section

/-! Relate the integer output to the probability used in Section 8. -/

open Finset
namespace RunAppend.Gaps

theorem direct_eq {s : ℕ} (hs : 0 < s) (x : Word) :
    ordinary s avoid x = (direct s x : ℝ) := by
  induction x with
  | nil => simp [ordinary,startsIn,samples,direct,Nat.sub_eq_zero_of_le hs]
  | cons a x ih =>
    rw [direct,Nat.cast_add]
    by_cases h : s ≤ (a::x).length
    · have he : samples s (a::x) = samples s x + 1 := by
        simp only [samples,List.length_cons] at *
        omega
      rw [ordinary,he,startsIn,sum_range_succ']
      unfold ordinary startsIn window at ih
      simp only [window,List.drop_succ_cons,List.drop_zero,ih]
      by_cases ha : 5 ∈ (a::x).take s
      · rw [test_false _ (by simpa [avoid] using ha)]
        simp [ha]
      · rw [test_true _ (by simpa [avoid] using ha)]
        simp only [List.length_cons] at h
        simp [ha,h,add_comm]
    · have he : samples s (a::x) = 0 ∧ samples s x = 0 := by
        simp only [samples,List.length_cons] at *
        omega
      simp [ordinary,startsIn,he.2] at ih
      simp only [List.length_cons] at h
      simp [ordinary,startsIn,he.1,h,← ih]

theorem count_ordinary {s : ℕ} (hs : 0 < s) (n : ℕ) :
    ordinary s avoid (W n) = (count s n : ℝ) := by rw [direct_eq hs,count_correct hs]

theorem hits_probability {n s : ℕ} (hs : 0 < s) (hn : s ≤ L n) :
    seeFive (L n) s = (hits s n : ℝ) / (↑(count 0 n - s) : ℝ) := by
  have he : count 0 n - s = samples s (W n) := by rw [count_zero]; rfl
  have hp : 0 < samples s (W n) := by unfold samples; unfold L at hn; omega
  have hu : count s n ≤ samples s (W n) := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [← count_ordinary hs]
    exact (sum_test avoid (window (W n) s) _).2
  rw [seeFive,initial_full,empirical,count_ordinary hs,hits,he,
    Nat.cast_sub hu,sub_div,div_self (by positivity)]

end RunAppend.Gaps
