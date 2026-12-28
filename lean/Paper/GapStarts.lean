module

public import Paper.GapStack

@[expose] public section

/-! The relationship between gap summaries and overlapping starts. -/
namespace RunAppend.Gaps

theorem lead_ok (s d : Nat) (x : Word) :
    d ≤ (ofWord s x).lead ↔ d ≤ x.length ∧ 5 ∉ x.take d := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    cases x with
    | nil => simp [ofWord,Block.lead]
    | cons a x =>
      by_cases ha : a = 5
      · subst a
        simp only [ofWord]; cases ofWord s x <;> simp [atom,cat,Block.lead]
      have he : (ofWord s (a::x)).lead = (ofWord s x).lead + 1 := by
        simp only [ofWord]; cases ofWord s x <;> simp [atom,ha,cat,Block.lead,Nat.add_comm]
      simp [he,ih,Ne.symm ha]

theorem total_cons {s : Nat} (hs : 0 < s) (a : Nat) (x : Word) :
    (ofWord s (a::x)).total s =
      (if s ≤ (a::x).length ∧ 5 ∉ (a::x).take s then 1 else 0) + (ofWord s x).total s := by
  simp only [← lead_ok s,ofWord]
  cases ofWord s x <;> by_cases ha : a = 5 <;>
    simp only [atom,ha,↓reduceIte,cat,Block.total,Block.lead,span] <;>
    split <;> omega

/-- Count valid five-free windows by testing each starting position. -/
def direct (s : Nat) : Word → Nat
  | [] => 0
  | a::x => (if s ≤ (a::x).length ∧ 5 ∉ (a::x).take s then 1 else 0) + direct s x

theorem total_correct {s : Nat} (hs : 0 < s) (x : Word) :
    (ofWord s x).total s = direct s x := by
  induction x with
  | nil => simp [ofWord,Block.total,span,direct]; omega
  | cons a x ih => rw [total_cons hs,ih,direct]

theorem count_correct {s : Nat} (hs : 0 < s) (n : Nat) :
    count s n = direct s (W n) := by rw [count_spec,total_correct hs]

/-- With width zero, the same fold gives the length plus one. -/
theorem total_zero (x : Word) : (ofWord 0 x).total 0 = x.length + 1 := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [ofWord,List.length_cons,← ih]
    cases ofWord 0 x <;> by_cases ha : a = 5 <;>
      simp only [atom,ha,↓reduceIte,cat,Block.total,span] <;> omega

theorem count_zero (n : Nat) : count 0 n = (W n).length + 1 := by
  rw [count_spec,total_zero]

def hits (s n : Nat) := count 0 n - s - count s n

/-- Lengths of five-free gaps, including both ends and all zero gaps.
The starting gap already has length b immediately before x. -/
def gaps : Nat → Word → List Nat
  | b, [] => [b]
  | b, a :: x => if a = 5 then b :: gaps 0 x else gaps (b+1) x

private theorem sum_from (s : Nat) (x : Word) (b : Nat) :
    (cat s (.blank b) (ofWord s x)).total s = ((gaps b x).map (span s)).sum := by
  induction x generalizing b with
  | nil => simp [gaps,ofWord,cat,Block.total]
  | cons a x ih =>
    rw [gaps,ofWord,←cat_assoc]
    by_cases ha : a = 5
    · subst a
      simp only [↓reduceIte,List.map_cons,List.sum_cons,← ih]
      cases ofWord s x <;> simp [atom,cat,Block.total,Nat.add_assoc]
    · simp only [ha,↓reduceIte,atom,cat]
      exact ih (b+1)

theorem gap_sum (s n : Nat) :
    count s n = ((gaps 0 (W n)).map (span s)).sum := by
  rw [count_spec,← sum_from]
  cases ofWord s (W n) <;> simp [cat]

theorem stack_size (s i : Nat) : (run s i).data.length = height (12+i)+1 ∧
    (run s i).data.length + 3 ≤ 12+i := by
  have he (x : Word) (ts : List Tag) : (describe s x ts).length = ts.length+1 := by
    induction ts generalizing x with
    | nil => rfl
    | cons t ts ih => simp only [describe,List.length_cons,ih]
  rw [run_spec]
  simp only [he, height, true_and]
  have hu := Nat.le_trans (spine_ge (12+i)) (spine_le (by omega))
  unfold height at hu
  omega

/-- Number of applications of glue through generation 12+i. -/
def updates (s : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => updates s i + ((run s i).data.length - 1)

theorem updates_le (s i : Nat) : updates s i ≤ i * (12+i) := by
  induction i with
  | zero => simp [updates]
  | succ i ih =>
    rw [updates,Nat.add_succ 12 i,Nat.succ_mul,Nat.mul_succ]
    have := (stack_size s i).2
    omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem example_65 : count 47 65 = 1890172400402 := by decide +kernel

end RunAppend.Gaps
