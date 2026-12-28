module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Growth and frequencies of the five symbols in OEIS A306211

These are the statements selected from Hexagon 2612.10019v1. Read this file
independently of the proofs. Positions start at one. Generation one is [1].
In each subsequent generation we keep the whole word and append the lengths
of its maximal constant runs in their original order.
-/

@[expose] public section

namespace RunAppend

abbrev Word := List Nat

/-- The run currently being scanned contains k copies of a. -/
def scan (a k : Nat) : Word → Word
  | [] => [k]
  | b :: bs =>
    if b = a then scan a (k+1) bs else k :: scan b 1 bs

def R : Word → Word
  | [] => []
  | a :: as => scan a 1 as

def W : Nat → Word
  | 0 => []
  | 1 => [1]
  | n+2 => let x := W (n+1); x ++ R x

def term (i : Nat) : Nat := ((W i)[i-1]?).getD 0

/-- Every generation long enough to reach the position gives the same letter. -/
theorem limit_value (i n : Nat) (hi : 0 < i) (hn : i ≤ (W n).length) :
    (W n)[i-1]? = some (term i) := by sorry

/-- Theorem 1.1. Kagey's conjecture and the infinite recurrence of each letter. -/
theorem term_bound (i : Nat) (hi : 0 < i) : 1 ≤ term i ∧ term i ≤ 5 := by sorry

theorem infinitely_often_iff (z : Nat) :
    (∀ N : Nat, ∃ i : Nat, N < i ∧ term i = z) ↔ 1 ≤ z ∧ z ≤ 5 := by sorry

def firstAt (z p : Nat) : Prop :=
  0 < p ∧ term p = z ∧ ∀ i, 0 < i → i < p → term i ≠ z

theorem first_occurrences :
    firstAt 1 1 ∧ firstAt 2 3 ∧ firstAt 3 37 ∧ firstAt 4 60 ∧ firstAt 5 255 := by sorry

/-- From generation four onward no run crosses the join with the appended word. -/
theorem no_merge (n : Nat) (hn : 4 ≤ n) :
    (W n).getLast? ≠ (R (W n)).head? := by sorry

/-- Theorem 1.2. The final letters of the generations form OEIS A306333. -/
theorem early_endings :
    (List.range 10).map (fun n => ((W (n+1)).getLast?).getD 0) =
      [1,1,2,1,1,1,1,3,1,1] := by sorry

section
-- Stack.lean uses the standard library instance for natural powers.
attribute [local instance 2000] instPowNat

theorem four_iff (n : Nat) :
    (W n).getLast? = some 4 ↔ ∃ k : Nat, 2 ≤ k ∧ n = 2^k + k + 5 := by sorry

theorem ending_block (k r : Nat) (hk : 2 ≤ k) (hr : r ≤ 2^k) :
    (W (2^k + k + 5 + r)).getLast? =
      some (if r = 0 then 4 else if r % 2 = 0 ∧ r < 2^k then 3 else 1) := by sorry

end

noncomputable section
open Real Filter Topology Set Finset
open scoped goldenRatio

def L (n : ℕ) := (W n).length
def lengthR (n : ℕ) : ℝ := L n
def ρ : ℝ := φ⁻¹
def τ : ℝ := φ^2
def c : ℝ := 1 + τ
def α := logb 2 φ
def normL (n : ℕ) := (n:ℝ)^α * (ρ^n * lengthR n)
def endpoint := 2 * φ * c^α / √5

/-- Theorem 5.1. Generation lengths have order φ^n / n^α. -/
theorem growth_bounds :
    ∀ᶠ n in atTop, normL n ∈ Icc (1/2:ℝ) (6^α*4) := by sorry

/-- The normalized lengths have exactly this closed interval of cluster points. -/
theorem length_spectrum (v : ℝ) :
    MapClusterPt v atTop normL ↔ v ∈ Icc endpoint (φ*endpoint) := by sorry

theorem length_ratio : Tendsto (fun n => lengthR (n+1)/lengthR n) atTop (𝓝 φ) := by sorry

/-- The first N letters, including prefixes that stop inside a generation. -/
def initial (N : ℕ) := (W N).take N
def hist (i N : ℕ) := (initial N).count i
def counts (i N : ℕ) : ℝ := hist i N

/-- The ordinary limiting frequencies in Theorem 6.3. -/
theorem densities :
    Tendsto (fun N => counts 1 N/(N:ℝ)) atTop (𝓝 (1-ρ/2)) ∧
    Tendsto (fun N => counts 2 N/(N:ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun N => counts 3 N/(N:ℝ)) atTop (𝓝 (ρ/2)) ∧
    Tendsto (fun N => counts 4 N/(N:ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun N => counts 5 N/(N:ℝ)) atTop (𝓝 0) := by sorry

/-! The two symbols true and false encode the paper's 0 and 1. Substitution
sends 0 to 01 and 1 to 0. Read the tiles 13 and 11 after iterating. -/

def tile (e m : Bool) : Word :=
  if m then (if e then [3,1] else [1,3]) else [1,1]

def fibBlock : ℕ → Bool → Word
  | 0, m => tile false m
  | h+1, false => fibBlock h true
  | h+1, true => fibBlock h true ++ fibBlock h false

def Gword (h : ℕ) := fibBlock h true
def fibInitial (N : ℕ) := (Gword N).take N

/-- A finite Fibonacci block of sufficient length exists for every width. -/
theorem base_exists (s : ℕ) : ∃ j, s ≤ (Gword j).length := by sorry

def baseIndex (s : ℕ) := Nat.find (base_exists s)
def guardWord (s : ℕ) := Gword (baseIndex s)

open scoped Classical in
def testWord (A : Set Word) (x : Word) : ℝ := if x ∈ A then 1 else 0

def window (x : Word) (s i : ℕ) := (x.drop i).take s
def startsIn (s : ℕ) (A : Set Word) (x : Word) (j : ℕ) :=
  ∑ i ∈ range j, testWord A (window x s i)
def reads (s : ℕ) (A : Set Word) (x t : Word) := startsIn s A (x++t) x.length
def samples (s : ℕ) (x : Word) := x.length+1-s
def ordinary (s : ℕ) (A : Set Word) (x : Word) := startsIn s A x (samples s x)
/-- Uniform choice among all overlapping starts where a full window fits. -/
def empirical (s : ℕ) (A : Set Word) (x : Word) := ordinary s A x / samples s x

def sizeR (x : Word) : ℝ := x.length
def padded (s : ℕ) (A : Set Word) (x : Word) := reads s A x (guardWord s)
def mixLength (s : ℕ) := sizeR (Gword (baseIndex s+1)) + ρ*sizeR (guardWord s)
def fibLaw (s : ℕ) (A : Set Word) :=
  (padded s A (Gword (baseIndex s+1)) + ρ*padded s A (guardWord s)) / mixLength s

/-- Section 7. The finite formula gives the limiting coded Fibonacci law. -/
theorem fibInitial_limit {s : ℕ} (hs : 0 < s) (A : Set Word) :
    Tendsto (fun N => empirical s A (fibInitial N)) atTop (𝓝 (fibLaw s A)) := by sorry

def TV (N s : ℕ) :=
  ⨆ A : Set Word, |empirical s A (initial N) - fibLaw s A|

def timeN (N : ℕ) := logb φ N
def logWidth (N s : ℕ) := timeN s/√(timeN N)

variable {s : ℕ → ℕ}

/-- Corollary 8.2. Subcritical widths suffice even for nonmonotone schedules. -/
theorem growing_windows_sharp (hs : ∀ᶠ N in atTop, 0 < s N ∧ s N ≤ N)
    (hw : Tendsto (fun N => logWidth N (s N)) atTop (𝓝 0)) :
    Tendsto (fun N => TV N (s N)) atTop (𝓝 0) := by sorry

/-- For nondecreasing widths this condition is also necessary. -/
theorem window_threshold (hs : ∀ᶠ N in atTop, 0 < s N ∧ s N ≤ N)
    (hm : Monotone s) :
    Tendsto (fun N => TV N (s N)) atTop (𝓝 0) ↔
      Tendsto (fun N => logWidth N (s N)) atTop (𝓝 0) := by sorry

end
end RunAppend
