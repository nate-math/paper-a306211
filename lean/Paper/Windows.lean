module

public import Paper.Edits
public import Paper.Balance

@[expose] public section

/-! Event counts in overlapping windows. A right continuation provides
one window per start and makes concatenation exact on suitable blocks. -/
open Finset
noncomputable section
namespace RunAppend

open scoped Classical in
def testWord (A : Set Word) (x : Word) : ℝ := if x ∈ A then 1 else 0

def window (x : Word) (s i : ℕ) := (x.drop i).take s
def startsIn (s : ℕ) (A : Set Word) (x : Word) (j : ℕ) :=
  ∑ i ∈ range j, testWord A (window x s i)
def reads (s : ℕ) (A : Set Word) (x t : Word) := startsIn s A (x++t) x.length
def samples (s : ℕ) (x : Word) := x.length+1-s
def ordinary (s : ℕ) (A : Set Word) (x : Word) := startsIn s A x (samples s x)
def empirical (s : ℕ) (A : Set Word) (x : Word) := ordinary s A x / samples s x

theorem test_mem (A : Set Word) (x : Word) : 0 ≤ testWord A x ∧ testWord A x ≤ 1 := by
  unfold testWord; split <;> simp

theorem test_true (A : Set Word) {x : Word} (h : x ∈ A) : testWord A x = 1 := by
  simp [testWord,h]

theorem test_false (A : Set Word) {x : Word} (h : x ∉ A) : testWord A x = 0 := by
  simp [testWord,h]

theorem sum_test (A : Set Word) (x : ℕ → Word) (j : ℕ) :
    0 ≤ ∑ i ∈ range j, testWord A (x i) ∧ ∑ i ∈ range j, testWord A (x i) ≤ j := by
  refine ⟨sum_nonneg fun i _ => (test_mem _ _).1,?_⟩
  exact (sum_le_sum (s:=range j) (fun i _ => (test_mem A (x i)).2)).trans_eq (by simp)

theorem read_mem (s : ℕ) (A : Set Word) (x t : Word) :
    0 ≤ reads s A x t ∧ reads s A x t ≤ sizeR x :=
  sum_test A (window (x++t) s) _

theorem empirical_mem (s : ℕ) (A : Set Word) (x : Word) :
    0 ≤ empirical s A x ∧ empirical s A x ≤ 1 := by
  have h := sum_test A (window x s) (samples s x)
  by_cases h₀ : samples s x = 0
  · simp [empirical,h₀]
  exact ⟨div_nonneg h.1 (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h₀))).mpr h.2⟩

theorem reads_append (s : ℕ) (A : Set Word) (x y t : Word) :
    reads s A (x++y) t = reads s A x (y++t)+reads s A y t := by
  simp only [reads,startsIn,window,List.length_append,List.append_assoc,sum_range_add,
    List.drop_length_add_append]

theorem reads_long {s : ℕ} (A : Set Word) (x t y : Word) (ht : s ≤ t.length) :
    reads s A x (t++y) = reads s A x t := by
  unfold reads startsIn
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [window,window,←List.append_assoc,
    List.drop_append_of_le_length (by rw [List.length_append]; omega : i ≤ (x++t).length),
    List.take_append_of_le_length (by rw [List.length_drop,List.length_append]; omega)]

theorem reads_exact {s : ℕ} (A : Set Word) (x y t : Word) (ht : s ≤ t.length)
    (hy : y = [] ∨ t <+: y) :
    reads s A (x++y) t = reads s A x t+reads s A y t := by
  rw [reads_append]
  rcases hy with rfl|⟨z,rfl⟩
  · simp
  rw [List.append_assoc,reads_long A x _ _ ht]

theorem reads_bounds {s : ℕ} (hs : 0 < s) (A : Set Word) (x t : Word) :
    ordinary s A x ≤ reads s A x t ∧ reads s A x t ≤ ordinary s A x + s := by
  let j := samples s x
  let d := x.length-j
  have hh : j+d=x.length := by unfold d j samples; omega
  have hd : (d:ℝ) ≤ s := by exact_mod_cast (by unfold d j samples; omega : d ≤ s)
  have he : startsIn s A (x++t) j = ordinary s A x := by
    unfold startsIn ordinary
    refine sum_congr rfl fun i hi => ?_
    have hi : i < x.length+1-s := mem_range.mp hi
    rw [window,window,List.drop_append_of_le_length (by omega : i ≤ x.length),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  rw [reads,←hh,startsIn,sum_range_add,←startsIn,he]
  have h := sum_test A (fun i => window (x++t) s (j+i)) d
  exact ⟨le_add_of_nonneg_right h.1,add_le_add_right (h.2.trans hd) _⟩

theorem reads_almost {s : ℕ} (hs : 0 < s) (A : Set Word) (x y t : Word) :
    |reads s A (x++y) t - reads s A x t - reads s A y t| ≤ s := by
  rw [reads_append,abs_le]
  constructor <;> linarith [reads_bounds hs A x (y++t),reads_bounds hs A x t]

structure Costed {α : Type} (f : List α → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  linear : ∀ x, |f x| ≤ C * x.length
  almost : ∀ x y, |f (x++y)-f x-f y| ≤ C

variable {α : Type} {f : List α → ℝ} {C : ℝ}

theorem Costed.triple (h : Costed f C) (x y z : List α) :
    |f (x++(y++z))-f x-f y-f z| ≤ 2*C := by
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (h.almost x (y++z)),abs_le.mp (h.almost y z)]

theorem Costed.edits (h : Costed f C) {d : ℕ} {x y : List α} (he : Edits d x y) :
    |f x-f y| ≤ 5*C*d := by
  have hc := h.nonneg
  induction he with
  | same => simp
  | replace x a b y =>
    by_cases hh : a.length+b.length = 0
    · obtain ⟨rfl,rfl⟩ : a = [] ∧ b = [] := by simpa using hh
      simp
    have hl : (1:ℝ) ≤ (a.length:ℝ)+b.length := by exact_mod_cast (by omega : 1 ≤ a.length+b.length)
    rw [abs_le,Nat.cast_add]
    constructor <;> linarith [abs_le.mp (h.triple x a y),abs_le.mp (h.triple x b y),
      abs_le.mp (h.linear a),abs_le.mp (h.linear b),mul_le_mul_of_nonneg_left hl hc]
  | thenDo _ _ ih ih' =>
    rw [Nat.cast_add,mul_add]
    exact (abs_sub_le _ _ _).trans (add_le_add ih ih')
  | slack _ he ih =>
    exact ih.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) (by positivity))

theorem Costed.join (h : Costed f C) {x y z : List α} {d : ℕ} (he : Edits d x (y++z)) :
    |f x| ≤ |f y| + |f z| + (1+5*(d:ℝ))*C := by
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (h.edits he),abs_le.mp (h.almost y z),
    le_abs_self (f y),le_abs_self (f z),neg_le_abs (f y),neg_le_abs (f z)]

end RunAppend
