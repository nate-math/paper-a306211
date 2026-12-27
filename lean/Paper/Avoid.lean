module

public import Paper.Far
public import Paper.Variation

@[expose] public section

/-! The event of avoiding every five has model probability one.
Its starts are controlled by their midpoint positions in the word. -/
open Finset
noncomputable section
namespace RunAppend

def avoid : Set Word := {x | 5 ∉ x}
def seeFive (N s : ℕ) := 1-empirical s avoid (initial N)

theorem five_absent (s : ℕ) : fibLaw s avoid = 1 := by
  have he (h : ℕ) : padded s avoid (Gword h) = sizeR (Gword h) := by
    have hh : 5 ∉ Gword h++guardWord s := by
      simp only [List.mem_append,not_or]
      constructor
      · intro ht; have := fibBlock_odd h true 5 ht; omega
      · intro ht; have := fibBlock_odd (baseIndex s) true 5 ht; omega
    have hg (i : ℕ) : testWord avoid (window (Gword h++guardWord s) s i) = 1 :=
      test_true _ fun h' => hh (List.mem_of_mem_drop (List.mem_of_mem_take h'))
    simp [padded,reads,startsIn,hg,sizeR]
  have hw := he (baseIndex s)
  change padded s avoid (guardWord s) = _ at hw
  rw [fibLaw,he,hw]
  exact div_self (mixLength_pos _).ne'

theorem seeFive_le (N s : ℕ) : 0 ≤ seeFive N s ∧ seeFive N s ≤ TV N s := by
  have he := TV_event N s avoid
  have hh := (empirical_mem s avoid (initial N)).2
  rw [five_absent,abs_of_nonpos (sub_nonpos.mpr hh)] at he
  unfold seeFive; constructor <;> linarith

theorem clear_of_window {s d : ℕ} (hd : 2*d < s) (x : Word) (i : ℕ)
    (hi : window x s i ∈ avoid) : clearAt d x (d+i) := by
  intro j _ hl hu he
  apply hi
  apply List.mem_iff_getElem?.mpr
  refine ⟨j-i,?_⟩
  rw [window,List.getElem?_take,ite_eq_left (by omega),List.getElem?_drop,
    Nat.add_sub_of_le (by omega),he]

theorem ordinary_avoid {s d : ℕ} (hd : 2*d < s) (x : Word) :
    ordinary s avoid x ≤ far d x := by
  by_cases h : s ≤ x.length
  · have he : d+samples s x ≤ x.length := by unfold samples; omega
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=scoreAt d x)
      (range_mono he) (fun i _ _ => (scoreAt_range d x i).1))
    rw [ordinary,startsIn,sum_range_add]
    refine le_add_of_nonneg_of_le (sum_nonneg (fun i _ => (scoreAt_range d x i).1))
      (sum_le_sum ?_)
    intro i _
    by_cases hi : window x s i ∈ avoid
    · rw [test_true _ hi,scoreAt,ite_eq_left (clear_of_window hd _ _ hi)]
    · rw [test_false _ hi]; exact (scoreAt_range d x _).1
  · have he : samples s x = 0 := by unfold samples; omega
    simpa only [ordinary,startsIn,he,range_zero,sum_empty] using (far_range d x).1

theorem padded_avoid {s d : ℕ} (hd : 2*d < s) (x : Word) :
    padded s avoid x ≤ far d x + s := by
  exact (reads_bounds (by omega : 0 < s) avoid x (guardWord s)).2.trans
    (add_le_add_left (ordinary_avoid hd x) _)

end RunAppend
