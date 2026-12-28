module

public import Paper.Stack

@[expose] public section

/-! The examples in the introduction, and the first occurrence
statements directly in terms of the infinite sequence. -/
namespace RunAppend

def firstAt (z p : Nat) : Prop :=
  0 < p ∧ term p = z ∧ ∀ i, 0 < i → i < p → term i ≠ z

theorem firstAt_of_prefix {z p n : Nat} (hp : 0 < p) (hn : p ≤ (W n).length)
    (hv : (W n)[p-1]? = some z) (he : z ∉ (W n).take (p-1)) : firstAt z p := by
  refine ⟨hp,Option.some.inj ((limit_value p n hp hn).symm.trans hv),?_⟩
  intro i hi hl h
  apply he
  refine List.mem_iff_getElem?.mpr ⟨i-1,?_⟩
  rw [List.getElem?_take,ite_eq_left (by omega),limit_value i n hi (by omega),h]

set_option maxRecDepth 10000 in
theorem first_occurrences :
    firstAt 1 1 ∧ firstAt 2 3 ∧ firstAt 3 37 ∧ firstAt 4 60 ∧ firstAt 5 255 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply firstAt_of_prefix (n:=12) <;> decide +kernel

set_option maxRecDepth 10000 in
theorem early_endings :
    (List.range 10).map (fun n => ((W (n+1)).getLast?).getD 0) =
      [1,1,2,1,1,1,1,3,1,1] := by decide +kernel

set_option maxRecDepth 10000 in
theorem run_93 :
    (W 11).length = 162 ∧ ((R (W 11)).take 92).sum = 150 ∧
    (R (W 11))[92]? = some 5 ∧ ((W 11).drop 150).take 5 = [1,1,1,1,1] := by
  decide +kernel

end RunAppend
