module

public import Paper.Marks
public import Paper.Gold

@[expose] public section

/-! A statistic stable under joins that preserve every five. It counts
positions whose whole neighborhood of a prescribed radius misses 5. -/
open Finset
noncomputable section
namespace RunAppend

def clearAt (s : ℕ) (x : Word) (i : ℕ) : Prop :=
  ∀ j, j < x.length → i ≤ j+s → j ≤ i+s → x[j]? ≠ some 5

open scoped Classical in
def scoreAt (s : ℕ) (x : Word) (i : ℕ) : ℝ := if clearAt s x i then 1 else 0

def far (s : ℕ) (x : Word) := ∑ i ∈ range x.length, scoreAt s x i

theorem scoreAt_range (s : ℕ) (x : Word) (i : ℕ) :
    0 ≤ scoreAt s x i ∧ scoreAt s x i ≤ 1 := by unfold scoreAt; split <;> simp

theorem scoreAt_mono {s : ℕ} {x y : Word} {i j : ℕ}
    (h : clearAt s x i → clearAt s y j) : scoreAt s x i ≤ scoreAt s y j := by
  unfold scoreAt
  split_ifs <;> norm_num
  tauto

theorem far_range (s : ℕ) (x : Word) :
    0 ≤ far s x ∧ far s x ≤ (x.length:ℝ) :=
  ⟨sum_nonneg fun _ _ => (scoreAt_range _ _ _).1,
    (sum_le_sum (s:=range x.length) fun i _ => (scoreAt_range s x i).2).trans_eq (by simp)⟩

theorem far_zero {x : Word} {s : ℕ} (hs : x.length ≤ s) (hx : 5 ∈ x) :
    far s x = 0 := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hx
  have hl : j < x.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hj
    contradiction
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  rw [scoreAt,ite_eq_right]
  intro hh
  exact hh j hl (by omega) (by omega) hj

theorem far_join (s : ℕ) (x y : Word) : far s (x++y) ≤ far s x + far s y := by
  rw [far,List.length_append,sum_range_add]
  apply add_le_add
  · apply sum_le_sum
    intro i _
    apply scoreAt_mono
    intro h j hj hl hu
    have he := h j (by rw [List.length_append]; omega) hl hu
    rwa [List.getElem?_append_left hj] at he
  · apply sum_le_sum
    intro i _
    apply scoreAt_mono
    intro h j hj hl hu
    have he := h (x.length+j) (by simpa using hj) (by omega) (by omega)
    rwa [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at he

theorem far_left (s : ℕ) (x : Word) {y : Word} (hy : 5 ∉ y) : far s x ≤ far s (x++y) := by
  rw [far,far,List.length_append,sum_range_add]
  refine le_add_of_le_of_nonneg (sum_le_sum ?_) (sum_nonneg fun _ _ => (scoreAt_range _ _ _).1)
  intro i _
  apply scoreAt_mono
  intro h j _ hl hu
  by_cases hj : j < x.length
  · rw [List.getElem?_append_left hj]
    exact h j hj hl hu
  rw [List.getElem?_append_right (by omega)]
  exact fun hh => hy (List.mem_iff_getElem?.mpr ⟨_,hh⟩)

theorem far_right (s : ℕ) {x : Word} (hx : 5 ∉ x) (y : Word) : far s y ≤ far s (x++y) := by
  rw [far,far,List.length_append,sum_range_add]
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => (scoreAt_range _ _ _).1) (sum_le_sum ?_)
  intro i _
  apply scoreAt_mono
  intro h j hj hl hu
  rw [List.length_append] at hj
  by_cases he : j < x.length
  · rw [List.getElem?_append_left he]
    exact fun hh => hx (List.mem_iff_getElem?.mpr ⟨_,hh⟩)
  rw [List.getElem?_append_right (by omega)]
  exact h _ (by omega) (by omega) (by omega)

theorem far_fuses {x y v : Word} (h : Fuses x y v) (s : ℕ) :
    far s v ≤ far s x + far s y + 3 := by
  obtain ⟨c,rfl,_,hl,hc⟩ := h.cut
  obtain ⟨t,ht⟩ : keep c x <+: x := by
    unfold keep
    split
    · exact List.dropLast_prefix _
    · exact List.prefix_refl _
  have he : (y.take c.right).count 5+(y.drop c.right).count 5=y.count 5 := by
    rw [←List.count_append,List.take_append_drop]
  have he' := congrArg (List.count 5) ht
  rw [List.count_append] at he'
  simp only [join,List.count_append] at hc
  have ht' : 5 ∉ t := List.count_eq_zero.mp (by omega)
  have hy : 5 ∉ y.take c.right := List.count_eq_zero.mp (by omega)
  have ha := far_left s (keep c x) ht'
  rw [ht] at ha
  have hb := far_right s hy (y.drop c.right)
  rw [List.take_append_drop] at hb
  have hd : far s c.insert ≤ 3 := (far_range s _).2.trans (by exact_mod_cast hl)
  exact (far_join _ _ _).trans (by linarith [far_join s c.insert (y.drop c.right)])

end RunAppend
