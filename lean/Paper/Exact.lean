module

public import Paper.Length
public import Paper.Five

@[expose] public section

/-!
# Removing the low rows

An exact expression for the length at all generations from 12 on.
The correction is explicit in the two even-symbol counts. The formula
involves no recurrence on words of increasing length.
-/

namespace RunAppend

def L (n : ℕ) := (W n).length
def debt (n j : ℕ) : ℤ := ((layer n j).length : ℤ) - 2*(tailLength n j : ℤ)

theorem tail_four {n : ℕ} (hn : 12 ≤ n) :
    TL n 4 = 2*(tailLength n 4 : ℤ) + 1 := by
  induction hn with
  | refl => rfl
  | @step n hn ih =>
    change 12 ≤ n at hn
    have hd := height_ge n
    have h := TL_step hn (j:=4) (by decide) (by omega)
    have hx := tail_exact hn (j:=5) (by decide) (by omega)
    have hy := tailLength_step hn (j:=4) (by omega)
    simp only [Nat.reduceAdd] at h hy
    change TL (n+1) 4 = 2*(tailLength (n+1) 4 : ℤ) +1
    omega

private theorem cost_law (s : State) :
    -adj .h4 s.leaf (s.tag 4) + cost (cut3 (s.tag 2)) =
    indicator s 3 4 - indicator s 4 4 + indicator s 4 5 +
    indicator s 3 2 + indicator s 4 2 := by
  cases s with
  | A m s | B m s =>
    match m with
    | 0 | 1 | 2 | 3 | _+4 => rfl
  | C s | D s | E s => rfl

theorem born_hit {n : ℕ} (hn : 12 ≤ n) : (born (band (n+1)) : ℤ) = hit 4 (n+3) := by
  have he : band (n+1) = .C ↔ (W (n+3)).getLast? = some 4 := by
    rw [show n+3=n+1+2 by rfl,band,phase_leaf_C,←phase_later (n:=n+1) (by omega),
      ←last_four (phase_holds (n:=n+1+2) (by omega))]
  simp only [hit,born,he]; split <;> rfl

theorem layer_plain {n j : ℕ} (hn : 12 ≤ n) (hj : j ≤ 2) :
    layer (n+1) j = layer n j ++ layer n (j+1) := by
  match j with
  | 0 => exact W_pos_step (by omega)
  | 1 => exact block_rule n (by omega)
  | 2 => exact r2_step n hn
  | _+3 => omega

theorem debt_step {n j : ℕ} (hn : 12 ≤ n) (hj : j ≤ 2) :
    debt (n+1) j = debt n j + debt n (j+1) + 2*hit 4 (n+3) := by
  have hd := height_ge n
  have h := tailLength_step hn (j:=j) (by omega)
  unfold debt
  rw [layer_plain hn hj,List.length_append,←born_hit hn]
  omega

theorem debt_three {n : ℕ} (hn : 12 ≤ n) :
    debt (n+1) 3 - debt n 3 =
    hit 3 (n+4) - hit 4 (n+4) + hit 4 (n+5) +
    hit 3 (n+2) + hit 4 (n+2) + 2*hit 4 (n+3) + 1 := by
  have hd := height_ge n
  have h := tailLength_step hn (j:=3) (by omega)
  simp only [Nat.reduceAdd] at h
  have hx := tail_four hn
  change ((layer n 4).length : ℤ) + adj .h4 (phase n).leaf ((phase n).tag 4) = _ at hx
  have hs := phase_holds hn
  have hq : (cut3 ((phase n).tag 2)).right ≤ 2 := by cases (phase n).tag 2 <;> decide
  have hj := join_length (layer_ok hn (j:=3) (by omega)) (layer_ok hn (j:=4) (by omega)) hq
  have hj' : layer (n+1) 3 = join (cut3 ((phase n).tag 2)) (layer n 3) (layer n 4) :=
    r3_step hn hs
  rw [←hj'] at hj
  have hh := cost_law (phase n)
  unfold debt
  rw [inc_hit hn hs 3 4, inc_hit hn hs 4 4, inc_hit hn hs 4 5, inc_hit hn hs 3 2,
    inc_hit hn hs 4 2,←born_hit hn]
  omega

def lowL (n : ℕ) : ℤ :=
  debt n 0 - countAt 4 (n+1) - countAt 4 (n-1)
    - 2*countAt 2 (n-2) + countAt 2 (n-1)
    - 4*countAt 2 n + 4*countAt 2 (n+1) - 2*countAt 2 (n+2)

theorem debt_fourth {n : ℕ} (hn : 12 ≤ n) :
    fourth (fun i => debt i 0) n = hit 3 (n+4) + hit 3 (n+2) +
      hit 4 (n+2) + 3*hit 4 (n+4) - 3*hit 4 (n+5) + 2*hit 4 (n+6) + 1 := by
  have a := debt_step hn (j:=0) (by decide)
  have b := debt_step hn (j:=1) (by decide)
  have c := debt_step hn (j:=2) (by decide)
  have d := debt_step (n:=n+1) (by omega) (j:=0) (by decide)
  have e := debt_step (n:=n+1) (by omega) (j:=1) (by decide)
  have f := debt_step (n:=n+1) (by omega) (j:=2) (by decide)
  have g := debt_step (n:=n+2) (by omega) (j:=0) (by decide)
  have h := debt_step (n:=n+2) (by omega) (j:=1) (by decide)
  have i := debt_step (n:=n+3) (by omega) (j:=0) (by decide)
  have j := debt_three hn
  rw [fourth_eval]
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  omega

theorem lowL_fourth {n : ℕ} (hn : 12 ≤ n) : fourth lowL n = 1 := by
  obtain ⟨m, he⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
  rw [Nat.add_comm] at he
  subst n
  have a := debt_fourth hn
  have b := (even_differences (m+3) (by omega)).2
  have c := (even_differences (m+1) (by omega)).2
  have d := (even_differences m (by omega)).1
  have e := (even_differences (m+1) (by omega)).1
  have f := (even_differences (m+2) (by omega)).1
  have g := (even_differences (m+3) (by omega)).1
  have h := (even_differences (m+4) (by omega)).1
  simp only [fourth_eval,lowL,Nat.add_assoc,Nat.reduceAdd] at *
  simp only [show m+6-1=m+5 by omega,show m+6-2=m+4 by omega,
    show m+5-1=m+4 by omega,show m+5-2=m+3 by omega,
    show m+4-1=m+3 by omega,show m+4-2=m+2 by omega,
    show m+3-1=m+2 by omega,show m+3-2=m+1 by omega,
    show m+2-1=m+1 by omega,Nat.add_sub_cancel]
  omega


def polyL (n : ℕ) : ℤ :=
  let b := n-12
  (-100 : ℤ) - 32*(b.choose 1 : ℤ) - 5*(b.choose 2 : ℤ) + 2*(b.choose 3 : ℤ) + b.choose 4

theorem polyL_fourth {n : ℕ} (hn : 12 ≤ n) : fourth polyL n = 1 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hk; subst n
  rw [fourth_eval]
  simp only [polyL,Nat.add_assoc,Nat.reduceAdd]
  rw [show k+16-12=k+4 by omega,show k+15-12=k+3 by omega,show k+14-12=k+2 by omega,
    show k+13-12=k+1 by omega,Nat.add_sub_cancel]
  simp only [Nat.choose_succ_succ,Nat.choose_zero_right,Nat.choose_one_right]
  simp only [Nat.succ_eq_add_one,Nat.reduceAdd]
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem base_lowL : ∀ i : Fin 4, lowL (12+i.val) = polyL (12+i.val) := by
  decide +kernel

def errL (n : ℕ) : ℤ :=
  polyL n + countAt 4 (n+1) + countAt 4 (n-1)
    + 2*countAt 2 (n-2) - countAt 2 (n-1)
    + 4*countAt 2 n - 4*countAt 2 (n+1) + 2*countAt 2 (n+2)

/-- Length of the nth generation, expressed directly through the binomial
and Fibonacci sums with a low-order even-symbol correction. -/
theorem length_exact (n : ℕ) (hn : 12 ≤ n) :
    (L n : ℤ) = 2*(tailLength n 0 : ℤ) + errL n := by
  have h : lowL n = polyL n := by
    refine fourth_unique (a:=12) ?_ (fun i hi => (lowL_fourth hi).trans
      (polyL_fourth hi).symm) n hn
    intro i hi hlt
    have hx := base_lowL ⟨i-12,by omega⟩
    simpa only [Nat.add_sub_of_le hi] using hx
  unfold lowL debt at h
  unfold errL L
  rw [show layer n 0 = W n by rfl] at h
  omega

end RunAppend
