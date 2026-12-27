module

public import Paper.Corr

@[expose] public section

/-! Local conservation, including the six possibilities at the end of a stack. -/

namespace RunAppend

def row (x : Word) : Nat → Word
  | 0 => x
  | j+1 => row (R x) j

def level (h : Head) : Nat → Head
  | 0 => h
  | j+1 => level h.next j

theorem level_step (h : Head) (j : Nat) : level h (j+1) = (level h j).next := by
  induction j generalizing h with
  | zero => rfl
  | succ j ih => exact ih h.next

theorem row_step (x : Word) (j : Nat) : row x (j+1) = R (row x j) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact ih (R x)

theorem fits_at {h : Head} {x : Word} {ts : List Tag} {z : Leaf}
    (hx : fits h x ts z = true) {j : Nat} (hj : j ≤ ts.length) :
    fits (level h j) (row x j) (ts.drop j) z = true := by
  induction j generalizing h x ts with
  | zero => exact hx
  | succ j ih =>
    cases ts with
    | nil => simp at hj
    | cons t ts =>
      exact ih ((Bool.and_eq_true _ _).mp hx).2 (Nat.le_of_succ_le_succ hj)

def isolated (h : Head) (x : Word) (ts : List Tag) : Prop :=
  ∀ j ≤ ts.length, deep (level h j) = true → bonds (row x j) = 0

theorem Trace.isolates {h q ts z extra z'}
    (tr : Trace h q ts z extra z') {x : Word} (hx : fits h x ts z = true)
    (iso : isolated h x ts) :
    isolated h (join q x (R x)) (shift ts z extra) := by
  induction tr generalizing x with
  | @step h q q' t ts z extra z' law hi bal tail ih =>
    have hl := (Bool.and_eq_true _ _).mp law
    have hat := (Bool.and_eq_true _ _).mp hx
    have ho := ((Bool.and_eq_true _ _).mp hat.1).1
    have hy := fits_ok hat.2
    have he := (ok_join ho hy hl.1).2
    have hh : shift (t::ts) z extra = top ts z :: shift ts z extra := by
      cases ts <;> rfl
    rw [hh]
    intro j hj hd
    cases j with
    | zero =>
      have ht := (intact_join ho hy hi).2 hd
      have hd' : deep h.next = true := by cases h <;> first | rfl | contradiction
      have h₀ : bonds x = 0 := iso 0 (Nat.zero_le _) hd
      have h₁ : bonds (R x) = 0 := iso 1 (Nat.succ_le_succ (Nat.zero_le _)) hd'
      exact Nat.eq_zero_of_le_zero (by rw [h₀,h₁] at ht; exact ht)
    | succ j =>
      rw [row,he]
      apply ih hat.2 _ j (Nat.le_of_succ_le_succ hj) hd
      exact fun i hi hdi => iso (i+1) (Nat.succ_le_succ hi) hdi
  | @stop q z extra z' ok cases =>
    have he : x = z.word := eq_of_beq ((Bool.and_eq_true _ _).mp hx).2
    subst x
    rcases cases with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
      intro j hj _ <;> simp only [shift, List.length_nil, List.length_cons] at hj <;>
      match j with
      | 0 | 1 | 2 => rfl
      | _+3 => omega

/-- An ordinary join in the retained part, before the final row. -/
structure Fuses (x y v : Word) : Prop where
  cut : ∃ q : Cut, v = join q x y ∧ q.right ≤ 2 ∧ q.insert.length ≤ 3 ∧
    v.count 5 = x.count 5 + y.count 5 + q.insert.count 5
  lower : x.count 5 + y.count 5 ≤ v.count 5
  upper : v.count 5 ≤ x.count 5 + y.count 5 + 1

theorem Trace.joins {h q ts z extra z'} (tr : Trace h q ts z extra z')
    {x : Word} (hx : fits h x ts z = true) {j : Nat} (hj : j < ts.length) :
    Fuses (row x j) (row x (j+1)) (row (join q x (R x)) j) := by
  induction tr generalizing x j with
  | @step h q q' t ts z extra z' law hi bal tail ih =>
    have hl := ((Bool.and_eq_true _ _).mp law).1
    have hat := (Bool.and_eq_true _ _).mp hx
    have ho := ((Bool.and_eq_true _ _).mp hat.1).1
    have hy := fits_ok hat.2
    cases j with
    | zero =>
      have hw := (intact_join ho hy hi).1
      have hm := of_decide_eq_true ((Bool.and_eq_true _ _).mp hi).1
      have hq := of_decide_eq_true ((Bool.and_eq_true _ _).mp
        ((Bool.and_eq_true _ _).mp hl).1).1
      refine ⟨⟨q,rfl,hq,hm.1,hw⟩,?_,?_⟩ <;> simp only [row,hw] <;> have := hm.2.1 <;> omega
    | succ j =>
      simp only [row, (ok_join ho hy hl).2]
      exact ih hat.2 (Nat.lt_of_succ_lt_succ hj)
  | stop => simp at hj

/-- Number of 5s on a row, plus a tag bit, with boundary values above the leaf. -/
def tally (h : Head) (z : Leaf) (x : Word) : List Tag → Nat → Nat
  | ts, 0 => x.count 5 + bit z h (top ts z)
  | [], i+1 => cap z i
  | _ :: ts, i+1 => tally h.next z (R x) ts i

theorem tally_at {h z x ts j} (hj : j ≤ List.length ts) :
    tally h z x ts j = (row x j).count 5 + bit z (level h j) (top (ts.drop j) z) := by
  induction j generalizing h x ts with
  | zero => rw [tally]; rfl
  | succ j ih =>
    cases ts with
    | nil => contradiction
    | cons t ts => exact ih (Nat.le_of_succ_le_succ hj)

theorem tally_cap (h z x ts i) :
    tally h z x ts (ts.length+i+1) = cap z i := by
  induction ts generalizing h x with
  | nil => simp [tally]
  | cons t ts ih =>
    rw [List.length_cons, Nat.succ_add, tally]
    exact ih h.next (R x)

def pulse (z' : Leaf) (d j : Nat) := if j ≤ d+3 then born z' else 0

theorem Trace.pascal {h q ts z extra z'} (tr : Trace h q ts z extra z')
    {x : Word} (hx : fits h x ts z = true)
    (j : Nat) (hj : tracked (level h j) = true) :
    tally h z' (join q x (R x)) (shift ts z extra) j =
      tally h z x ts j + tally h z x ts (j+1) + pulse z' ts.length j := by
  induction tr generalizing x j with
  | @step h q q' t ts z extra z' law hi bal tail ih =>
    have hl := ((Bool.and_eq_true _ _).mp law).1
    have hat := (Bool.and_eq_true _ _).mp hx
    have ho := ((Bool.and_eq_true _ _).mp hat.1).1
    have hy := fits_ok hat.2
    have he := (ok_join ho hy hl).2
    have hh : shift (t::ts) z extra = top ts z :: shift ts z extra := by
      cases ts <;> rfl
    rw [hh]
    cases j with
    | zero =>
      have hc := (intact_join ho hy hi).1
      specialize bal hj
      simp only [tally, hc, pulse, Nat.zero_le, ite_true]
      change _ + bit z' h (top ts z) =
        _ + bit z h t + (_ + bit z h.next (top ts z)) + born z'
      omega
    | succ j =>
      have index : pulse z' (t::ts).length (j+1) = pulse z' ts.length j := by
        unfold pulse; simp
      simp only [tally, he, index]
      exact ih hat.2 j hj
  | @stop q z extra z' ok cases =>
    have he : x = z.word := eq_of_beq ((Bool.and_eq_true _ _).mp hx).2
    subst x
    rcases cases with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 => rfl
      | i+6 => simp [shift,tally,cap,pulse] <;> (repeat first | omega | split)

end RunAppend
