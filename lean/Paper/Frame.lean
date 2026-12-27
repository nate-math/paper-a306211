module

public import Paper.Clock

@[expose] public section

/-! The effective height and the corrected length satisfy the companion identity. -/
namespace RunAppend

def slack : Leaf → Nat
  | .A | .D => 4
  | _ => 5

def spine (n : Nat) := height n + slack (band n)
def epoch (n : Nat) := n - spine n

theorem state_spine (s : State) :
    s.next.rows.length + slack s.next.leaf + born s.next.leaf =
    s.rows.length + slack s.leaf + 1 := by
  cases s with
  | A m s | B m s =>
    cases m <;> simp [State.next,State.rows,State.leaf,slack,born,rep_len] <;> omega
  | C | D | E =>
    simp [State.next,State.rows,State.leaf,slack,born,rep_len] <;> omega

theorem spine_step {n : Nat} (hn : 12 ≤ n) :
    spine (n+1) + born (band (n+1)) = spine n + 1 := by
  unfold spine band height
  rw [phase_step hn]; exact state_spine _

theorem spine_le {n : Nat} (hn : 12 ≤ n) : spine n ≤ n := by
  induction hn with
  | refl => decide
  | @step n h ih =>
    change spine (n+1) ≤ n+1
    have := spine_step h
    omega

theorem epoch_step {n : Nat} (hn : 12 ≤ n) :
    epoch (n+1) = epoch n + born (band (n+1)) := by
  have := spine_le hn
  have := spine_step hn
  unfold epoch; omega

theorem spine_ge (n : Nat) : height n+4 ≤ spine n := by
  unfold spine
  cases band n <;> simp [slack]

theorem birth_strict {k l : Nat} (h : k < l) : birth k < birth l := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt h)
  unfold birth; omega

theorem clock {n : Nat} (hn : 12 ≤ n) :
    2 ≤ epoch n ∧ birth (epoch n) ≤ n ∧ n < birth (epoch n+1) := by
  induction hn with
  | refl => decide
  | @step n hn ih =>
    change 12 ≤ n at hn
    rw [epoch_step hn]
    by_cases hc : band (n+1) = .C
    · obtain ⟨k,hk,he⟩ := (birth_iff (n:=n+1) (by omega)).mp hc
      have hke : k = epoch n + 1 := by
        rcases Nat.lt_trichotomy k (epoch n+1) with h|h|h
        · have h' : birth k ≤ birth (epoch n) := by
            rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|l
            · rw [e]; exact Nat.le_refl _
            · exact Nat.le_of_lt (birth_strict l)
          omega
        · exact h
        · have := birth_strict h; omega
      rw [hc, show born .C = 1 by rfl, ←hke]
      exact ⟨by omega, by omega, by have : birth k < birth (k+1) := birth_strict (Nat.lt_succ_self k); omega⟩
    · have he : n+1 ≠ birth (epoch n+1) := fun e =>
        hc ((birth_iff (n:=n+1) (by omega)).mpr ⟨_,by omega,e⟩)
      simp only [born, hc, ite_false, Nat.add_zero]
      omega

theorem source_step {n : Nat} (hn : 12 ≤ n) (j : Nat) :
    pulse (band (n+1)) (height n) j =
    if epoch n < epoch (n+1) ∧ j ≤ 2^(epoch (n+1))+1 then 1 else 0 := by
  by_cases hc : band (n+1) = .C
  · have he := epoch_step hn
    rw [hc,show born .C = 1 by rfl] at he
    have h₁ := clock hn
    have h₂ := clock (n:=n+1) (by omega)
    have ht := birth_height hn (k:=epoch (n+1)) (by omega) (by rw [he] at h₂ ⊢; omega)
    rw [pulse,hc,ht,show born .C = 1 by rfl]
    simp [he]
  · have he := epoch_step hn
    simp [pulse,born,hc,he]

def adj (h : Head) (z : Leaf) (t : Tag) : Int :=
  -1 + initialMark h + endCost t - 2*(bit z h t : Int)

def rated (h : Head) (z : Leaf) (x : Word) (ts : List Tag) (j : Nat) : Int :=
  ((row x j).length : Int) + adj (level h j) z (top (ts.drop j) z)

def TL (n j : Nat) : Int := rated .h0 (band n) (W n) (phase n).rows j

theorem rated_tail (h z x t ts j) :
    rated h z x (t::ts) (j+1) = rated h.next z (R x) ts j := rfl

theorem join_length {x y : Word} {h h' : Head} {ta tb : Tag} {q : Cut}
    (hx : ok h ta x = true) (hy : ok h' tb y = true)
    (hq : q.right ≤ 2) :
    ((join q x y).length : Int) = x.length + (y.length : Int) + cost q := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at hx hy
  unfold join keep cost
  split <;> simp only [List.length_append,List.length_dropLast,List.length_drop] <;> omega

theorem Trace.rate {h q ts z extra z'} (tr : Trace h q ts z extra z')
    {x : Word} (hx : fits h x ts z = true) (j : Nat)
    (hj : tracked (level h j) = true) (lt : j < ts.length) :
    rated h z' (join q x (R x)) (shift ts z extra) j + 2*(born z' : Int) =
      rated h z x ts j + rated h z x ts (j+1) := by
  induction tr generalizing x j with
  | @step h q q' t ts z extra z' law hi bal tail ih =>
    have hl := ((Bool.and_eq_true _ _).mp law).1
    have hat := (Bool.and_eq_true _ _).mp hx
    have ho := ((Bool.and_eq_true _ _).mp hat.1).1
    have hy := fits_ok hat.2
    have hh : shift (t::ts) z extra = top ts z :: shift ts z extra := by
      cases ts <;> rfl
    rw [hh]
    cases j with
    | zero =>
      have hr := of_decide_eq_true ((Bool.and_eq_true _ _).mp
        ((Bool.and_eq_true _ _).mp hl).1).1
      have hw := join_length ho hy hr
      have hm := (of_decide_eq_true ((Bool.and_eq_true _ _).mp hi).1).2.2 hj
      specialize bal hj
      rw [rated_tail]
      change ((join q x (R x)).length : Int) + adj h z' (top ts z) + 2*(born z' : Int) =
        ((x.length : Int) + adj h z t) + ((R x).length + adj h.next z (top ts z))
      unfold adj; omega
    | succ j =>
      rw [rated_tail,(ok_join ho hy hl).2,rated_tail h z x t ts (j+1),rated_tail]
      exact ih hat.2 j hj (Nat.lt_of_succ_lt_succ lt)
  | stop => simp at lt

theorem TL_step {n j : Nat} (hn : 12 ≤ n) (hj : 4 ≤ j) (lt : j < height n) :
    TL (n+1) j + 2*(born (band (n+1)) : Int) = TL n j + TL n (j+1) := by
  have he := (all_trace _).rate (phase_holds hn) j (level_tracked j hj) lt
  rw [State.shift_next,join_plain] at he
  unfold TL band
  rw [W_pos_step (n:=n) (by omega),phase_step hn]
  exact he

end RunAppend
