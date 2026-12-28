module

public import Paper.Corr

@[expose] public section

section Rows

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
  | @step h q q' t ts z extra z' law _pick hi bal tail ih =>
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
  | @step h q q' t ts z extra z' law _pick hi bal tail ih =>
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
  | @step h q q' t ts z extra z' law _pick hi bal tail ih =>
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

end Rows

section Clock

/-!
# The clock for the corrected Pascal array

At time 12 the clock reads 2. The transition to C advances it by one.
At each new reading k the source fills levels 4 through 2^k+1.
-/

namespace RunAppend

def phase (n : Nat) : State := (State.A 0 0).run (n-12)
def height (n : Nat) := (phase n).rows.length
def band (n : Nat) := (phase n).leaf
def layer (n j : Nat) := row (W n) j
def H (n j : Nat) := tally .h0 (band n) (W n) (phase n).rows j
def birth (k : Nat) := 2^k+k+3

theorem run_one (s : State) (i : Nat) : s.run (i+1) = (s.run i).next := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih => exact ih s.next

theorem phase_step {n : Nat} (hn : 12 ≤ n) : phase (n+1) = (phase n).next := by
  unfold phase
  rw [show n+1-12=n-12+1 by omega, run_one]

theorem phase_later {n : Nat} (hn : 12 ≤ n) (i : Nat) :
    phase (n+i) = (phase n).run i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [← Nat.add_assoc, phase_step (by omega),ih,run_one]

theorem phase_holds {n : Nat} (hn : 12 ≤ n) :
    holds (phase n) (W n) = true := by
  have h := later (by decide : 0 < 12) start (n-12)
  rw [Nat.add_sub_of_le hn] at h
  exact h

theorem phase_event (k : Nat) : phase (event (k+3)) = .E (size k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k+1+3=k+4 by omega, event_step k,
      phase_later (by unfold event; have := size_pow k; omega), ih, return_E, size]

theorem event_eq (k : Nat) : event k = birth k + 2 := by rfl

theorem phase_leaf_C (s : State) :
    s.leaf = .C ↔ atE (s.run 2) = true := by
  cases s with
  | A m n | B m n => cases m <;> simp [State.run, State.next, State.leaf,atE]
  | C | D | E => simp [State.run, State.next, State.leaf,atE]

theorem birth_le (k : Nat) (hk : 3 ≤ k) : 14 ≤ birth k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm]
  unfold birth
  have := size_pow l
  omega

theorem birth_iff {n : Nat} (hn : 12 ≤ n) :
    band n = .C ↔ ∃ k, 3 ≤ k ∧ n = birth k := by
  rw [band, phase_leaf_C, ← phase_later hn,
      ← last_four (phase_holds (n:=n+2) (by omega)), four_iff]
  constructor
  · rintro ⟨k,hk,he⟩
    refine ⟨k,?_,by unfold birth; omega⟩
    apply Nat.le_of_not_lt
    intro h
    have : k = 2 := by omega
    subst k; simp at he; omega
  · rintro ⟨k,hk,he⟩
    exact ⟨k,by omega,by unfold birth at he; omega⟩

theorem height_ge (n : Nat) : 6 ≤ height n := depth _

theorem birth_height {n k : Nat} (hn : 12 ≤ n) (hk : 3 ≤ k) (he : n+1 = birth k) :
    height n + 3 = 2^k+1 := by
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm] at hl
  subst k
  have hC : (phase n).next.leaf = .C := by
    rw [←phase_step hn]
    exact (birth_iff (n:=n+1) (by omega)).mpr ⟨_,hk,he⟩
  have hE := phase_event l
  rw [event_eq,←he,Nat.add_assoc,phase_later hn] at hE
  unfold height
  have hs := size_pow l
  generalize phase n = st at *
  cases st with
  | B m s =>
    cases m with
    | zero =>
      change State.E s = .E (size l) at hE
      simp only [State.E.injEq] at hE
      simp only [State.rows, rep_len, List.length_cons,List.length_nil]
      omega
    | succ => contradiction
  | A | C | D | E => contradiction

theorem W_pos_step {n : Nat} (hn : 0 < n) : W (n+1) = W n ++ R (W n) := by
  cases n with
  | zero => contradiction
  | succ n => exact W_step n

theorem level_tracked (j : Nat) (hj : 4 ≤ j) : tracked (level .h0 j) = true := by
  induction hj with
  | refl => rfl
  | step _ ih =>
    rw [level_step]
    generalize level Head.h0 _ = a at *
    cases a <;> first | contradiction | rfl

theorem level_deep (j : Nat) (hj : 2 ≤ j) : deep (level .h0 j) = true := by
  induction hj with
  | refl => rfl
  | step _ ih =>
    rw [level_step]
    generalize level Head.h0 _ = a at *
    cases a <;> first | contradiction | rfl

theorem phase_iso {n : Nat} (hn : 12 ≤ n) : isolated .h0 (W n) (phase n).rows := by
  induction hn with
  | refl =>
    intro j hj hd
    change j ≤ 6 at hj
    match j with
    | 0 | 1 => contradiction
    | 2 | 3 | 4 | 5 | 6 => rfl
    | _+7 => omega
  | @step n hn ih =>
    have h := (all_trace _).isolates (phase_holds hn) ih
    rw [State.shift_next,join_plain] at h
    rw [W_pos_step (n:=n) (Nat.lt_of_lt_of_le (by decide : 0 < 12) hn),phase_step hn]
    exact h

theorem bonds_zero {n j : Nat} (hn : 12 ≤ n) (hj : 2 ≤ j) (hd : j ≤ height n) :
    bonds (layer n j) = 0 := phase_iso hn j hd (level_deep j hj)

theorem layer_fuses {n j : Nat} (hn : 12 ≤ n) (hd : j < height n) :
    Fuses (layer n j) (layer n (j+1)) (layer (n+1) j) := by
  unfold layer
  rw [W_pos_step (n:=n) (Nat.lt_of_lt_of_le (by decide : 0 < 12) hn)]
  exact (all_trace _).joins (phase_holds hn) hd

theorem pascal {n j : Nat} (hn : 12 ≤ n) (hj : 4 ≤ j) :
    H (n+1) j = H n j + H n (j+1) + pulse (band (n+1)) (height n) j := by
  have h := (all_trace _).pascal (phase_holds hn) j (level_tracked j hj)
  rw [State.shift_next,join_plain] at h
  unfold H band height
  rw [W_pos_step (n:=n) (Nat.lt_of_lt_of_le (by decide : 0 < 12) hn),phase_step hn]
  exact h

end RunAppend

end Clock

section Frame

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
  | @step h q q' t ts z extra z' law _pick hi bal tail ih =>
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

end Frame
