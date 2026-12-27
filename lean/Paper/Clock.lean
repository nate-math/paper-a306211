module

public import Paper.Rows

@[expose] public section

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
