module

public import Paper.Clock
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A sum of truncated Pascal rows

A new interval of ones at a birth contributes exactly a partial binomial
sum at any later time. In rows six and higher the formula is exact
including the terminal correction. Rows four and five also see the seed.
-/

namespace RunAppend

open Finset

def parts (b J : ℕ) : ℕ := ∑ j ∈ range J, b.choose j

theorem parts_succ (b J : ℕ) :
    parts (b+1) J = parts b J + parts b (J-1) := by
  cases J with
  | zero => simp [parts]
  | succ J =>
    rw [parts,sum_range_succ']
    simp only [Nat.choose_succ_succ, sum_add_distrib, Nat.choose_zero_right,
      Nat.add_sub_cancel]
    rw [parts,sum_range_succ',Nat.choose_zero_right]
    unfold parts
    simp only [Nat.succ_eq_add_one]
    omega

theorem parts_zero (J : ℕ) : parts 0 J = if 0 < J then 1 else 0 := by
  cases J with
  | zero => simp [parts]
  | succ J => rw [parts,sum_range_succ']; simp

/-- The contribution of scale k to level j, used only for n at or after birth. -/
def chunk (n j k : ℕ) := parts (n-birth k) (2^k+2-j)

def J (n j : ℕ) := ∑ i ∈ range (epoch n-2), chunk n j (i+3)

theorem chunk_step {n k : ℕ} (hk : birth k ≤ n) (j : ℕ) :
    chunk (n+1) j k = chunk n j k + chunk n (j+1) k := by
  unfold chunk
  rw [show n+1-birth k=n-birth k+1 by omega, parts_succ,Nat.sub_sub]

theorem birth_mono {k l : ℕ} (h : k ≤ l) : birth k ≤ birth l := by
  rcases h.eq_or_lt with e|l
  · rw [e]
  · exact (birth_strict l).le

theorem J_step {n : ℕ} (hn : 12 ≤ n) (j : ℕ) :
    J (n+1) j = J n j + J n (j+1) + pulse (band (n+1)) (height n) j := by
  obtain ⟨he,hb,lt⟩ := clock hn
  have hE := epoch_step hn
  have old : ∑ i ∈ range (epoch n-2), chunk (n+1) j (i+3) = J n j + J n (j+1) := by
    unfold J
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => chunk_step ?_ _
    have := mem_range.mp hi
    exact le_trans (birth_mono (by omega : i+3 ≤ epoch n)) hb
  rw [source_step hn]
  have hnxt := (clock (n:=n+1) (by omega)).2.1
  unfold J at *
  by_cases hc : band (n+1) = .C
  · simp only [hc,born,ite_true] at hE
    rw [hE] at hnxt ⊢
    have hit : n+1 = birth (epoch n+1) := by omega
    rw [show epoch n+1-2=epoch n-2+1 by omega,sum_range_succ,old]
    rw [show epoch n-2+3=epoch n+1 by omega,chunk,← hit,Nat.sub_self,parts_zero]
    congr 1
    split <;> split <;> omega
  · simp only [born,hc,ite_false,Nat.add_zero] at hE
    rw [hE,old]
    simp

theorem J_seed (j : ℕ) : J 12 j = 0 := by
  rw [J,show epoch 12 = 2 by rfl]; simp

def remnant (n j : ℕ) := if j = 4 then n-8 else if j = 5 then 1 else 0

theorem remnant_step {n j : ℕ} (hn : 12 ≤ n) (hj : 4 ≤ j) :
    remnant (n+1) j = remnant n j + remnant n (j+1) := by
  unfold remnant; repeat first | omega | split

theorem H_seed (j : ℕ) (hj : 4 ≤ j) : H 12 j = remnant 12 j := by
  match j with
  | 0 | 1 | 2 | 3 => omega
  | 4 | 5 | 6 => rfl
  | i+7 =>
    unfold H
    rw [show i+7 = (phase 12).rows.length+i+1 by change i+7=6+i+1; omega,
      tally_cap]
    change 0 = _
    unfold remnant
    change 0 = if 6+i+1=4 then 12-8 else if 6+i+1=5 then 1 else 0
    repeat first | omega | split

theorem H_closed {n j : ℕ} (hn : 12 ≤ n) (hj : 4 ≤ j) :
    H n j = J n j + remnant n j := by
  induction hn generalizing j with
  | refl => rw [J_seed,Nat.zero_add,H_seed _ hj]
  | step hn ih =>
    rw [pascal hn hj, J_step hn,remnant_step hn hj, ih hj, ih (by omega : 4 ≤ j+1)]
    omega

theorem H_high {n j : ℕ} (hn : 12 ≤ n) (hj : 6 ≤ j) :
    H n j = J n j := by
  rw [H_closed hn (by omega)]
  simp [remnant,show j ≠ 4 by omega, show j ≠ 5 by omega]

theorem H_cap {n j : ℕ} (hd : height n < j) :
    H n j = cap (band n) (j-height n-1) := by
  have he : j = (phase n).rows.length+(j-height n-1)+1 := by unfold height at *; omega
  have ht := tally_cap .h0 (band n) (W n) (phase n).rows (j-height n-1)
  rw [← he] at ht
  exact ht

theorem H_zero {n j : ℕ} (hd : height n+3 < j) : H n j = 0 := by
  rw [H_cap (by omega)]
  cases band n <;> simp [cap] <;> omega

theorem J_zero {n j : ℕ} (hn : 12 ≤ n) (hd : height n+3 < j) : J n j = 0 := by
  have := height_ge n
  rw [←H_high hn (by omega)]
  exact H_zero hd

theorem H_near {n j : ℕ} (hd : j ≤ height n) :
    H n j = (layer n j).count 5 + bit (band n) (level .h0 j) ((phase n).tag j) :=
  tally_at hd

theorem bit_le (z : Leaf) (h : Head) (t : Tag) : bit z h t ≤ 1 := by
  cases h <;> simp only [bit] <;> split <;> omega

theorem fives_high {n j : ℕ} (hn : 12 ≤ n) (hj : 6 ≤ j) (hd : j ≤ height n) :
    (layer n j).count 5 ≤ J n j ∧ J n j ≤ (layer n j).count 5 + 1 := by
  rw [← H_high hn hj,H_near hd]
  have := bit_le (band n) (level .h0 j) ((phase n).tag j)
  omega

end RunAppend
