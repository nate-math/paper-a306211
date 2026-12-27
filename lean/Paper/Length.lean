module

public import Paper.Pascal
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Length from partial binomial sums weighted by Fibonacci numbers

For j ≥ 5 the corrected length is twice the Fibonacci number at
the effective height plus twice a Fibonacci-weighted sum of the
higher corrected counts of 5s. Only the three new levels require
a separate check when a stack grows.
-/

namespace RunAppend
open Finset

def weight (n j : ℕ) : ℕ := ∑ i ∈ range (n+1), Nat.fib i * J n (j+i)

def tailLength (n j : ℕ) : ℕ := Nat.fib (spine n+1-j) + weight n j

theorem cutoff_zero {n j : ℕ} (hn : 12 ≤ n) (hj : n ≤ j) : J n j = 0 := by
  have := spine_le hn
  have := spine_ge n
  exact J_zero hn (by omega)

theorem weight_extend {n r : ℕ} (hn : 12 ≤ n) (j : ℕ) (hr : n ≤ r) :
    weight n j = ∑ i ∈ range r, Nat.fib i * J n (j+i) := by
  have h (s : ℕ) (hs : n ≤ s) : ∑ i ∈ range s, Nat.fib i * J n (j+i) =
      ∑ i ∈ range n, Nat.fib i * J n (j+i) := by
    induction hs with
    | refl => rfl
    | @step s hs ih =>
      rw [sum_range_succ,ih,cutoff_zero hn (show n ≤ j+s by exact le_trans hs (Nat.le_add_left _ _))]
      simp
  exact (h (n+1) (Nat.le_succ n)).trans (h r hr).symm

theorem weight_step {n : ℕ} (hn : 12 ≤ n) (j : ℕ) :
    weight (n+1) j = weight n j + weight n (j+1) +
      ∑ i ∈ range (n+1), Nat.fib i * pulse (band (n+1)) (height n) (j+i) := by
  rw [weight_extend (n:=n+1) (by omega) j (le_refl _)]
  unfold weight
  rw [←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [J_step hn,show j+i+1=j+1+i by omega,Nat.mul_add,Nat.mul_add]

theorem tailLength_step {n j : ℕ} (hn : 12 ≤ n) (hj : j < height n) :
    tailLength (n+1) j + born (band (n+1)) = tailLength n j + tailLength n (j+1) := by
  unfold tailLength
  rw [weight_step hn]
  have hs := spine_ge n
  have ht := spine_le hn
  have hsp := spine_step hn
  have hF : Nat.fib (spine n+1-j) =
      Nat.fib (spine n-j-1) + Nat.fib (spine n-j) := by
    rw [show spine n+1-j=spine n-j-1+2 by omega, Nat.fib_add_two,
        show spine n-j-1+1=spine n-j by omega]
  rw [show spine n+1-(j+1)=spine n-j by omega]
  by_cases hc : band (n+1) = .C
  · have bh : born (band (n+1)) = 1 := by rw [hc]; rfl
    rw [bh] at hsp ⊢
    have hp : band n = .B := by
      unfold band at hc ⊢
      rw [phase_step hn] at hc
      generalize phase n = s at *
      cases s with
      | B => rfl
      | _ => contradiction
    have hnB : spine n = height n + 5 := by unfold spine; rw [hp]; rfl
    have hsum : (∑ i ∈ range (n+1), Nat.fib i * pulse (band (n+1)) (height n) (j+i)) + 1 =
        Nat.fib (spine n-j) := by
      let a := height n+4-j
      have hr : a ≤ n+1 := by unfold a; omega
      rw [←sum_range_add_sum_Ico _ hr]
      have hp₁ : (∑ i ∈ range a, Nat.fib i * pulse (band (n+1)) (height n) (j+i)) =
          ∑ i ∈ range a, Nat.fib i := by
        refine sum_congr rfl fun i hi => ?_
        have := mem_range.mp hi
        rw [pulse,ite_eq_left (by unfold a at *; omega : j+i ≤ height n+3),bh,Nat.mul_one]
      have hp₂ : (∑ i ∈ Ico a (n+1), Nat.fib i * pulse (band (n+1)) (height n) (j+i)) = 0 := by
        refine sum_eq_zero fun i hi => ?_
        have := (mem_Ico.mp hi).1
        simp [pulse,show ¬j+i ≤ height n+3 by unfold a at *; omega]
      rw [hp₁,hp₂, Nat.add_zero,← Nat.fib_succ_eq_succ_sum,show a+1=spine n-j by unfold a; omega]
    rw [show spine (n+1)=spine n by omega]
    omega
  · have bh : born (band (n+1)) = 0 := by simp [born,hc]
    rw [bh] at hsp ⊢
    simp only [pulse,bh,ite_self,mul_zero,sum_const_zero]
    rw [show spine (n+1)+1-j=spine n-j+2 by omega,Nat.fib_add_two,
        show spine n-j+1=spine n+1-j by omega]
    omega


def nearWeight (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  f (j+1) + f (j+2) + 2*f (j+3) + 3*f (j+4) + 5*f (j+5)

theorem weight_short {n j : ℕ} (hn : 12 ≤ n) (hj : 5 ≤ j) (hd : height n ≤ j+2) :
    weight n j = nearWeight (H n) j := by
  rw [weight,←sum_range_add_sum_Ico _ (by omega : 6 ≤ n+1)]
  have hz : (∑ i ∈ Ico 6 (n+1), Nat.fib i * J n (j+i)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have := (mem_Ico.mp hi).1
    rw [J_zero hn (by omega),mul_zero]
  rw [hz,add_zero,nearWeight]
  simp only [sum_range_succ, sum_range_zero, Nat.fib_zero, zero_mul, zero_add, Nat.fib_one,
    one_mul, Nat.fib_two, show Nat.fib 3 = 2 by rfl, show Nat.fib 4 = 3 by rfl,
    show Nat.fib 5 = 5 by rfl]
  rw [H_high hn (j:=j+1) (by omega), H_high hn (j:=j+2) (by omega),
    H_high hn (j:=j+3) (by omega), H_high hn (j:=j+4) (by omega),
    H_high hn (j:=j+5) (by omega)]

def border (h : Head) (z : Leaf) (x : Word) (ts : List Tag) (j : ℕ) : Prop :=
  rated h z x ts j = 2*((Nat.fib (ts.length+slack z+1-j) +
    nearWeight (tally h z x ts) j : ℕ) : ℤ)

theorem border_succ (h z x t ts j) :
    border h z x (t::ts) (j+1) ↔ border h.next z (R x) ts j := by
  unfold border
  rw [rated_tail,List.length_cons,
    show ts.length+1+slack z+1-(j+1) = ts.length+slack z+1-j by omega]
  rfl

theorem Trace.rim {h q ts z extra z'} (tr : Trace h q ts z extra z')
    {x : Word} (hx : fits h x ts z = true) (j : ℕ) (low : ts.length ≤ j)
    (high : j ≤ (shift ts z extra).length) :
    border h z' (join q x (R x)) (shift ts z extra) j := by
  induction tr generalizing x j with
  | @step h q q' t ts z extra z' law hi bal tail ih =>
    have hl := ((Bool.and_eq_true _ _).mp law).1
    have hat := (Bool.and_eq_true _ _).mp hx
    have ho := ((Bool.and_eq_true _ _).mp hat.1).1
    have hy := fits_ok hat.2
    have hh : shift (t::ts) z extra = top ts z :: shift ts z extra := by
      cases ts <;> rfl
    rw [hh] at high ⊢
    cases j with
    | zero => simp at low
    | succ j =>
      rw [border_succ,(ok_join ho hy hl).2]
      exact ih hat.2 j (Nat.le_of_succ_le_succ low) (Nat.le_of_succ_le_succ high)
  | @stop q z extra z' ok cases =>
    have he : x = z.word := eq_of_beq ((Bool.and_eq_true _ _).mp hx).2
    subst x
    rcases cases with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
      simp only [shift, List.length_nil, List.length_cons] at high <;>
      interval_cases j <;> rfl

theorem tail_exact {n j : ℕ} (hn : 12 ≤ n) (hj : 5 ≤ j) (hd : j ≤ height n) :
    TL n j = 2*(tailLength n j : ℤ) := by
  induction hn generalizing j with
  | refl =>
    change j ≤ 6 at hd
    unfold tailLength
    rw [weight_short (by decide) hj (by change 6 ≤ j+2; omega)]
    interval_cases j <;> rfl
  | @step n hn ih =>
    change 12 ≤ n at hn
    change j ≤ height (n+1) at hd
    change TL (n+1) j = _
    by_cases ht : j < height n
    · have he := TL_step hn (j:=j) (by omega) ht
      rw [ih hj (by omega),ih (j:=j+1) (by omega) (by omega)] at he
      have := tailLength_step hn ht
      change TL (n+1) j = 2*(tailLength (n+1) j : ℤ)
      omega
    · have high : height (n+1) ≤ j+2 := by
        have hs := spine_step hn
        have := spine_ge (n+1)
        have hm : spine n ≤ height n+5 := by unfold spine; cases band n <;> simp [slack]
        omega
      change TL (n+1) j = 2*(tailLength (n+1) j : ℤ)
      unfold tailLength
      rw [weight_short (by omega) hj high]
      change border .h0 (band (n+1)) (W (n+1)) (phase (n+1)).rows j
      unfold height at hd
      rw [phase_step hn] at hd
      unfold band
      rw [phase_step hn, W_pos_step (n:=n) (by omega)]
      rw [← State.shift_next] at hd ⊢
      exact (all_trace _).rim (phase_holds hn) j (Nat.le_of_not_gt ht) hd

end RunAppend
