module

public import Paper.Pascal
public import Mathlib.Tactic.IntervalCases

@[expose] public section

section Length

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
  | @step h q q' t ts z extra z' law _pick hi bal tail ih =>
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

end Length

section Five

/-!
# The exact count of fives

A cubic correction in gap counts plus a fixed binomial polynomial recovers
the first four rows left out of the Pascal recurrence.
-/
namespace RunAppend

theorem layer_ok {n j : ℕ} (hn : 12 ≤ n) (hd : j ≤ height n) :
    ok (level .h0 j) ((phase n).tag j) (layer n j) = true :=
  fits_ok (fits_at (phase_holds hn) hd)

private theorem five_add {x y : Word} {t₃ t₄ : Tag}
    (hx : ok .h3 t₃ x = true) (hy : ok .h4 t₄ y = true) (t : Tag) :
    cnt 5 (join (cut3 t) x y) - cnt 5 x =
      cnt 5 y + cnt 5 (cut3 t).insert := by
  have hk : (keep (cut3 t) x).count 5 = x.count 5 := by
    obtain ⟨u,rfl⟩ := List.getLast?_eq_some_iff.mp (ok_last hx)
    unfold keep
    rw [List.dropLast_concat]
    split
    · cases t₃ <;> simp [Tag.last]
    · rfl
  have ht : (y.drop (cut3 t).right).count 5 = y.count 5 := by
    obtain ⟨r,v,w,hm,rfl⟩ := find_start
      ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hy).1).2
    simp [Head.pieces] at hm
    obtain ⟨rfl,rfl⟩ := hm
    cases t <;> simp [cut3,X,plain]
  simp only [cnt,join,List.count_append,hk,ht]
  omega

theorem five_law (s : State) :
    cnt 5 (cut3 (s.tag 2)).insert = indicator s 4 3 ∧
    (bit s.leaf .h4 (s.tag 4) : ℤ) = indicator s 3 4 := by
  cases s with
  | A m s | B m s =>
    match m with
    | 0 | 1 | 2 | _+3 => exact ⟨rfl,rfl⟩
  | C s | D s | E s => exact ⟨rfl,rfl⟩

theorem fourth_fives {n : ℕ} (hn : 12 ≤ n) :
    fourth (countAt 5) n = (J n 4 : ℤ) + n - 8 - hit 3 (n+4) + hit 4 (n+3) := by
  have h := phase_holds hn
  have hd := height_ge n
  have f := five_add (layer_ok hn (j:=3) (by omega)) (layer_ok hn (j:=4) (by omega))
    ((phase n).tag 2)
  rw [fourth,diff,d3 _ _ (by omega),d3 _ _ hn,r3_step hn h]
  change cnt 5 (join _ (layer n 3) (layer n 4)) - cnt 5 (layer n 3) = _
  rw [f,
    (five_law _).1,inc_hit hn h 3 4,inc_hit hn h 4 3,← (five_law _).2]
  have hc := H_closed hn (j:=4) (by decide)
  rw [H_near (by omega)] at hc
  change (layer n 4).count 5 + bit (phase n).leaf .h4 ((phase n).tag 4) =
    J n 4 + (n-8) at hc
  unfold cnt
  omega

theorem small_J_step {n j : ℕ} (hn : 12 ≤ n) (hj : j ≤ 3) :
    (J (n+1) j : ℤ) = J n j + (J n (j+1) : ℤ) + hit 4 (n+3) := by
  have hd := height_ge n
  rw [J_step hn,pulse,ite_eq_left (by omega : j ≤ height n + 3),Nat.cast_add,Nat.cast_add]
  congr 1
  have he : band (n+1) = .C ↔ (W (n+3)).getLast? = some 4 := by
    rw [show n+3=n+1+2 by rfl,band,phase_leaf_C,←phase_later (n:=n+1) (by omega),
      ←last_four (phase_holds (n:=n+1+2) (by omega))]
  simp only [hit,born,he]; split <;> rfl

def third (f : ℕ → ℤ) := diff (diff (diff f))
def main5 (n : ℕ) : ℤ := J n 0

theorem J_third {n : ℕ} (hn : 12 ≤ n) :
    third main5 n = J n 3 + hit 4 (n+3) - hit 4 (n+4) + hit 4 (n+5) := by
  have h₀ := small_J_step hn (j:=0) (by decide)
  have h₁ := small_J_step hn (j:=1) (by decide)
  have h₂ := small_J_step hn (j:=2) (by decide)
  have h₃ := small_J_step (n:=n+1) (by omega) (j:=0) (by decide)
  have h₄ := small_J_step (n:=n+1) (by omega) (j:=1) (by decide)
  have h₅ := small_J_step (n:=n+2) (by omega) (j:=0) (by decide)
  simp only [third,diff,main5,Nat.reduceAdd,Nat.add_assoc] at *
  omega

theorem J_fourth {n : ℕ} (hn : 12 ≤ n) :
    fourth main5 n = J n 4 + 2*hit 4 (n+4) - 2*hit 4 (n+5) + hit 4 (n+6) := by
  change third main5 (n+1) - third main5 n = _
  rw [J_third (by omega),J_third hn,small_J_step hn (by decide)]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  omega

def low5 (n : ℕ) : ℤ :=
  countAt 5 n - main5 n + countAt 4 (n+1) + third (countAt 2) (n-1)

theorem low5_fourth {n : ℕ} (hn : 12 ≤ n) : fourth low5 n = (n : ℤ) - 8 := by
  have a := fourth_fives hn
  have b := J_fourth hn
  have c := (even_differences (n+1) (by omega)).2
  have h₀ := (even_differences (n-1) (by omega)).1
  have h₁ := (even_differences n (by omega)).1
  have h₂ := (even_differences (n+1) (by omega)).1
  have h₃ := (even_differences (n+2) (by omega)).1
  have E (f : ℕ → ℤ) (i : ℕ) : fourth f i =
      f (i+4) - 4*f (i+3) + 6*f (i+2) - 4*f (i+1) + f i := by
    simp only [fourth, diff, Nat.add_assoc,Nat.reduceAdd]
    omega
  rw [E] at a b c ⊢
  change third _ _ - third _ _ = _ at h₀ h₁ h₂ h₃
  simp only [low5,Nat.add_assoc, Nat.reduceAdd, Nat.add_sub_cancel,
    show n-1+1=n by omega,show n-1+4=n+3 by omega,
    show n+2-1=n+1 by omega,show n+3-1=n+2 by omega,
    show n+4-1=n+3 by omega] at *
  omega

theorem fourth_eval (f : ℕ → ℤ) (n : ℕ) : fourth f n =
    f (n+4) - 4*f (n+3) + 6*f (n+2) - 4*f (n+1) + f n := by
  simp only [fourth,diff,Nat.add_assoc,Nat.reduceAdd]
  omega

theorem fourth_unique {a : ℕ} {f g : ℕ → ℤ}
    (base : ∀ n, a ≤ n → n < a+4 → f n = g n)
    (step : ∀ n, a ≤ n → fourth f n = fourth g n)
    (n : ℕ) (hn : a ≤ n) : f n = g n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < a+4
    · exact base n hn h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n by omega)
    specialize step k (by omega)
    rw [fourth_eval,fourth_eval,ih k (by omega) (by omega),
        ih (k+1) (by omega) (by omega),ih (k+2) (by omega) (by omega),
        ih (k+3) (by omega) (by omega)] at step
    rw [Nat.add_comm 4]
    omega

def poly5 (n : ℕ) : ℤ :=
  let b := n-8
  1 + 4*(b.choose 1 : ℤ) + 3*(b.choose 2 : ℤ) + 2*(b.choose 3 : ℤ) + b.choose 5

theorem poly5_fourth (n : ℕ) (hn : 8 ≤ n) : fourth poly5 n = (n : ℤ) - 8 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hk; subst n
  rw [fourth_eval]
  simp only [poly5,Nat.add_assoc,Nat.reduceAdd]
  rw [show k+12-8=k+4 by omega,show k+11-8=k+3 by omega,show k+10-8=k+2 by omega,
    show k+9-8=k+1 by omega, Nat.add_sub_cancel]
  simp only [Nat.choose_succ_succ,Nat.choose_zero_right,Nat.choose_one_right]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd]
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem base_low5 : ∀ i : Fin 8, low5 (8+i.val) = poly5 (8+i.val) := by
  decide +kernel

/-- The count of 5s equals a sum over the dyadic scales, a fixed polynomial
and two corrections already determined by the even counts. -/
theorem five_exact (n : ℕ) (hn : 8 ≤ n) :
    countAt 5 n = main5 n + poly5 n - countAt 4 (n+1) - third (countAt 2) (n-1) := by
  have base (i : ℕ) (hi : 8 ≤ i) (hlt : i < 16) : low5 i = poly5 i := by
    have h := base_low5 ⟨i-8,by omega⟩
    simpa only [Nat.add_sub_of_le hi] using h
  have h : low5 n = poly5 n := by
    by_cases h : n < 12
    · exact base n hn (by omega)
    · exact fourth_unique (a:=12) (fun i hi hlt => base i (by omega) hlt)
        (fun i hi => (low5_fourth hi).trans (poly5_fourth i (by omega)).symm) n (by omega)
  unfold low5 at h
  omega

end RunAppend

end Five

section Exact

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

end Exact
