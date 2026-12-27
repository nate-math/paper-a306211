module

public import Paper.Stream

@[expose] public section

/-! The scalar correction to the dyadic sum has only four impulses
per scale after multiplication by (1-z)^4(1+z). -/
open Finset
namespace RunAppend

def error5 (n : ℕ) := countAt 5 n - main5 n
def birthHit (n : ℕ) := if 12 ≤ n then hit 4 (n+2) else 0
def baseHit (n : ℕ) : ℤ :=
  (n-11:ℕ) - (↑(n-12:ℕ):ℤ) + (↑(n-13:ℕ):ℤ) + (↑(n-14:ℕ):ℤ)

def delay (f : ℕ → ℤ) (n i : ℕ) := if i ≤ n then f (n-i) else 0
def filter5 (f : ℕ → ℤ) (n : ℕ) :=
  f n - 3*delay f n 1 + 2*delay f n 2 + 2*delay f n 3 - 3*delay f n 4 + delay f n 5
def impulses (f : ℕ → ℤ) (n : ℕ) := -f n + 2*delay f n 1 + delay f n 2 + delay f n 4

theorem last_sum {n : ℕ} (hn : 12 ≤ n) :
    hit 3 (n+2)+hit 3 (n+3)+hit 4 (n+2)+hit 4 (n+3)+hit 4 (n+4)=1 := by
  obtain ⟨k,x,hk,_,hx,rfl⟩ := block_here hn
  obtain ⟨ha,hb⟩ := ending_hits hk hx
  obtain ⟨hc,hd,he⟩ := block_hits hk hx
  rw [ha,hb,hc,hd,he]
  have := pow_two_even hk
  have : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  split_ifs <;> omega

theorem filter5_pair (f : ℕ → ℤ) (j : ℕ) :
    filter5 f (j+5) = fourth f (j+1) + fourth f j := by
  rw [filter5,fourth_eval,fourth_eval]
  simp only [delay,Nat.add_assoc,Nat.reduceAdd,ite_eq_left (by omega : 1 ≤ j+5),
    ite_eq_left (by omega : 2 ≤ j+5),ite_eq_left (by omega : 3 ≤ j+5),
    ite_eq_left (by omega : 4 ≤ j+5),ite_eq_left (by omega : 5 ≤ j+5),
    show j+5-1=j+4 by omega,show j+5-2=j+3 by omega,show j+5-3=j+2 by omega,
    show j+5-4=j+1 by omega,Nat.add_sub_cancel]
  omega

theorem error5_fourth {j : ℕ} (hj : 12 ≤ j) :
    fourth error5 j = (j:ℤ)-8-hit 3 (j+4)+hit 4 (j+3)-
      2*hit 4 (j+4)+2*hit 4 (j+5)-hit 4 (j+6) := by
  have ha := fourth_fives hj
  have hb := J_fourth hj
  rw [fourth_eval] at ha hb ⊢
  simp only [error5]
  omega

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
theorem filter5_initial : ∀ i : Fin 17,
    filter5 error5 i = baseHit i + impulses birthHit i := by decide +kernel

theorem filter5_identity (n : ℕ) :
    filter5 error5 n = baseHit n + impulses birthHit n := by
  by_cases hn : n < 17
  · exact filter5_initial ⟨n,hn⟩
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 5 ≤ n by omega)
  rw [Nat.add_comm] at hj
  subst n
  rw [filter5_pair,error5_fourth (by omega),error5_fourth (by omega)]
  have he := last_sum (n:=j+2) (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd] at he ⊢
  simp only [baseHit,impulses,delay,birthHit,show j+5-1=j+4 by omega,
    show j+5-2=j+3 by omega,show j+5-4=j+1 by omega,Nat.add_assoc,Nat.reduceAdd]
  split_ifs <;> omega

theorem error5_early {n : ℕ} (hn : n < 12) : J n 0 = 0 := by
  have h : ∀ i : Fin 12, J i 0 = 0 := by decide +kernel
  exact h ⟨n,hn⟩

theorem birthHit_sum {n M : ℕ} (hm : n ≤ M) :
    ∑ i ∈ range M, (if n = birth (i+3) then (1:ℤ) else 0) = birthHit n := by
  by_cases h : (W (n+2)).getLast? = some 4 ∧ 12 ≤ n
  · obtain ⟨hw,hn⟩ := h
    obtain ⟨k,hk,he⟩ := (four_iff _).mp hw
    have hk' : 3 ≤ k := by
      by_contra h'
      rw [show k=2 by omega] at he
      norm_num at he
      omega
    have hb : n = birth k := by unfold birth; omega
    have ht : k ≤ n := by rw [hb]; unfold birth; exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
    rw [sum_eq_single_of_mem (k-3) (mem_range.mpr (by omega)),Nat.sub_add_cancel hk',
      ite_eq_left hb,birthHit,ite_eq_left hn,hit,ite_eq_left hw]
    intro i _ hi
    apply ite_eq_right
    rw [hb]
    rcases lt_or_gt_of_ne (show i+3 ≠ k by omega) with h|h
    · exact (birth_strict h).ne'
    · exact (birth_strict h).ne
  · have hh : birthHit n = 0 := by
      rw [birthHit,hit]
      split_ifs <;> tauto
    rw [hh]
    apply sum_eq_zero
    intro i _
    apply ite_eq_right
    rintro he
    have := birth_le (i+3) (by omega)
    exact h ⟨(four_iff _).mpr ⟨i+3,by omega,by rw [he,birth]⟩,by omega⟩

end RunAppend
