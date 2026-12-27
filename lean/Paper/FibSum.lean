module

public import Paper.EvenSize

@[expose] public section

/-! Reordering the length formula. Every scale contributes a Fibonacci
weighted partial sum and a single unweighted correction. -/
namespace RunAppend
open Finset

theorem sum_restrict {M J : ℕ} (h : J ≤ M) (f : ℕ → ℕ) :
    ∑ i ∈ range J, f i = ∑ i ∈ range M, if i < J then f i else 0 := by
  rw [←sum_range_add_sum_Ico _ h]
  have hz : ∑ i ∈ Ico J M, (if i < J then f i else 0) = 0 := by
    apply sum_eq_zero
    intro i hi
    exact ite_eq_right (not_lt_of_ge (mem_Ico.mp hi).1)
  rw [hz,add_zero]
  exact sum_congr rfl fun i hi => (ite_eq_left (mem_range.mp hi)).symm

theorem sum_fib_range (m b N : ℕ) (h : m+2 ≤ N) :
    (∑ i ∈ range N, Nat.fib i * parts b (m+2-i)) + parts b (m+1) =
      ∑ u ∈ range (m+1), Nat.fib (m+3-u) * b.choose u := by
  have ha : (∑ i ∈ range N, Nat.fib i * parts b (m+2-i)) =
      ∑ i ∈ range N, ∑ u ∈ range (m+2), if i < m+2-u then Nat.fib i * b.choose u else 0 := by
    refine sum_congr rfl fun i _ => ?_
    rw [parts, sum_restrict (by omega : m+2-i ≤ m+2), mul_sum]
    refine sum_congr rfl fun u _ => ?_
    split_ifs <;> omega
  rw [ha,sum_comm,sum_range_succ]
  have hz : (∑ i ∈ range N, if i < m+2-(m+1) then Nat.fib i * b.choose (m+1) else 0) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    split
    · rw [show i=0 by omega, Nat.fib_zero,zero_mul]
    · rfl
  rw [hz,add_zero,parts,← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  rw [←sum_restrict (by omega : m+2-u ≤ N) (fun i => Nat.fib i * b.choose u),
      ←sum_mul,←add_one_mul,← Nat.fib_succ_eq_succ_sum]
  have := mem_range.mp hu
  rw [show m+2-u+1=m+3-u by omega]

def fibPart (n k : ℕ) :=
  ∑ u ∈ range (2^k+1), Nat.fib (2^k+3-u) * (n-birth k).choose u

def levels (n : ℕ) := Icc 3 (epoch n)

theorem sum_levels {A : Type} [AddCommMonoid A] (n : ℕ) (f : ℕ → A) :
    ∑ i ∈ range (epoch n-2), f (i+3) = ∑ k ∈ levels n, f k := by
  apply sum_bij (fun i _ => i+3)
  · intro i hi
    simp only [levels,mem_Icc]
    have := mem_range.mp hi
    omega
  · intro i _ j _ he; omega
  · intro k hk
    have := mem_Icc.mp hk
    exact ⟨k-3,mem_range.mpr (by omega),by omega⟩
  · intro i _; rfl

theorem J_eq (n j : ℕ) : J n j = ∑ k ∈ levels n, chunk n j k := sum_levels _ _

theorem born_le {n k : ℕ} (hn : 12 ≤ n) (hk : k ∈ levels n) : birth k ≤ n :=
  (birth_mono (mem_Icc.mp hk).2).trans (clock hn).2.1

theorem weight_reordered {n : ℕ} (hn : 12 ≤ n) :
    weight n 0 + J n 1 = ∑ k ∈ levels n, fibPart n k := by
  simp only [weight,J_eq,Nat.zero_add,mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have h := born_le hn hk
  unfold birth at h
  exact sum_fib_range _ _ _ (by omega)

theorem parts_mono (b : ℕ) : Monotone (parts b) := by
  intro i j hij
  exact sum_le_sum_of_subset (range_mono hij)

theorem J_mono (n : ℕ) : Antitone (J n) := by
  intro i j hij
  exact sum_le_sum fun k _ => parts_mono _ (Nat.sub_le_sub_left hij _)

end RunAppend
