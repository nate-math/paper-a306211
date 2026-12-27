module

public import Paper.Rational

@[expose] public section

/-! Coefficientwise generating function for the number of fives.
Only finitely many scales contribute to any given coefficient. -/
open Finset PowerSeries
noncomputable section
namespace RunAppend.GF

local notation "z" => (PowerSeries.X : PowerSeries ℤ)

def binBlock (m : ℕ) := ∑ i ∈ range (m+2), z^i*U (i+1)
def seriesB (k : ℕ) := z^birth k * binBlock (2^k)
def seriesJ (M : ℕ) := ∑ i ∈ range M, seriesB (i+3)
def y := z*U 1

theorem bin_term (n i : ℕ) : coeff n (z^i * U (i+1)) = (n.choose i : ℤ) := by
  rw [coeff_X_pow_mul']
  split
  · rename_i h
    rw [U_coeff,Nat.add_sub_of_le h]
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]

theorem bin_coeff (m n : ℕ) :
    coeff n (binBlock m) = (parts n (m+2):ℤ) := by
  simp only [binBlock,map_sum,bin_term,parts,Nat.cast_sum]

theorem seriesB_coeff (n k : ℕ) :
    coeff n (seriesB k) = if birth k ≤ n then (chunk n 0 k : ℤ) else 0 := by
  rw [seriesB,coeff_X_pow_mul',bin_coeff,chunk,Nat.sub_zero]

theorem seriesJ_coeff {n M : ℕ} (hm : n ≤ M) :
    coeff n (seriesJ M) = main5 n := by
  rw [seriesJ,map_sum,main5]
  by_cases hn : 12 ≤ n
  · obtain ⟨hk,he,hl⟩ := clock hn
    have hs : epoch n-2 ≤ M := by unfold epoch; omega
    rw [J,Nat.cast_sum,←sum_subset (range_mono hs) (f:=fun i => coeff n (seriesB (i+3))) ?_]
    · apply sum_congr rfl
      intro i hi
      rw [seriesB_coeff,ite_eq_left ((birth_mono (by have := mem_range.mp hi; omega)).trans he)]
    · intro i _ hi
      rw [mem_range] at hi
      rw [seriesB_coeff,ite_eq_right (not_le.mpr (hl.trans_le (birth_mono (by omega))))]
  · rw [error5_early (by omega),Nat.cast_zero]
    apply sum_eq_zero
    intro i _
    rw [seriesB_coeff,ite_eq_right (by have := birth_le (i+3) (by omega); omega)]

theorem U_one_pow (i : ℕ) : U 1^i = U i := by
  induction i with
  | zero => simp [U,invOneSubPow_zero]
  | succ i ih => rw [pow_succ,ih,←U_add]

theorem U_first : U 1 + z*U 2 = U 2 := by
  have hh : U 2*(1-z) = U 1 := by
    rw [U_add 1 1,mul_assoc,←pow_one (1-z),U_mul,mul_one]
  rw [←hh]; ring

theorem bin_expand (m : ℕ) :
    binBlock m = U 2 + z^2*U 3*(∑ i ∈ range m, y^i) := by
  rw [binBlock,sum_range_succ',sum_range_succ',mul_sum]
  simp only [pow_zero,one_mul,Nat.zero_add,pow_one]
  rw [add_assoc,add_comm (z*U 2),U_first,add_comm _ (U 2)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [y,mul_pow,U_one_pow,show i+1+1=i+2 by omega,show i+2+1=i+3 by omega,U_add i 3,pow_add]
  ring

/-- The rational series denoted by P in the formula for fives. -/
def P := z^4*(1+z^2+z^3)*U 4*alt
def seriesScale (k : ℕ) :=
  z^(2^k+k)*(P + z^5*U 3*(∑ i ∈ range (2^k), y^i))
def generating (M : ℕ) := base + ∑ i ∈ range M, seriesScale (i+3)

theorem scale_expand (k : ℕ) :
    seriesScale k = seriesB k + z^birth k*(per-U 2) := by
  rw [seriesScale,seriesB,bin_expand,birth,pow_add (z) (2^k+k) 3,P,per]
  ring

theorem generating_expand (M : ℕ) :
    generating M = seriesJ M + correction M := by
  simp only [generating,scale_expand,sum_add_distrib,seriesJ,correction,starts,sum_mul]
  ring

/-- The cutoff can be moved arbitrarily far to the right. This is an
identity at every degree over the integers, requiring no convergence. -/
theorem generating_function {n M : ℕ} (hm : n ≤ M) :
    coeff n (generating M) = countAt 5 n := by
  rw [generating_expand,map_add,seriesJ_coeff hm,correction_coeff hm,error5]; ring

end RunAppend.GF
