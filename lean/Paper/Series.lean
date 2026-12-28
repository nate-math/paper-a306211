module

public import Paper.Stream
public import Mathlib.RingTheory.PowerSeries.WellKnown

@[expose] public section

noncomputable section Rational

/-! Formal power series for the correction F - J. The cutoff M in a
series formula means summing scales 3 through M+2. Every coefficient
of degree at most M is already final. -/
open Finset PowerSeries
namespace RunAppend.GF

local notation "z" => (PowerSeries.X : PowerSeries ℤ)
abbrev Series := PowerSeries ℤ
def U (d : ℕ) : Series := ↑(invOneSubPow ℤ d)
def alt : Series := PowerSeries.mk fun n => (-1:ℤ)^n
def den : Series := (1-z)^4*(1+z)
def base : Series := z^12*(1-z+z^2+z^3)*U 6*alt
def per : Series := z*(1+z^2+z^3)*U 4*alt
def starts (M : ℕ) : Series := ∑ i ∈ range M, z^birth (i+3)
def correction (M : ℕ) := base + starts M*(per-U 2)
def seq (p : Series) (n : ℕ) := coeff n p

theorem U_add (a b : ℕ) : U (a+b) = U a*U b := by
  rw [U,U,U,invOneSubPow_add]; rfl

theorem U_mul (d : ℕ) : U d*(1-z)^d = 1 := by
  rw [U,←invOneSubPow_inv_eq_one_sub_pow]
  exact (invOneSubPow ℤ d).val_inv

theorem U_coeff (d n : ℕ) : coeff n (U (d+1)) = ((d+n).choose d:ℤ) := by
  rw [U,invOneSubPow_val_succ_eq_mk_add_choose,coeff_mk]

theorem U_two (n : ℕ) : coeff n (U 2) = 1+n := by
  rw [U_coeff 1,Nat.choose_one_right]; push_cast; rfl

theorem alt_mul : alt*(1+z) = 1 := mk_neg_one_pow_mul_one_add_eq_one ℤ

theorem den_mul : U 4*alt*den = 1 := by
  rw [den,mul_mul_mul_comm,U_mul,alt_mul,mul_one]

theorem base_mul : base*den = U 2*z^12-U 2*z^13+U 2*z^14+U 2*z^15 := by
  have he : U 6 = U 2*U 4 := U_add 2 4
  rw [base,he]
  calc
    _ = z^12*(1-z+z^2+z^3)*U 2*(U 4*alt*den) := by ring
    _ = _ := by rw [den_mul]; ring

theorem per_mul : (per-U 2)*den = -1+2*z+z^2+z^4 := by
  have he : U 2*den = (1-z)^2*(1+z) := by
    rw [den,show (1-z)^4=(1-z)^2*(1-z)^2 by ring,←mul_assoc,←mul_assoc,U_mul,one_mul]
  rw [sub_mul,he,per,mul_assoc _ alt den,mul_assoc,←mul_assoc (U 4) alt den,den_mul]
  ring

theorem den_form : den = 1-3*z^1+2*z^2+2*z^3-3*z^4+z^5 := by rw [den]; ring

theorem den_coeff (p : Series) (n : ℕ) :
    coeff n (p*den) = filter5 (seq p) n := by
  rw [den_form]
  have he : p*(1-3*z^1+2*z^2+2*z^3-3*z^4+z^5) =
      p-((p*z^1+p*z^1)+p*z^1)+(p*z^2+p*z^2)+(p*z^3+p*z^3)
        -((p*z^4+p*z^4)+p*z^4)+p*z^5 := by ring
  simp only [he,map_add,map_sub,coeff_mul_X_pow',filter5,delay,seq]
  ring

theorem impulses_coeff (p : Series) (n : ℕ) :
    coeff n (p*((per-U 2)*den)) = impulses (seq p) n := by
  rw [per_mul,show p*(-1+2*z+z^2+z^4) = -p+(p*z^1+p*z^1)+p*z^2+p*z^4 by ring]
  simp only [map_add,map_neg,coeff_mul_X_pow',impulses,delay,seq]
  ring

theorem base_coeff (n : ℕ) : coeff n (base*den) = baseHit n := by
  rw [base_mul]
  simp only [map_add,map_sub,coeff_mul_X_pow',U_two,baseHit]
  split_ifs <;> omega

theorem starts_coeff {n M : ℕ} (hm : n ≤ M) :
    seq (starts M) n = birthHit n := by
  rw [seq,starts,map_sum,←birthHit_sum hm]
  simp only [coeff_X_pow]

theorem impulses_eq {n M : ℕ} (hm : n ≤ M) : impulses (seq (starts M)) n =
    impulses birthHit n := by
  unfold impulses delay
  rw [starts_coeff hm,starts_coeff (by omega : n-1 ≤ M),starts_coeff (by omega : n-2 ≤ M),
    starts_coeff (by omega : n-4 ≤ M)]

theorem correction_filter {n M : ℕ} (hm : n ≤ M) :
    filter5 (seq (correction M)) n = filter5 error5 n := by
  rw [←den_coeff,correction,add_mul,mul_assoc _ (per-U 2) den,map_add,
    base_coeff,impulses_coeff,impulses_eq hm,filter5_identity]

theorem correction_coeff {n M : ℕ} (hm : n ≤ M) :
    coeff n (correction M) = error5 n := by
  change seq (correction M) n = error5 n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hh (i : ℕ) (hi : 0 < i) : delay (seq (correction M)) n i = delay error5 n i := by
      rw [delay,delay]
      split
      · exact ih _ (by omega) (by omega)
      · rfl
    have he := correction_filter hm
    rw [filter5,filter5,hh 1 (by decide),hh 2 (by decide),hh 3 (by decide),
      hh 4 (by decide),hh 5 (by decide)] at he
    omega

end RunAppend.GF

end Rational

noncomputable section Series

/-! Coefficientwise generating function for the number of fives.
Only finitely many scales contribute to any given coefficient. -/
open Finset PowerSeries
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

end Series
