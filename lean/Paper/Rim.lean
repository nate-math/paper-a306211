module

public import Paper.Passage

@[expose] public section

/-! The two sides of a birth rectangle have simple Fibonacci lengths.
Fives are compulsory strictly inside, apart from the first few rows. -/
open Real Finset
open scoped goldenRatio
noncomputable section
namespace RunAppend

def discount (k n j : ℕ) := φ^k*ρ^(n-j)

theorem discount_pos (k n j : ℕ) : 0 < discount k n j :=
  mul_pos (pow_pos goldenRatio_pos _) (pow_pos rho_pos _)

theorem discount_eq {k n j : ℕ} (hn : j+k ≤ n) :
    discount k n j = ρ^(n-j-k) := by
  rw [discount,show n-j=n-j-k+k by omega,pow_add,mul_left_comm, mul_comm (φ^k),cancel_rho,mul_one,Nat.add_sub_cancel]

theorem discount_cap {k t n j : ℕ} (hn : j+k+t ≤ n) :
    discount k n j ≤ ρ^t := by
  rw [discount_eq (by omega)]
  exact pow_le_pow_of_le_one rho_pos.le rho_lt.le (by omega)

theorem discount_step {j n : ℕ} (hj : j < n) (k : ℕ) :
    discount k (n+1) j = ρ * discount k n j ∧
    discount k (n+1) j = q * discount k n (j+1) := by
  unfold discount q
  rw [show n+1-j=n-j+1 by omega,pow_succ,
    show n-j=n-(j+1)+1 by omega,pow_succ]
  constructor <;> ring

theorem discount_fib {k n j : ℕ} (hn : j+k ≤ n) (d : ℕ) :
    discount k n j*φ^(n-j-k+d)=φ^d := by
  rw [discount_eq hn,pow_add,←mul_assoc,cancel_rho,one_mul]

theorem epoch_between {n k : ℕ} (hk : 3 ≤ k) (hl : birth k ≤ n) (hu : n < birth (k+1)) :
    epoch n = k := by
  have he := clock (n:=n) (by have := birth_le k hk; omega)
  rcases lt_trichotomy (epoch n) k with h|h|h
  · have := birth_mono (show epoch n+1 ≤ k by omega)
    omega
  · exact h
  · have := birth_mono (show k+1 ≤ epoch n by omega)
    omega

theorem epoch_mem {k n : ℕ} (hk : 3 ≤ k) (hn : birth k ≤ n) : k ∈ levels n := by
  have hh := clock (n:=n) (by have := birth_le k hk; omega)
  refine mem_Icc.mpr ⟨hk,?_⟩
  by_contra h
  have := birth_mono (by omega : epoch n+1 ≤ k)
  omega

theorem J_one_scale {n k j : ℕ} (hk : 3 ≤ k) (hl : birth k ≤ n)
    (hu : n < birth (k+1)) (hj : fringe k ≤ j) :
    J n j = parts (n-birth k) (2^k+2-j) := by
  rw [J_eq,sum_eq_single_of_mem k (epoch_mem hk hl)]
  · rfl
  intro i hi hn
  have he := (mem_Icc.mp hi).2
  rw [epoch_between hk hl hu] at he
  have hf : 2*2^i ≤ 2^k := by
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [chunk,Nat.sub_eq_zero_of_le (by unfold fringe at hj; omega : 2^i+2 ≤ j)]
  simp [parts]

theorem J_west {k j : ℕ} (hk : 3 ≤ k) (hj : fringe k ≤ j) :
    J (birth k) j = if j < 2^k+2 then 1 else 0 := by
  rw [J_one_scale hk le_rfl (birth_strict (Nat.lt_succ_self k)) hj,Nat.sub_self,parts_zero]
  split_ifs <;> omega

theorem J_south {n k : ℕ} (hk : 3 ≤ k) (hl : birth k ≤ n)
    (hu : n < birth (k+1)) : J n (rim k) = 1 ∧ J n (rim k+1) = 0 := by
  have hp := Nat.one_le_two_pow (n:=k)
  have he : fringe k ≤ rim k := by unfold fringe rim; omega
  rw [J_one_scale hk hl hu he,J_one_scale hk hl hu (he.trans (Nat.le_succ _)),
    show 2^k+2-rim k=1 by unfold rim; omega,
    show 2^k+2-(rim k+1)=0 by unfold rim; omega]
  simp [parts]

theorem J_interior {n k j : ℕ} (hk : 3 ≤ k) (hn : birth k < n) (hj : j < rim k) :
    2 ≤ J n j := by
  rw [J_eq]
  refine le_trans ?_ (single_le_sum (f:=chunk n j) (fun _ _ => Nat.zero_le _)
    (epoch_mem hk hn.le))
  refine le_trans ?_ (parts_mono _ (by unfold rim at hj; omega : 2 ≤ 2^k+2-j))
  simp [parts,sum_range_succ]
  omega

theorem interior_five {n k j : ℕ} (hk : 3 ≤ k) (hn : birth k < n) (hj : j < rim k)
    (hd : j ≤ height n) (hj' : 6 ≤ j) : 5 ∈ layer n j := by
  have h := (fives_high (by have := birth_le k hk; omega : 12 ≤ n) hj' hd).2
  have := J_interior hk hn hj
  apply List.count_pos_iff.mp; omega

theorem spine_epoch {n k : ℕ} (hn : 12 ≤ n) (he : epoch n = k) :
    spine n = n-k := by
  have := spine_le hn
  unfold epoch at he; omega

theorem west_fib {k j : ℕ} (hk : 3 ≤ k) (hj : fringe k ≤ j) (hu : j ≤ rim k) :
    tailLength (birth k) j + 1 = Nat.fib (birth k-j-k+2) := by
  have hn := birth_le k hk
  have he := epoch_between hk le_rfl (birth_strict (Nat.lt_succ_self k))
  have hw : weight (birth k) j + 1 = Nat.fib (2^k+2-j+1) := by
    have ha : 2^k+2-j ≤ birth k+1 := by unfold birth; have := Nat.zero_le (2^k); omega
    rw [weight,←sum_range_add_sum_Ico _ ha]
    have h₁ : (∑ i ∈ range (2^k+2-j), Nat.fib i*J (birth k) (j+i)) =
        ∑ i ∈ range (2^k+2-j), Nat.fib i := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [J_west hk (by omega),ite_eq_left (by omega),mul_one]
    have h₂ : (∑ i ∈ Ico (2^k+2-j) (birth k+1), Nat.fib i*J (birth k) (j+i)) = 0 := by
      apply sum_eq_zero
      intro i hi
      have := (mem_Ico.mp hi).1
      rw [J_west hk (by omega),ite_eq_right (by omega),mul_zero]
    rw [h₁,h₂,add_zero,←Nat.fib_succ_eq_succ_sum]
  unfold rim at hu
  rw [tailLength,add_assoc,hw,spine_epoch (by omega) he,
    show 2^k+2-j+1=birth k-j-k by unfold birth; omega,
    show birth k-k+1-j=birth k-j-k+1 by unfold birth; omega,Nat.fib_add_two,add_comm]

theorem south_fib {n k : ℕ} (hk : 3 ≤ k) (hl : birth k ≤ n) (hu : n < birth (k+1)) :
    tailLength n (rim k) = Nat.fib (n-rim k-k+1) := by
  have hn := birth_le k hk
  have he := epoch_between hk hl hu
  have hw : weight n (rim k) = 0 := by
    apply sum_eq_zero
    intro i _
    cases i with
    | zero => simp
    | succ i =>
      have h := (J_mono n (by omega : rim k+1 ≤ rim k+(i+1))).trans_eq (J_south hk hl hu).2
      rw [Nat.eq_zero_of_le_zero h,mul_zero]
  have h : rim k+k ≤ n := by unfold rim; unfold birth at hl; omega
  rw [tailLength,hw,add_zero,spine_epoch (by omega) he,
    show n-k+1-rim k=n-rim k-k+1 by omega]

end RunAppend
