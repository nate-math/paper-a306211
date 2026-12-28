module

public import Paper.Exact

@[expose] public section

/-! Exact differences and a sum formula for the even symbols. -/

namespace RunAppend
open Finset

theorem third_eval (f : ℕ → ℤ) (n : ℕ) : third f n =
    f (n+3) - 3*f (n+2) + 3*f (n+1) - f n := by
  simp only [third,diff,Nat.add_assoc,Nat.reduceAdd]
  omega

theorem fourth_third (f : ℕ → ℤ) (n : ℕ) :
    fourth f n = third f (n+1) - third f n := rfl

def impulse (a n : ℕ) : ℤ := (n+1-a).choose 3

theorem impulse_third (a n : ℕ) :
    third (impulse a) n = if a ≤ n+1 then 1 else 0 := by
  rw [third_eval]
  unfold impulse
  split
  · rename_i h
    rw [show n+3+1-a=n+1-a+3 by omega,show n+2+1-a=n+1-a+2 by omega,
        show n+1+1-a=n+1-a+1 by omega]
    simp only [Nat.choose_succ_succ,Nat.choose_zero_right,Nat.choose_one_right]
    simp only [Nat.succ_eq_add_one,Nat.reduceAdd]
    omega
  · have : ∀ k, k ≤ 2 → k.choose 3 = 0 :=
      fun k h => Nat.choose_eq_zero_of_lt (by omega)
    rw [this _ (by omega),this _ (by omega),this _ (by omega),this _ (by omega)]
    rfl

theorem impulse_fourth (a n : ℕ) :
    fourth (impulse a) n = if a = n+2 then 1 else 0 := by
  rw [fourth_third,impulse_third,impulse_third]
  split_ifs <;> omega

def poly2 (n : ℕ) : ℤ := 1 + (↑(n-3) : ℤ) + (n-3).choose 2
def twos (K n : ℕ) : ℤ := poly2 n + ∑ k ∈ Icc 2 K, impulse (birth k) n

theorem poly2_fourth {n : ℕ} (hn : 3 ≤ n) :
    fourth poly2 n = 0 := by
  rw [fourth_eval]
  unfold poly2
  rw [show n+4-3=n-3+4 by omega,show n+3-3=n-3+3 by omega,
      show n+2-3=n-3+2 by omega, show n+1-3=n-3+1 by omega]
  simp only [Nat.choose_succ_succ,Nat.choose_zero_right,Nat.choose_one_right]
  simp only [Nat.succ_eq_add_one,Nat.reduceAdd]
  omega

theorem twos_fourth {n K : ℕ} (hn : 3 ≤ n) (hK : n+2 < birth (K+1)) :
    fourth (twos K) n = hit 4 (n+4) := by
  have h : fourth (twos K) n =
      fourth poly2 n + ∑ k ∈ Icc 2 K, fourth (impulse (birth k)) n := by
    simp only [fourth, diff, twos, sum_sub_distrib]
    omega
  rw [h, poly2_fourth hn, zero_add]
  simp only [impulse_fourth,hit]
  by_cases he : ∃ k, 2 ≤ k ∧ n+4 = 2^k + k + 5
  · rw [ite_eq_left ((four_iff _).mpr he)]
    obtain ⟨k, hk, he⟩ := he
    have hke : birth k = n+2 := by unfold birth; omega
    have hkK : k ≤ K := by
      by_contra! hc
      have := birth_mono (show K+1 ≤ k by omega)
      omega
    rw [sum_eq_single_of_mem k (mem_Icc.mpr ⟨hk,hkK⟩), ite_eq_left hke]
    intro i _ hi
    apply ite_eq_right
    rcases lt_or_gt_of_ne hi with h|h <;> have := birth_strict h <;> omega
  · rw [ite_eq_right (mt (four_iff _).mp he)]
    apply sum_eq_zero
    intro i hi
    apply ite_eq_right
    intro hie
    exact he ⟨i,(mem_Icc.mp hi).1, by unfold birth at hie; omega⟩

theorem twos_base (K n : ℕ) (hn : 3 ≤ n) (hu : n < 7) :
    countAt 2 n = twos K n := by
  have hz : ∑ k ∈ Icc 2 K, impulse (birth k) n = 0 := by
    apply sum_eq_zero
    intro k hk
    have := birth_mono (mem_Icc.mp hk).1
    rw [show birth 2 = 9 by rfl] at this
    unfold impulse
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    rfl
  rw [twos,hz,add_zero]
  have ht : ∀ i : Fin 4, countAt 2 (3+i.val) = poly2 (3+i.val) := by decide +kernel
  simpa only [Nat.add_sub_of_le hn] using ht ⟨n-3,by omega⟩

/-- The count of 2s with an arbitrary sufficiently high cutoff. -/
theorem two_exact {n K : ℕ} (hn : 3 ≤ n) (hK : n < birth (K+1)) :
    countAt 2 n = twos K n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 7
    · exact twos_base K n hn h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n by omega)
    have hh := (even_differences k (by omega)).1.trans
      (twos_fourth (K:=K) (by omega) (by omega)).symm
    rw [fourth_eval,fourth_eval,ih k (by omega) (by omega) (by omega),
      ih (k+1) (by omega) (by omega) (by omega),ih (k+2) (by omega) (by omega) (by omega),
      ih (k+3) (by omega) (by omega) (by omega)] at hh
    rw [Nat.add_comm 4]
    omega

def coupled (n : ℕ) := 4 * countAt 4 n + 6 * countAt 2 n
def second (f : ℕ → ℤ) := diff (diff f)

theorem coupled_step {n : ℕ} (hn : 3 ≤ n) :
    third coupled (n+1) - third coupled n =
      4*hit 3 (n+3) + 10*hit 4 (n+4) - 4*hit 4 (n+3) := by
  obtain ⟨h,h'⟩ := even_differences n hn
  rw [← fourth_third]
  simp only [fourth_eval,coupled] at *
  omega

theorem pow_two_even {k : ℕ} (hk : 2 ≤ k) : 2^k % 2 = 0 := by
  cases k with
  | zero => omega
  | succ k => rw [pow_succ]; omega

theorem next_birth (k : ℕ) : birth (k+1) = birth k + 2^k + 1 := by
  unfold birth
  rw [pow_succ]
  omega

theorem ending_hits {k x : ℕ} (hk : 2 ≤ k) (hx : x ≤ 2^k) :
    hit 4 (birth k+x+2) = (if x = 0 then 1 else 0) ∧
    hit 3 (birth k+x+2) = (if x % 2 = 0 ∧ 0 < x ∧ x < 2^k then 1 else 0) := by
  unfold hit
  rw [show birth k+x+2=2^k+k+5+x by unfold birth; omega,ending_block k x hk hx]
  by_cases h : x = 0
  · simp [h]
  · have hp : 0 < x := by omega
    by_cases h' : x % 2 = 0 ∧ x < 2^k <;> simp [h,hp,h']

theorem block_hits {k x : ℕ} (hk : 2 ≤ k) (hx : x ≤ 2^k) :
    hit 4 (birth k+x+3) = (if x = 2^k then 1 else 0) ∧
    hit 3 (birth k+x+3) = (if x % 2 = 1 ∧ x+1 < 2^k then 1 else 0) ∧
    hit 4 (birth k+x+4) = (if x+1 = 2^k then 1 else 0) := by
  by_cases h : x = 2^k
  · subst x
    have h₁ := ending_hits (k:=k+1) (x:=0) (by omega) (Nat.zero_le _)
    have h₂ := (ending_hits (k:=k+1) (x:=1) (by omega)
      (Nat.one_le_two_pow)).1
    rw [next_birth] at h₁ h₂
    simp only [Nat.add_zero,Nat.add_assoc,Nat.reduceAdd,ite_true,one_ne_zero,ite_false] at h₁ h₂ ⊢
    split_ifs at * <;> omega
  · have h₁ := ending_hits (x:=x+1) hk (by omega)
    rw [show birth k+(x+1)+2=birth k+x+3 by omega] at h₁
    by_cases he : x+1 = 2^k
    · have h₂ := (ending_hits (k:=k+1) (x:=0) (by omega) (Nat.zero_le _)).1
      rw [next_birth, show birth k+2^k+1+0+2=birth k+x+4 by omega] at h₂
      split_ifs <;> omega
    · have h₂ := (ending_hits (x:=x+2) hk (by omega)).1
      rw [show birth k+(x+2)+2=birth k+x+4 by omega] at h₂
      split_ifs <;> omega

def blockLaw (k x : ℕ) : Prop :=
  let n := birth k+x
  third (countAt 2) n = (k : ℤ) - 1 + (if x = 2^k then 1 else 0) ∧
  third coupled n = 2*(n : ℤ) - 8 - 2*(x%2 : ℕ) + (if x = 2^k then 6 else 0) ∧
  second coupled n = (n : ℤ)*n - 10*n + 23 + 7*k + (x%2 : ℕ)

theorem block_advance {k x l y : ℕ} (hk : 2 ≤ k) (hx : x ≤ 2^k)
    (next : (x < 2^k ∧ l = k ∧ y = x+1) ∨ (x = 2^k ∧ l = k+1 ∧ y = 0))
    (h : blockLaw k x) : blockLaw l y := by
  have hn : 3 ≤ birth k + x := by unfold birth; omega
  have he : birth l + y = birth k + x + 1 := by
    rcases next with ⟨_,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · omega
    · rw [next_birth]
  have ht := coupled_step hn
  have hu := (even_differences _ hn).1
  rw [fourth_third] at hu
  have hv : second coupled (birth k+x+1) - second coupled (birth k+x) =
      third coupled (birth k+x) := rfl
  have hw : (((birth k+x+1 : ℕ) : ℤ)*(birth k+x+1 : ℕ)) =
      ((birth k+x : ℕ) : ℤ)*(birth k+x : ℕ) + 2*(birth k+x : ℕ) + 1 := by
    push_cast
    ring
  obtain ⟨h₁,h₂,h₃⟩ := block_hits hk hx
  rw [h₁,h₂,h₃] at ht
  rw [h₃] at hu
  have hev := pow_two_even hk
  simp only [blockLaw] at h ⊢
  rw [he,hw]
  rcases next with ⟨_,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · split_ifs at * <;> omega
  · have hp := Nat.one_le_two_pow (n:=k+1)
    split_ifs at * <;> omega

set_option maxRecDepth 10000 in
private theorem first_law : blockLaw 2 0 := by
  unfold blockLaw
  decide +kernel

/-- The oscillations cancel down to an alternating unit in the second difference. -/
theorem even_block (k x : ℕ) (hk : 2 ≤ k) (hx : x ≤ 2^k) : blockLaw k x := by
  have hi : blockLaw k 0 := by
    clear hx
    induction hk with
    | refl => exact first_law
    | @step k h ih =>
      have hend : ∀ r ≤ 2^k, blockLaw k r := by
        intro r hr
        induction r with
        | zero => exact ih
        | succ r ihr =>
          exact block_advance h (by omega) (.inl ⟨by omega,rfl,rfl⟩) (ihr (by omega))
      exact block_advance h (le_refl _) (.inr ⟨rfl,rfl,rfl⟩) (hend _ le_rfl)
  induction x with
  | zero => exact hi
  | succ x ih =>
    exact block_advance hk (by omega) (.inl ⟨by omega,rfl,rfl⟩) (ih (by omega))

end RunAppend
