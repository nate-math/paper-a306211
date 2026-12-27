module

public import Paper.Tails

@[expose] public section

/-! One active scale in a slightly overlapping system of dyadic windows.
The overlap permits bounded shifts in the generation index. -/

open Finset Real
open scoped goldenRatio
noncomputable section
namespace RunAppend

def Active (n k : ℕ) : Prop := 8 ≤ k ∧ 27*2^k ≤ 10*n ∧ 10*n ≤ 55*2^k

def scale (n : ℕ) := Nat.log 2 (10*n/27)

theorem select_scale {n : ℕ} (hn : 700 ≤ n) :
    Active n (scale n) ∧ 10*n < 54*2^(scale n) := by
  have hl : 256 ≤ 10*n/27 := by omega
  have h : 8 ≤ scale n := Nat.le_log_of_pow_le (by decide) hl
  have h₁ : 2^scale n ≤ 10*n/27 := Nat.pow_log_le_self 2 (by omega)
  have h₂ : 10*n/27 < 2^(scale n+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at h₂
  exact ⟨⟨h,by omega,by omega⟩,by omega⟩

theorem small_k {k : ℕ} (hk : 8 ≤ k) : 10*(k+3) ≤ 2^k := by
  induction hk with
  | refl => decide
  | @step k h ih =>
    rw [pow_succ]; omega

theorem Active.size {n k : ℕ} (h : Active n k) : 256 ≤ 2^k :=
  Nat.pow_le_pow_right (by decide : 0 < 2) h.1

theorem Active.big {n k : ℕ} (h : Active n k) : 14 ≤ n := by
  have := h.size
  have := h.2
  omega

theorem Active.time {n k : ℕ} (h : Active n k) :
    birth k ≤ n ∧ 16*2^k ≤ 10*(n-birth k) ∧ 2*(n-birth k) ≤ 9*2^k := by
  have := small_k h.1
  have := h.2
  unfold birth
  omega

theorem Active.mem {n k : ℕ} (h : Active n k) : k ∈ levels n := by
  have hs := h.big
  have he := (clock (n:=n) (by omega)).2.2
  have := h.time.1
  exact mem_Icc.mpr ⟨by have := h.1; omega,by
    by_contra! hc
    have := birth_mono (show epoch n+1 ≤ k by omega)
    omega⟩

theorem Active.off {n k i : ℕ} (h : Active n k) (hi : i ≠ k) :
    |lower (n-birth i) (2^i) - (if k < i then 1 else 0)| ≤ (0.97:ℝ)^(2^k) ∧
    |tip (n-birth i) (2^i)| ≤ (0.97:ℝ)^(2^k) := by
  have hs := h.size
  have hn := h.2
  have hk := small_k h.1
  rw [abs_of_nonneg (tip_nn _ _)]
  rcases lt_or_gt_of_ne hi with hl|hl
  · have hh : 2^(i+1) ≤ 2^k :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hl
    rw [pow_succ] at hh
    have hb : 4*(2^i+1) ≤ n-birth i := by unfold birth; omega
    have hc : 2^k ≤ n-birth i := by unfold birth; omega
    have hp := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 0.97) (by norm_num) hc
    rw [ite_eq_right (not_lt_of_ge hl.le),sub_zero, abs_of_nonneg (lower_nn _ _)]
    exact ⟨(lower_early (by omega)).trans hp,(tip_early hb).trans hp⟩
  · have hh : 2^(k+1) ≤ 2^i :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hl
    rw [pow_succ] at hh
    have hb : n-birth i ≤ 2*2^i := by unfold birth; omega
    have hp := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 0.97) (by norm_num)
      (by omega : 2^k ≤ 2^i)
    rw [ite_eq_left hl,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (lower_le _ _))]
    exact ⟨(upper_late hb).trans hp,(tip_late hb).trans hp⟩

theorem tail_rho {k K : ℕ} (hk : 3 ≤ k) (h : k ≤ K) :
    φ*ρ^K + ∑ i ∈ Icc 3 K, ρ^i * (if k < i then 1 else 0) = φ*ρ^k := by
  induction h with
  | refl =>
    rw [sum_eq_zero,add_zero]
    intro i hi
    rw [ite_eq_right (not_lt_of_ge (mem_Icc.mp hi).2),mul_zero]
  | @step K h ih =>
    change k ≤ K at h
    have he : Icc 3 (K+1) = insert (K+1) (Icc 3 K) := by
      ext i; simp only [mem_Icc,mem_insert]; omega
    rw [he,sum_insert (by simp),ite_eq_left (by omega : k < K+1),mul_one,pow_succ,←ih]
    linear_combination ρ^K * phi_rho + ρ^K * rho_expr

theorem sum_scale_error {n k : ℕ} (h : Active n k) (f : ℕ → ℝ)
    (hf : ∀ i, i ≠ k → |f i| ≤ (0.97:ℝ)^(2^k)) :
    |(∑ i ∈ levels n, ρ^i * f i) - ρ^k * f k| ≤ (n:ℝ) * 0.97^(2^k) := by
  rw [←sum_erase_eq_sub h.mem]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ (levels n).erase k, (0.97:ℝ)^(2^k) := by
      refine sum_le_sum fun i hi => ?_
      rw [abs_mul,abs_of_pos (pow_pos rho_pos _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ rho_pos.le rho_lt.le)).trans
        (hf i (mem_erase.mp hi).1)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have he : ((levels n).erase k).card ≤ n := by
        apply le_trans card_erase_le
        rw [levels,Nat.card_Icc,epoch]
        omega
      gcongr

theorem F_scale {n k : ℕ} (h : Active n k) :
    |kernelF n - ρ^k * tip (n-birth k) (2^k)| ≤ (n:ℝ) * 0.97^(2^k) := by
  rw [kernelF_sum (by have := h.big; omega)]
  exact sum_scale_error h (fun i => tip (n-birth i) (2^i)) fun _ hi => (h.off hi).2

theorem L_scale {n k : ℕ} (h : Active n k) :
    |kernelL n - ρ^k * (φ + lower (n-birth k) (2^k))| ≤ (n:ℝ) * 0.97^(2^k) := by
  have ht := tail_rho (mem_Icc.mp h.mem).1 (mem_Icc.mp h.mem).2
  have hs := sum_scale_error h (fun i => lower (n-birth i) (2^i) -
    (if k < i then 1 else 0)) fun _ hi => (h.off hi).1
  simp only [mul_sub,sum_sub_distrib,lt_self_iff_false,ite_false,sub_zero] at hs
  unfold kernelL levels
  unfold levels at hs
  rw [mul_add,mul_comm _ φ,←ht]
  convert hs using 2
  ring

end RunAppend
