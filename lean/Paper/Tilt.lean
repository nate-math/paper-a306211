module

public import Paper.Gold

@[expose] public section

/-! Probability representations with explicit errors for both statistics. -/
open Finset Real
open scoped goldenRatio
noncomputable section
namespace RunAppend

theorem sum_over {ι : Type} (s : Finset ι) (f : ι → ℝ) (a : ℝ) :
    (∑ k ∈ s, f k) / a = ∑ k ∈ s, f k / a := by simp only [div_eq_mul_inv,sum_mul]

def kernelL (n : ℕ) : ℝ :=
  φ*ρ^(epoch n) + ∑ k ∈ levels n, ρ^k * lower (n-birth k) (2^k)

def kernelF (n : ℕ) : ℝ := ρ^n * (J n 0 : ℝ)

theorem kernelF_sum {n : ℕ} (hn : 12 ≤ n) :
    kernelF n = ∑ k ∈ levels n, ρ^k * tip (n-birth k) (2^k) := by
  rw [kernelF,J_eq,Nat.cast_sum,mul_sum]
  exact sum_congr rfl fun _ hk => chunk_tilt (born_le hn hk)

theorem kernelF_nn (n : ℕ) : 0 ≤ kernelF n :=
  mul_nonneg (pow_nonneg rho_pos.le _) (Nat.cast_nonneg _)

theorem tilted_fives {n : ℕ} (hn : 14 ≤ n) :
    |ρ^n * (countAt 5 n : ℝ) - kernelF n| ≤ 1700 * (n : ℝ)^5 * ρ^n := by
  have he : |(countAt 5 n : ℝ) - J n 0| ≤ 1700 * (n : ℝ)^5 := by
    have := five_error hn
    unfold main5 at this
    exact_mod_cast this
  rw [kernelF, ←mul_sub, abs_mul, abs_of_pos (pow_pos rho_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right he (pow_nonneg rho_pos.le _)

theorem tilt_pow {n i t : ℕ} (he : t+i = n) : ρ^n * φ^i = ρ^t := by
  rw [←he,pow_add,mul_assoc,cancel_rho,mul_one]

theorem tilt_fib {n k : ℕ} (hk : birth k ≤ n) :
    |ρ^n * (fibPart n k : ℝ) - (ρ^k * lower (n-birth k) (2^k))/√5| ≤
      ρ^n * (chunk n 1 k : ℝ) := by
  rw [fibPart,lower,chunk,parts,show (2:ℕ)^k+2-1=2^k+1 by exact Nat.add_sub_cancel (2^k+1) 1,
    Nat.cast_sum,Nat.cast_sum,mul_sum,mul_sum,mul_sum,sum_over,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu => ?_)
  have h := mem_range.mp hu
  have hp : ρ^n * φ^(2^k+3-u) = ρ^k * ρ^(n-birth k+u) := by
    rw [←pow_add]
    apply tilt_pow
    unfold birth at *
    omega
  let t := 2^k+3-u
  let a : ℝ := (n-birth k).choose u
  have ha : 0 ≤ a := Nat.cast_nonneg _
  rw [mass,Nat.cast_mul,← mul_assoc (ρ^k), ←hp]
  change |ρ^n * ((Nat.fib t : ℝ) * a) - ρ^n * φ^t * a / √5| ≤ ρ^n*a
  rw [show ρ^n * ((Nat.fib t : ℝ) * a) - ρ^n * φ^t * a / √5 =
      ρ^n * a * ((Nat.fib t : ℝ) - φ^t / √5) by ring,abs_mul,
      abs_of_nonneg (mul_nonneg (pow_nonneg rho_pos.le _) ha)]
  exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg rho_pos.le _) ha) (fib_approx t)

theorem tilt_spine {n : ℕ} (hn : 12 ≤ n) :
    |ρ^n * (Nat.fib (spine n + 1) : ℝ) - φ*ρ^(epoch n)/√5| ≤ ρ^n := by
  have h := tilt_pow (n:=n) (t:=epoch n) (i:=spine n) (by
    unfold epoch; have := spine_le hn; omega)
  rw [show φ*ρ^(epoch n) = ρ^n * φ^(spine n+1) by
        rw [pow_succ,←mul_assoc,h,mul_comm],
    mul_div_assoc,←mul_sub,abs_mul,abs_of_pos (pow_pos rho_pos n)]
  exact mul_le_of_le_one_right (pow_nonneg rho_pos.le _) (fib_approx _)

theorem tilt_weight {n : ℕ} (hn : 12 ≤ n) :
    |ρ^n * (weight n 0 + (J n 1 : ℝ)) -
        (∑ k ∈ levels n, ρ^k * lower (n-birth k) (2^k))/√5| ≤ ρ^n * (J n 1 : ℝ) := by
  rw [←Nat.cast_add,weight_reordered hn,Nat.cast_sum,mul_sum,sum_over,
      ←sum_sub_distrib,J_eq,Nat.cast_sum,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => tilt_fib (born_le hn hk))

theorem tilt_tail {n : ℕ} (hn : 12 ≤ n) :
    |ρ^n * (tailLength n 0 : ℝ) - kernelL n / √5| ≤ ρ^n + 2 * kernelF n := by
  have hw := tilt_weight hn
  have hs := tilt_spine hn
  have hu : ρ^n * (J n 1 : ℝ) ≤ kernelF n :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (J_mono n (by decide : 0 ≤ 1)))
      (pow_nonneg rho_pos.le _)
  have hz : 0 ≤ ρ^n * (J n 1 : ℝ) :=
    mul_nonneg (pow_nonneg rho_pos.le _) (Nat.cast_nonneg _)
  rw [tailLength,Nat.sub_zero,Nat.cast_add,kernelL,add_div]
  rw [abs_le] at hw hs ⊢
  constructor <;> linarith

theorem tilted_length {n : ℕ} (hn : 14 ≤ n) :
    |ρ^n * (L n : ℝ) - 2 / √5 * kernelL n| ≤
      4 * kernelF n + 25002 * (n : ℝ)^4 * ρ^n := by
  have h : |(L n : ℝ) - 2*(tailLength n 0 : ℝ)| ≤ 25000*(n : ℝ)^4 := by
    exact_mod_cast length_error hn
  have hp := mul_le_mul_of_nonneg_right h (pow_nonneg rho_pos.le n)
  rw [←abs_of_nonneg (pow_nonneg rho_pos.le n),←abs_mul,
      abs_of_nonneg (pow_nonneg rho_pos.le n)] at hp
  have h₁ := tilt_tail (n:=n) (by omega)
  have h₂ := mul_le_mul_of_nonneg_right (one_le_pow₀
    (show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)) (n:=4)) (pow_nonneg rho_pos.le n)
  rw [show 2 / √5 * kernelL n = 2 * (kernelL n / √5) by ring]
  rw [abs_le] at hp h₁ ⊢
  constructor <;> linarith

end RunAppend
