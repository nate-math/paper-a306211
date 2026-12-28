module

public import Paper.Gold

@[expose] public section

noncomputable section Tilt

/-! Probability representations with explicit errors for both statistics. -/
open Finset Real
open scoped goldenRatio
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

end Tilt

noncomputable section Tails

/-! Elementary exponential bounds off the active scale. -/

open Finset Real
open scoped goldenRatio
namespace RunAppend

theorem mass_mgf (z : ℝ) {b M : ℕ} (hM : b ≤ M) :
    ∑ u ∈ range (M+1), z^u * mass b u = (z*q + ρ)^b := by
  have he : ∑ u ∈ range (b+1), z^u * mass b u = ∑ u ∈ range (M+1), z^u * mass b u := by
    apply sum_subset (range_mono (by omega : b+1 ≤ M+1))
    intro u _ hu
    have : b < u := by simp at hu; omega
    simp [mass,Nat.choose_eq_zero_of_lt this]
  rw [←he,add_pow]
  refine sum_congr rfl fun u _ => ?_
  rw [mass_bin,mul_pow]
  ring

theorem mass_mgf_pair (z : ℝ) (b m : ℕ) :
    (∑ u ∈ range (m+1), z^u * mass b u) +
    (∑ u ∈ Ico (m+1) (max b m+1), z^u * mass b u) = (z*q + ρ)^b := by
  rw [sum_range_add_sum_Ico _ (by omega : m+1 ≤ max b m+1),mass_mgf _ (le_max_left _ _)]

theorem lower_tilt {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (b m : ℕ) :
    z^m * lower b m ≤ (z*q + ρ)^b := by
  rw [lower,mul_sum,←mass_mgf_pair z b m]
  apply le_add_of_le_of_nonneg
  · apply sum_le_sum
    intro u hu
    have := mem_range.mp hu
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hz hz' (by omega : u ≤ m)) (mass_nn _ _)
  · exact sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hz _) (mass_nn _ _)

theorem upper_tilt {z : ℝ} (hz : 1 ≤ z) (b m : ℕ) :
    z^m * (1-lower b m) ≤ (z*q + ρ)^b := by
  have hf := mass_mgf_pair 1 b m
  simp only [one_pow,one_mul,q_rho] at hf
  have h : 1-lower b m = ∑ u ∈ Ico (m+1) (max b m+1), mass b u := by
    unfold lower; linarith
  rw [h,mul_sum,←mass_mgf_pair z b m]
  apply le_add_of_nonneg_of_le
  · exact sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (by linarith : 0 ≤ z) _) (mass_nn _ _)
  · apply sum_le_sum
    intro u hu
    have := (mem_Ico.mp hu).1
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz (by omega : m ≤ u)) (mass_nn _ _)

theorem lower_early {b m : ℕ} (h : 4*m ≤ b) :
    lower b m ≤ (0.97:ℝ)^b := by
  have he := lower_tilt (z:=0.5) (by norm_num) (by norm_num) b m
  have h₁ : (0.5:ℝ)*q+ρ ≤ 0.81 := by linarith [q_rho,rho_bounds.2]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 0.5^m)
  refine he.trans ((pow_le_pow_left₀ (by linarith [q_pos,rho_pos]) h₁ b).trans ?_)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,pow_add (0.97:ℝ),pow_mul,pow_mul (0.97:ℝ),←mul_assoc,←mul_pow]
  gcongr <;> norm_num

theorem upper_late {b m : ℕ} (h : b ≤ 2*m) :
    1 - lower b m ≤ (0.97:ℝ)^m := by
  have he := upper_tilt (z:=2) (by norm_num) b m
  have h₁ : 2*q+ρ ≤ 1.383 := by linarith [q_rho,q_bounds.2]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^m)
  refine he.trans ((pow_le_pow_left₀ (by linarith [q_pos,rho_pos]) h₁ b).trans ?_)
  rw [←mul_pow]
  refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1.383) h).trans ?_
  rw [pow_mul]
  gcongr; norm_num

theorem parts_le (b m : ℕ) : parts b m ≤ 2^b := by
  rw [←Nat.sum_range_choose]
  rcases le_total m (b+1) with h|h
  · exact parts_mono b h
  · apply le_of_eq; symm
    apply sum_subset (range_mono h)
    intro u _ hu
    exact Nat.choose_eq_zero_of_lt (by simp at hu; omega)

theorem tip_le_lower (b m : ℕ) : tip b m ≤ lower b (m+1) := by
  rw [tip_expand, lower]
  apply sum_le_sum
  intro u _
  exact mul_le_of_le_one_left (mass_nn _ _) (pow_le_one₀ rho_pos.le rho_lt.le)

theorem tip_early {b m : ℕ} (h : 4*(m+1) ≤ b) : tip b m ≤ (0.97:ℝ)^b :=
  (tip_le_lower b m).trans (lower_early h)

theorem tip_late {b m : ℕ} (h : b ≤ 2*m) : tip b m ≤ (0.97:ℝ)^m := by
  have hp := rho_pos
  have ha : (parts b (m+2) : ℝ) ≤ 2^b := by exact_mod_cast parts_le b (m+2)
  rw [tip]
  refine (mul_le_mul_of_nonneg_left ha (pow_nonneg hp.le _)).trans ?_
  calc
    _ = (2*ρ)^b * ρ^m * ρ^3 := by rw [pow_add,pow_add,mul_pow]; ring
    _ ≤ (2*ρ)^(2*m) * ρ^m * 1 := by
      gcongr
      · linarith [rho_bounds.1]
      · exact pow_le_one₀ hp.le rho_lt.le
    _ ≤ (0.97:ℝ)^m := by
      rw [mul_one,pow_mul,←mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      calc
        _ ≤ (2*0.619:ℝ)^2 * 0.619 := by gcongr <;> exact rho_bounds.2.le
        _ ≤ _ := by norm_num

end RunAppend

end Tails

noncomputable section Scale

/-! One active scale in a slightly overlapping system of dyadic windows.
The overlap permits bounded shifts in the generation index. -/

open Finset Real
open scoped goldenRatio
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

end Scale
