module

public import Paper.Tilt

@[expose] public section

/-! Elementary exponential bounds off the active scale. -/

open Finset Real
open scoped goldenRatio
noncomputable section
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
