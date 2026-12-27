module

public import Paper.Partial

@[expose] public section

/-! A truncated Pascal row has an exact second-moment identity.
This controls ratios through the central cutoff without a case-by-case
limit of backward series. -/

open Real Finset
noncomputable section
namespace RunAppend

def partialB (b J : ℕ) : ℝ := parts b (J+1)
def moment (b J : ℕ) : ℝ := ∑ i ∈ range (J+1), (i:ℝ)*(b.choose i:ℝ)
def moment2 (b J : ℕ) : ℝ := ∑ i ∈ range (J+1), (i:ℝ)^2*(b.choose i:ℝ)
def average (b J : ℕ) := moment b J / partialB b J

theorem partial_pos (b J : ℕ) : 0 < partialB b J := Nat.cast_pos.mpr (parts_pos _ _)

theorem partial_sum (b J : ℕ) :
    partialB b J = ∑ i ∈ range (J+1), (b.choose i:ℝ) := by rw [partialB,parts,Nat.cast_sum]

theorem partial_step (b J : ℕ) :
    partialB (b+1) J = partialB b J + (parts b J:ℝ) := by
  simp only [partialB,parts_succ,Nat.add_sub_cancel,Nat.cast_add]

theorem moment_step (b J : ℕ) : moment (b+1) J = ((b:ℝ)+1)*(parts b J:ℝ) := by
  rw [moment,sum_range_succ',Nat.cast_zero,zero_mul,add_zero,parts,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_comm]
  exact_mod_cast (Nat.add_one_mul_choose_eq b i).symm

theorem bin_move (b i : ℕ) :
    ((i:ℝ)+1)*(b.choose (i+1):ℝ) = ((b:ℝ)-i)*(b.choose i:ℝ) := by
  by_cases h : i ≤ b
  · rw [←Nat.cast_sub h,mul_comm,mul_comm (↑(b-i:ℕ):ℝ)]
    exact_mod_cast Nat.choose_succ_right_eq b i
  · simp [Nat.choose_eq_zero_of_lt (by omega : b < i),Nat.choose_eq_zero_of_lt (by omega : b < i+1)]

theorem first_identity (b J : ℕ) :
    (b:ℝ)*partialB b J - 2*moment b J = ((b:ℝ)-J)*(b.choose J:ℝ) := by
  induction J with
  | zero => simp [partial_sum,moment]
  | succ J ih =>
    have hp : partialB b (J+1) = partialB b J + b.choose (J+1) := by
      rw [partial_sum,sum_range_succ,←partial_sum]
    have hv : moment b (J+1) = moment b J + (↑(J+1:ℕ):ℝ)*(b.choose (J+1):ℝ) := sum_range_succ _ _
    rw [hp,hv,Nat.cast_succ]
    linear_combination ih - bin_move b J

theorem moment_identity (b J : ℕ) :
    (b:ℝ)*J*partialB b J - (b+2*J+1:ℝ)*moment b J + 2*moment2 b J = 0 := by
  induction J with
  | zero => simp [moment,moment2]
  | succ J ih =>
    have hp : partialB b (J+1) = partialB b J + b.choose (J+1) := by
      rw [partial_sum,sum_range_succ,←partial_sum]
    have hv : moment b (J+1) = moment b J + (↑(J+1:ℕ):ℝ)*(b.choose (J+1):ℝ) := sum_range_succ _ _
    have hw : moment2 b (J+1) = moment2 b J + (↑(J+1:ℕ):ℝ)^2*(b.choose (J+1):ℝ) :=
      sum_range_succ _ _
    rw [hp,hv,hw,Nat.cast_succ]
    linear_combination ih + first_identity b J - bin_move b J

theorem mean_identity (b J : ℕ) : average b J * partialB b J = moment b J :=
  div_mul_cancel₀ _ (partial_pos _ _).ne'

theorem mean_bounds (b J : ℕ) :
    0 ≤ average b J ∧ average b J ≤ J ∧ average b J ≤ (b:ℝ)/2 := by
  have hp := partial_pos b J
  have hx : 0 ≤ ((b:ℝ)-J)*(b.choose J:ℝ) := by
    rcases le_or_gt J b with h|h
    · exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)) (by positivity)
    · simp [Nat.choose_eq_zero_of_lt h]
  unfold average
  refine ⟨div_nonneg (sum_nonneg fun i _ => by positivity) hp.le,?_,?_⟩
  · rw [div_le_iff₀ hp,partial_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    have : i ≤ J := Nat.le_of_lt_succ (mem_range.mp hi)
    gcongr
  · rw [div_le_iff₀ hp]
    linarith [first_identity b J]

theorem mean_variance (b J : ℕ) : (average b J)^2*partialB b J ≤ moment2 b J := by
  have h (x : ℝ) :
      0 ≤ moment2 b J - 2*x*moment b J + x^2*partialB b J := by
    rw [moment2,moment,partial_sum,mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_nonneg
    intro i _
    have he := mul_nonneg (sq_nonneg ((i:ℝ)-x)) (show 0 ≤ (b.choose i:ℝ) by positivity)
    linarith
  specialize h (average b J)
  rw [←mean_identity b J] at h
  linarith

theorem mean_product (b J : ℕ) :
    ((b:ℝ)-2*average b J)*(J-average b J) ≤ average b J := by
  apply le_of_mul_le_mul_right _ (partial_pos b J)
  have h := moment_identity b J
  rw [←mean_identity b J] at h
  linarith [mean_variance b J]

theorem mean_distance (b J : ℕ) :
    |average b J - min (J:ℝ) (b/2:ℝ)| ≤ √(b:ℝ)/2 := by
  obtain ⟨_,h₁,h₂⟩ := mean_bounds b J
  have h₃ := mean_product b J
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (le_min h₁ h₂))]
  rcases le_total (J:ℝ) (b/2:ℝ) with hl|hl
  · rw [min_eq_left hl]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h₁),
      sqrt_nonneg (b:ℝ),sq_sqrt (show (0:ℝ) ≤ b by positivity)]
  · rw [min_eq_right hl]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h₂),
      sqrt_nonneg (b:ℝ),sq_sqrt (show (0:ℝ) ≤ b by positivity)]

theorem mean_fraction {b : ℕ} (hb : 0 < b) (J : ℕ) :
    |average b J / b - min ((J:ℝ)/b) (1/2)| ≤ 1/√(b:ℝ) := by
  have hp : (0:ℝ) < b := by positivity
  have he : min ((J:ℝ)/b) (1/2) = min (J:ℝ) (b/2:ℝ) / b := by
    rw [← min_div_div_right hp.le]
    have h : (b:ℝ)/2/b = 1/2 := by field_simp
    rw [h]
  rw [he,←sub_div,abs_div,abs_of_pos hp]
  refine (div_le_div_of_nonneg_right (mean_distance b J) hp.le).trans ?_
  rw [div_le_div_iff₀ hp (by positivity)]
  nlinarith [sq_sqrt hp.le]

theorem backwards {b : ℕ} (hb : 0 < b) (J : ℕ) :
    partialB (b-1) J / partialB b J = 1 - average b J / b := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have hp := partial_pos (a+1) J
  rw [average, Nat.succ_sub_one, moment_step,Nat.cast_succ]
  field_simp
  rw [partial_step]
  ring

theorem last_fraction {b J : ℕ} (hb : J < b) :
    (b.choose J:ℝ)/partialB b J =
      (1 - 2*(average b J / b)) / (1- (J:ℝ)/b) := by
  have h : (J:ℝ) < b := by exact_mod_cast hb
  have hp : (0:ℝ) < b := by linarith [Nat.cast_nonneg (α:=ℝ) J]
  have hu : 0 < 1-(J:ℝ)/b := sub_pos.mpr ((div_lt_one hp).mpr h)
  have he := partial_pos b J
  have hw := first_identity b J
  rw [div_eq_div_iff he.ne' hu.ne']
  unfold average
  field_simp
  linarith

end RunAppend
