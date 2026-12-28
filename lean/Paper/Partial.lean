module

public import Paper.Curve
public import Paper.Tails
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section Partial

/-! A scale's contribution, within polynomial factors, even if the
binomial cutoff is close to the middle. -/
open Finset Real
open scoped goldenRatio
namespace RunAppend

theorem parts_pos (b m : ℕ) : 0 < parts b (m+1) := by
  have hp : parts b 1 ≤ parts b (m+1) := parts_mono b (by omega)
  rw [parts,sum_range_one,Nat.choose_zero_right] at hp
  exact hp

theorem parts_top (b m : ℕ) : b.choose m ≤ parts b (m+1) := by
  rw [parts,sum_range_succ]
  omega

theorem parts_mono_b (m : ℕ) : Monotone (fun b => parts b m) := by
  intro i j h
  exact sum_le_sum fun _ _ => Nat.choose_le_choose _ h

theorem parts_twice (b m : ℕ) : parts (b+1) m ≤ 2*parts b m := by
  rw [parts_succ]
  have := parts_mono b (by omega : m-1 ≤ m)
  omega

theorem parts_iterate (b m r : ℕ) : parts (b+r) m ≤ 2^r * parts b m := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [←Nat.add_assoc,pow_succ,mul_right_comm]
    exact (parts_twice _ _).trans (by rw [mul_comm 2]; gcongr)

theorem parts_increment (b m : ℕ) :
    parts b (m+2) ≤ (b+1)*parts b (m+1) := by
  have h : b.choose (m+1) ≤ b*parts b (m+1) := by
    calc
      _ ≤ b.choose (m+1)*(m+1) := Nat.le_mul_of_pos_right _ (by omega)
      _ = b.choose m * (b-m) := Nat.choose_succ_right_eq b m
      _ ≤ _ := by rw [mul_comm b]; exact Nat.mul_le_mul (parts_top _ _) (by omega)
  rw [add_mul,one_mul]
  have he : parts b (m+2) = parts b (m+1) + b.choose (m+1) := sum_range_succ _ _
  omega

theorem choose_rising {b i j : ℕ} (h : i ≤ j) (hj : 2*j ≤ b) :
    b.choose i ≤ b.choose j := by
  induction h with
  | refl => exact le_rfl
  | @step j h ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem parts_first {b m : ℕ} (h : 2*m ≤ b) :
    parts b (m+1) ≤ (m+1)*b.choose m := by
  calc
    _ ≤ ∑ _i ∈ range (m+1), b.choose m :=
      sum_le_sum fun _ hi => choose_rising (Nat.le_of_lt_succ (mem_range.mp hi)) h
    _ = _ := by simp

theorem parts_middle {b m : ℕ} (h : b ≤ 2*m) :
    2^b ≤ (b+1)*parts b (m+1) := by
  rw [←Nat.sum_range_choose]
  calc
    _ ≤ ∑ _i ∈ range (b+1), parts b (m+1) := by
      apply sum_le_sum
      intro i _
      exact (Nat.choose_le_middle i b).trans ((parts_top b (b/2)).trans
        (parts_mono _ (by omega)))
    _ = _ := by simp

def binPad := exp (2+log (2*π))

theorem binPad_ge : 1 ≤ binPad :=
  Real.one_le_exp_iff.mpr (by linarith [log_nonneg (show 1 ≤ 2*π by linarith [pi_gt_three])])

theorem pref_bounds {t : ℝ} (h : 2 ≤ t) :
    -log (2*π) ≤ prefactor t ∧ prefactor t ≤ 0 := by
  have hp : 0 < t-1 := by linarith
  have hl := log_le_log hp (by linarith : t-1 ≤ t)
  have hu := log_le_log (by linarith : 0 < t)
    (show t ≤ 2*π*(t-1) by nlinarith [pi_gt_three])
  rw [log_mul (by positivity) hp.ne'] at hu
  rw [prefactor]
  constructor <;> linarith [log_nonneg (show 1 ≤ 2*π by linarith [pi_gt_three])]

theorem choose_compare {m b : ℕ} (hm : 0 < m) (h : 2*m ≤ b) :
    (b.choose m:ℝ) ≤ binPad * exp (m * entropy ((b:ℝ)/m)) ∧
    exp (m * entropy ((b:ℝ)/m)) ≤ binPad * m * (b.choose m:ℝ) := by
  have hp : 0 < (b.choose m:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : m ≤ b)
  have hx : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hz := abs_le.mp ((remBin_bound (b:=b) hm (by omega)).trans
    ((div_le_one (by positivity : 0 < (m:ℝ))).mpr hx))
  have hh := pref_bounds ((le_div_iff₀ (by positivity : 0 < (m:ℝ))).mpr
    (by exact_mod_cast h : 2*(m:ℝ) ≤ b))
  have hu := log_nonneg (show 1 ≤ 2*π by linarith [pi_gt_three])
  have hl := log_nonneg hx
  unfold binPad
  constructor
  · rw [← exp_add,←log_le_iff_le_exp hp,choose_log hm (by omega)]
    linarith
  · rw [←le_log_iff_exp_le (by positivity),log_mul (by positivity) hp.ne',
      log_mul (by positivity) (by positivity),log_exp,choose_log hm (by omega)]
    linarith

def expo (n k : ℕ) := (n:ℝ)*G ((n:ℝ)/2^k)
def scaleB (n k : ℕ) : ℝ := chunk n 0 k
def slackB (n : ℕ) := (8 * binPad) * ((n:ℝ)+1)^2

theorem exp_high {m n : ℕ} (hm : 0 < m) (hn : 3*m ≤ n) :
    (n:ℝ)*G ((n:ℝ)/m) =
      (m:ℝ)*entropy ((↑(n-m:ℕ):ℝ)/m) := by
  have he : 3 ≤ (n:ℝ)/m := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hn)
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [G_high he,Ecurve,Nat.cast_sub (by omega),sub_div,div_self (by positivity : (m:ℝ) ≠ 0)]
  field_simp

theorem exp_low {m n : ℕ} (hm : 0 < m) (hn : m ≤ n) (hu : n ≤ 3*m) :
    exp ((n:ℝ)*G ((n:ℝ)/m)) = 2^(n-m) := by
  have he : (n:ℝ)/m ≤ 3 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hu)
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [G_low he,show (n:ℝ) * (((n:ℝ)/m-1)*log 2/((n:ℝ)/m)) = (↑(n-m:ℕ):ℝ)*log 2 by
       rw [Nat.cast_sub hn]; field_simp,
       exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]

theorem parts_cost {m n : ℕ} (hm : 0 < m) (hn : m ≤ n) :
    let B : ℝ := parts (n-m) (m+1)
    let P := exp ((n:ℝ)*G ((n:ℝ)/m))
    B ≤ binPad * (n+1) * P ∧ P ≤ binPad * (n+1) * B := by
  have hh : 0 ≤ binPad := zero_le_one.trans binPad_ge
  have hu : 1 ≤ binPad * ((n:ℝ)+1) := one_le_mul_of_one_le_of_one_le binPad_ge (by simp)
  dsimp only
  rcases le_total n (3*m) with h|h
  · rw [exp_low hm hn h]
    constructor
    · exact le_trans (by exact_mod_cast parts_le (n-m) (m+1) :
        (parts (n-m) (m+1):ℝ) ≤ 2^(n-m))
        (le_mul_of_one_le_left (by positivity) hu)
    · have hx : (2:ℝ)^(n-m) ≤ (↑(n-m+1:ℕ):ℝ) * (parts (n-m) (m+1):ℝ) := by
        exact_mod_cast parts_middle (b:=n-m) (m:=m) (by omega)
      refine hx.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact (show (↑(n-m+1:ℕ):ℝ) ≤ (n:ℝ)+1 by exact_mod_cast (by omega : n-m+1 ≤ n+1)).trans
        (le_mul_of_one_le_left (by positivity) binPad_ge)
  · rw [exp_high hm h]
    have hl : 2*m ≤ n-m := by omega
    obtain ⟨h₁,h₂⟩ := choose_compare hm hl
    constructor
    · have hx : (parts (n-m) (m+1):ℝ) ≤ ((m:ℝ)+1) * ((n-m).choose m:ℝ) := by
        exact_mod_cast parts_first hl
      refine hx.trans ?_
      rw [mul_comm binPad, mul_assoc]
      exact mul_le_mul (by exact_mod_cast (by omega : m+1 ≤ n+1)) h₁ (by positivity) (by positivity)
    · exact h₂.trans (mul_le_mul (mul_le_mul_of_nonneg_left
        (by exact_mod_cast (by omega : m ≤ n+1)) hh)
        (Nat.cast_le.mpr (parts_top _ _)) (by positivity) (by positivity))

theorem scaleB_pos (n k : ℕ) : 0 < scaleB n k := by
  unfold scaleB chunk
  rw [Nat.sub_zero]
  exact Nat.cast_pos.mpr (parts_pos _ _)

theorem slackB_ge (n : ℕ) : 1 ≤ slackB n := by
  unfold slackB
  exact one_le_mul_of_one_le_of_one_le (by linarith [binPad_ge])
    (one_le_pow₀ (by simp))

theorem scaleB_cost {n k : ℕ} (hk : birth k ≤ n) :
    scaleB n k ≤ slackB n * exp (expo n k) ∧
    exp (expo n k) ≤ slackB n * scaleB n k := by
  have hm : 0 < 2^k := Nat.two_pow_pos _
  have hb : 2^k ≤ n := by unfold birth at hk; omega
  have ht : 2^k ≤ n+1 := by omega
  have hp := parts_cost hm hb
  rw [show (↑(2^k:ℕ):ℝ)=(2:ℝ)^k by push_cast; rfl] at hp
  have hu : chunk n 0 k ≤ (n+1)*parts (n-2^k) (2^k+1) := by
    rw [chunk,Nat.sub_zero]
    apply le_trans (parts_increment _ _)
    exact Nat.mul_le_mul (by omega) (parts_mono_b _ (by unfold birth; omega))
  have hl : parts (n-2^k) (2^k+1) ≤ 8*(n+1)*chunk n 0 k := by
    have he := parts_iterate (n-birth k) (2^k+1) (k+3)
    rw [show n-birth k+(k+3)=n-2^k by unfold birth at *; omega,pow_add,mul_comm _ (2^3)] at he
    refine he.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 8 ht) ?_)
    exact parts_mono _ (by omega)
  have h₁ : scaleB n k ≤ ((n:ℝ)+1)*(parts (n-2^k) (2^k+1):ℝ) := by
    unfold scaleB; exact_mod_cast hu
  have h₂ : (parts (n-2^k) (2^k+1):ℝ) ≤ 8*((n:ℝ)+1)*scaleB n k := by
    unfold scaleB; exact_mod_cast hl
  have hd : 0 ≤ binPad := zero_le_one.trans binPad_ge
  have he := hp.1
  have he' := hp.2
  constructor
  · refine h₁.trans ((mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n:ℝ)+1)).trans ?_)
    unfold slackB expo
    nlinarith only [show (0:ℝ) ≤ binPad*((n:ℝ)+1)^2 * exp (n*G ((n:ℝ)/2^k)) by positivity]
  · refine he'.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity :
      0 ≤ binPad*((n:ℝ)+1))).trans_eq ?_)
    unfold slackB; ring

end RunAppend

end Partial

noncomputable section Moments

/-! A truncated Pascal row has an exact second-moment identity.
This controls ratios through the central cutoff without a case-by-case
limit of backward series. -/

open Real Finset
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

end Moments
