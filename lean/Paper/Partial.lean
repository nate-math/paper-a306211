module

public import Paper.Curve
public import Mathlib.Analysis.Real.Pi.Bounds
public import Paper.Tails

@[expose] public section

/-! A scale's contribution, within polynomial factors, even if the
binomial cutoff is close to the middle. -/
open Finset Real
open scoped goldenRatio
noncomputable section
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
