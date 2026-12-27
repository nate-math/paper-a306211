module

public import Paper.Scale
public import Paper.Cumulative

@[expose] public section

/-! Uniform profiles for the two statistics of the actual words. -/

open Real
open scoped goldenRatio
noncomputable section
namespace RunAppend

def F (n : ℕ) : ℝ := countAt 5 n
def lengthR (n : ℕ) : ℝ := L n
def peak (n k : ℕ) := Y (n-birth k) (2^k)
def shape (x : ℝ) := 2 / √5 * (τ - Φ x)
def scaledF (n k : ℕ) := φ^k * (ρ^n * F n)
def scaledL (n k : ℕ) := φ^k * (ρ^n * lengthR n)

theorem F_nn (n : ℕ) : 0 ≤ F n := by
  unfold F countAt cnt
  positivity

theorem L_nn (n : ℕ) : 0 ≤ lengthR n := Nat.cast_nonneg _

theorem peak_formula {n k : ℕ} (h : Active n k) :
    peak n k = ((n:ℝ)-c*2^k-k-3)/(σ*√((2:ℝ)^k)) := by
  rw [peak,Y,Nat.cast_sub h.time.1,birth,c]
  push_cast
  ring

theorem headroom (m : ℕ) : (m:ℝ)^7 * 0.97^m ≤ 400^7 := by
  have h (i : ℕ) : (i:ℝ)*0.997^i ≤ 400 := by
    induction i with
    | zero => norm_num
    | succ i ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith [show (0.997:ℝ)^i ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num)]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (h m) 7)
  rw [mul_pow,←pow_mul,mul_comm m, pow_mul]
  gcongr; norm_num

def padC : ℝ := 6^5 * 400^7

theorem Active.pad {n k : ℕ} (h : Active n k) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    φ^k*(A*(n:ℝ)^5*ρ^n+B*n*0.97^(2^k)) ≤ (A+B)*padC/(2:ℝ)^k := by
  let m := 2^k
  have hn := h.2
  have hx : (n:ℝ) ≤ 6*(m:ℝ) := by exact_mod_cast (by unfold m; omega : n ≤ 6*m)
  have hy : (m:ℝ) = 2^k := by unfold m; push_cast; rfl
  have hp : 0 < (m:ℝ) := by rw [hy]; positivity
  have h₁ : φ^k ≤ (m:ℝ) := by
    rw [hy]; exact pow_le_pow_left₀ goldenRatio_pos.le goldenRatio_lt_two.le _
  have h₂ : ρ^n ≤ 0.97^m := by
    refine (pow_le_pow_left₀ rho_pos.le (by linarith [rho_bounds.2] : ρ ≤ 0.97) n).trans ?_
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold m; omega)
  have h₃ : (n:ℝ) ≤ (6*(m:ℝ))^5 := hx.trans (le_self_pow₀
    (le_trans (by exact_mod_cast (show 1 ≤ n by have := h.big; omega)) hx) (by decide))
  have hρ := rho_pos
  rw [←hy]
  apply (le_div_iff₀ hp).mpr
  calc
    _ ≤ (m:ℝ)*(A*(6*(m:ℝ))^5*0.97^m+B*(6*(m:ℝ))^5*0.97^m)*(m:ℝ) := by gcongr
    _ = (A+B)*6^5 * ((m:ℝ)^7 * 0.97^m) := by ring
    _ ≤ (A+B)*6^5*400^7 := mul_le_mul_of_nonneg_left (headroom m) (by positivity)
    _ = _ := by unfold padC; ring

theorem F_approx_tip {n k : ℕ} (h : Active n k) :
    |scaledF n k - tip (n-birth k) (2^k)| ≤ 1701*padC/(2:ℝ)^k := by
  have he := abs_sub_le (ρ^n * (countAt 5 n:ℝ)) (kernelF n) (ρ^k * tip (n-birth k) (2^k))
  have hh := he.trans (add_le_add (tilted_fives h.big) (F_scale h))
  have hu := (mul_le_mul_of_nonneg_left hh (pow_nonneg goldenRatio_pos.le k)).trans
    (by simpa only [one_mul,show (1700:ℝ)+1=1701 by norm_num] using
      h.pad (A:=1700) (B:=1) (by norm_num) (by norm_num))
  rwa [←abs_of_pos (pow_pos goldenRatio_pos k),←abs_mul,mul_sub,
      mul_left_comm (φ^k) (ρ^k), ← mul_assoc (ρ^k),cancel_rho,one_mul] at hu

def profileFConst := 1701*padC + tipC

theorem profileFConst_pos : 0 < profileFConst := by
  have := tipC_pos; unfold profileFConst padC; positivity

theorem active_tip {n k : ℕ} (h : Active n k) :
    |√((2:ℝ)^k)*tip (n-birth k) (2^k) - gaussian (peak n k)| ≤ tipC / √((2:ℝ)^k) := by
  have := h.size
  have := h.time
  have he := tip_approx (b:=n-birth k) (m:=2^k) (by positivity) (by omega) (by omega)
  push_cast at he
  exact he

/-- The error here is absolute, including between peaks. -/
theorem fives_profile {n k : ℕ} (h : Active n k) :
    |√((2:ℝ)^k)*scaledF n k - gaussian (peak n k)| ≤ profileFConst / √((2:ℝ)^k) := by
  refine (abs_sub_le _ (√((2:ℝ)^k)*tip (n-birth k) (2^k)) _).trans ?_
  rw [profileFConst,add_div,←mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  refine add_le_add ((mul_le_mul_of_nonneg_left (F_approx_tip h) (sqrt_nonneg _)).trans ?_)
    (active_tip h)
  rw [le_div_iff₀ (by positivity : 0 < √((2:ℝ)^k)),mul_right_comm,←sq,sq_sqrt (by positivity)]
  exact (mul_div_cancel₀ _ (by positivity)).le

theorem factor_bounds : 0.8 ≤ 2/√5 ∧ 2/√5 ≤ 1 := by
  have hs : 0 < √(5:ℝ) := by positivity
  constructor
  · rw [le_div_iff₀ hs]; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  · rw [div_le_one hs]; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

theorem shape_bounds (x : ℝ) : 1 ≤ shape x ∧ shape x ≤ 3 := by
  have h := Φ_bounds x
  unfold shape
  constructor
  · nlinarith [factor_bounds.1,tau_bounds.1]
  · nlinarith [factor_bounds.2,tau_bounds.1,tau_bounds.2]

theorem padC_pos : 0 < padC := by unfold padC; positivity

theorem kernelF_cap {n k : ℕ} (h : Active n k) :
    φ^k * kernelF n ≤ (padC+tipC+2)/√((2:ℝ)^k) := by
  have hc : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hs := Real.one_le_sqrt.mpr hc
  have hu := (abs_le.mp (F_scale h)).2
  have ht := (abs_le.mp (active_tip h)).2
  have hv := mul_le_mul_of_nonneg_left hu (pow_nonneg goldenRatio_pos.le k)
  rw [mul_sub, mul_left_comm (φ^k) (ρ^k), ← mul_assoc (ρ^k),cancel_rho,one_mul] at hv
  have h₁ : φ^k*((n:ℝ)*0.97^(2^k)) ≤ padC/(2:ℝ)^k := by
    simpa using h.pad (A:=0) (B:=1) le_rfl (by norm_num)
  have h₂ : padC/(2:ℝ)^k ≤ padC/√((2:ℝ)^k) :=
    div_le_div_of_nonneg_left padC_pos.le (by positivity) (by
      nlinarith [sq_sqrt (show 0 ≤ (2:ℝ)^k by positivity)])
  have h₃ := (div_le_self tipC_pos.le hs)
  have h₄ := (gaussian_bounds (peak n k)).1
  have hx : tip (n-birth k) (2^k) ≤ (tipC+2)/√((2:ℝ)^k) := by
    rw [le_div_iff₀' (by positivity : 0 < √((2:ℝ)^k))]
    linarith
  rw [add_assoc,add_div]
  linarith

def profileLConst := 4*(padC+tipC+2) + 25003*padC + cdfC

theorem profileLConst_pos : 0 < profileLConst := by
  have := cdfC_pos; have := tipC_pos; have := padC_pos
  unfold profileLConst; positivity

theorem length_first {n k : ℕ} (h : Active n k) :
    |scaledL n k - 2/√5 * (φ + lower (n-birth k) (2^k))| ≤
       4*(φ^k*kernelF n)+25003*padC/(2:ℝ)^k := by
  have ha := L_scale h
  have hb := tilted_length h.big
  let B := φ + lower (n-birth k) (2^k)
  have ht : |2/√5 * kernelL n - 2/√5 * (ρ^k*B)| ≤ (n:ℝ)*0.97^(2^k) := by
    rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2/√5)]
    exact (mul_le_of_le_one_left (abs_nonneg _) factor_bounds.2).trans ha
  have hu := (abs_sub_le _ _ _).trans (add_le_add hb ht)
  have hv := mul_le_mul_of_nonneg_left hu (pow_nonneg goldenRatio_pos.le k)
  rw [←abs_of_pos (pow_pos goldenRatio_pos k),←abs_mul,mul_sub,
      mul_left_comm (φ^k) (2/√5),mul_left_comm (φ^k) (ρ^k),
      ←mul_assoc (ρ^k), cancel_rho,one_mul] at hv
  rw [abs_of_pos (pow_pos goldenRatio_pos k)] at hv
  refine hv.trans ?_
  have hx := h.pad (A:=25002) (B:=1) (by norm_num) (by norm_num)
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by have := h.big; omega)
  have hw := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by decide : 4 ≤ 5))
      (pow_nonneg rho_pos.le n)) (pow_nonneg goldenRatio_pos.le k)
  linarith

/-- A uniform O(m⁻¹ᐟ²) error for the scaled length. -/
theorem length_profile {n k : ℕ} (h : Active n k) :
    |scaledL n k - shape (peak n k)| ≤ profileLConst/√((2:ℝ)^k) := by
  have he := cdf_approx (m:=2^k) (b:=n-birth k) (by positivity)
    (by have := h.time; omega)
  push_cast at he
  have hx : |2/√5 * (φ + lower (n-birth k) (2^k)) - shape (peak n k)| ≤
      cdfC/√((2:ℝ)^k) := by
    rw [shape,peak,tau_eq,←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2/√5)]
    refine (mul_le_of_le_one_left (abs_nonneg _) factor_bounds.2).trans ?_
    convert he using 2
    ring
  refine (abs_sub_le _ _ _).trans ((add_le_add (length_first h) hx).trans ?_)
  have h₁ : √((2:ℝ)^k) ≤ (2:ℝ)^k := by
    have h₂ : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
    nlinarith [sq_sqrt (show 0 ≤ (2:ℝ)^k by positivity)]
  have h₃ := div_le_div_of_nonneg_left padC_pos.le (by positivity) h₁
  unfold profileLConst
  have hu := kernelF_cap h
  rw [add_div (4*_+_) cdfC, add_div (4*_),(mul_div_assoc 4),
      mul_div_assoc 25003,mul_div_assoc 25003]
  linarith

end RunAppend
