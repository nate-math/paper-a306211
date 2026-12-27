module

public import Paper.Local
public import Paper.Tails

@[expose] public section

/-! A bound on adjacent masses removes the geometric smoothing
in the five-count kernel, uniformly up to order m⁻¹. -/

open Real Finset
open scoped goldenRatio
noncomputable section
namespace RunAppend

theorem mass_moment {b m : ℕ} (hm : 0 < m) (hz : (b:ℝ)/m ∈ Zone) :
    (1+(Y b m)^2) * (√(m:ℝ) * mass b m) ≤ 4 + localC := by
  have h := local_limit hm hz
  have hs : 1 ≤ √(m:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hm)
  have he := (le_mul_of_one_le_left (by positivity :
      0 ≤ (1 + (Y b m)^2) * |√(m:ℝ)*mass b m - gaussian (Y b m)|) hs)
  rw [←mul_assoc] at he
  have hh := (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity : 0 ≤ 1 + (Y b m)^2)).trans
    (he.trans h)
  linarith [(gaussian_bounds (Y b m)).2]

theorem mass_gap_eq {b i : ℕ} (hi : i < b) :
    ((b:ℝ)-i)*(mass b (i+1) - mass b i) =
      ((b:ℝ)-τ*(i+1)+1)*mass b (i+1) := by
  have hu : (b.choose (i+1):ℝ)*((i:ℝ)+1) = (b.choose i:ℝ)*((b:ℝ)-i) := by
    rw [←Nat.cast_sub hi.le]
    exact_mod_cast Nat.choose_succ_right_eq b i
  have hx : ρ*φ = 1 := rho_phi
  rw [mass,mass,tau_eq,←Nat.add_assoc,pow_succ]
  linear_combination ρ^(b+i) * hu + ρ^(b+i) * (b.choose (i+1):ℝ) * (i+1) * hx

theorem mass_gap_zone {b i : ℕ} (hz : (b:ℝ)/(↑(i+1:ℕ):ℝ) ∈ Zone) :
    ((i:ℝ)+1) * |mass b (i+1) - mass b i| ≤ 8 * (4+localC) := by
  let m := i+1
  have hm : 0 < m := Nat.zero_lt_succ _
  obtain ⟨h,_,hl⟩ := zone_nat hm hz
  have he : ((b:ℝ)-i) * (mass b m - mass b i) =
      ((b:ℝ)-τ*m+1)*mass b m := by
    rw [show (m:ℝ) = i+1 by unfold m; push_cast; rfl]
    exact mass_gap_eq (by unfold m at *; omega)
  have hh : (m:ℝ) ≤ 2*((b:ℝ)-i) := by
    unfold m at *
    push_cast
    linarith [show 3*((i:ℝ)+1) ≤ 2*b by exact_mod_cast h]
  have hp : 0 ≤ (b:ℝ)-i := by
    rw [sub_nonneg]
    exact_mod_cast (by unfold m at *; omega : i ≤ b)
  have hy : (b:ℝ)-τ*m = Y b m * (σ*√(m:ℝ)) := by
    rw [Y,div_mul_cancel₀ _ (mul_pos sigma_pos (by positivity)).ne']
  have hs : 1 ≤ √(m:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hm)
  have hu : |(b:ℝ)-τ*m+1| ≤ 4*(1+(Y b m)^2)*√(m:ℝ) := by
    rw [hy]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_mul,abs_of_pos (mul_pos sigma_pos (by positivity))]
    have h₁ : |Y b m| * σ + 1 ≤ 4*(1+(Y b m)^2) := by
      have h₂ := mul_le_mul_of_nonneg_left sigma_bounds.2.le (abs_nonneg (Y b m))
      nlinarith [sq_abs (Y b m),sq_nonneg (|Y b m|-1)]
    nlinarith [mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg (m:ℝ))]
  rw [←Nat.cast_one (R:=ℝ),←Nat.cast_add]
  calc
    _ ≤ 2*(((b:ℝ)-i)*|mass b m-mass b i|) := by rw [←mul_assoc]; gcongr
    _ = 2*(|(b:ℝ)-τ*m+1| *mass b m) := by
      rw [← abs_of_nonneg hp,←abs_mul,he,abs_mul,abs_of_nonneg (mass_nn _ _)]
    _ ≤ 2*(4*(1+(Y b m)^2)*√(m:ℝ)*mass b m) := by
      have := mass_nn b m; gcongr
    _ = 8*((1+(Y b m)^2)*(√(m:ℝ)*mass b m)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mass_moment hm hz) (by norm_num)

theorem small_geom (n : ℕ) : (n:ℝ) * 0.97^n ≤ 40 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    have h : (0.97:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith

def gapC := 100 + 8*localC
theorem gapC_ge : 100 ≤ gapC := by unfold gapC; linarith [localC_pos]

theorem mass_gap {b i : ℕ} (h : 3*(i+1) ≤ 2*b) :
    ((i:ℝ)+1)*|mass b (i+1)-mass b i| ≤ gapC := by
  by_cases h' : b ≤ 6*(i+1)
  · exact (mass_gap_zone (nat_zone (by omega) h h')).trans (by unfold gapC; linarith)
  have h₁ := lower_early (b:=b) (m:=i+1) (by omega)
  have h₂ : |mass b (i+1)-mass b i| ≤ lower b (i+1) := by
    have h₃ : mass b i ≤ lower b i := single_le_sum (f:=mass b)
      (fun _ _ => mass_nn _ _) (mem_range.mpr (by omega))
    rw [lower,sum_range_succ,abs_le]
    unfold lower at h₃
    constructor <;> linarith [mass_nn b i, mass_nn b (i+1)]
  have hi : (i:ℝ)+1 ≤ b := by exact_mod_cast (by omega : i+1 ≤ b)
  exact (mul_le_mul hi (h₂.trans h₁) (abs_nonneg _) (by positivity)).trans
    ((small_geom b).trans (by linarith [gapC_ge]))

def smooth (b m : ℕ) := ρ^(b+m+2) * (parts b (m+1) : ℝ)

theorem smooth_step (b i : ℕ) :
    smooth b (i+1) = ρ*smooth b i + q*mass b (i+1) := by
  unfold smooth parts mass q
  rw [sum_range_succ (n:=i+1),Nat.cast_add,show b+(i+1)+2=b+i+2+1 by omega,pow_succ,
    show b+(i+1)=b+i+1 by omega,pow_succ,pow_succ,pow_succ]
  ring

theorem smooth_bounds (b m : ℕ) : 0 ≤ smooth b m ∧ smooth b m ≤ 1 := by
  induction m with
  | zero =>
    simp only [smooth,parts,Nat.zero_add,sum_range_one,Nat.choose_zero_right,Nat.cast_one,mul_one]
    exact ⟨pow_nonneg rho_pos.le _,pow_le_one₀ rho_pos.le rho_lt.le⟩
  | succ m ih =>
    rw [smooth_step]
    exact ⟨add_nonneg (mul_nonneg rho_pos.le ih.1) (mul_nonneg q_pos.le (mass_nn _ _)),
      (add_le_add (mul_le_of_le_one_right rho_pos.le ih.2)
        (mul_le_of_le_one_right q_pos.le (mass_le _ _))).trans_eq rho_q⟩

theorem smooth_error {b m : ℕ} (h : 3*m ≤ 2*b) :
    (m:ℝ) * |smooth b m - mass b m| ≤ 10*gapC := by
  have hg : 0 < gapC := by linarith [gapC_ge]
  induction m with
  | zero => simpa using (by positivity : 0 ≤ 10*gapC)
  | succ i ih =>
    by_cases hi : i < 4
    · have he : |smooth b (i+1) - mass b (i+1)| ≤ 1 := by
        rw [abs_le]
        obtain ⟨h₁,h₂⟩ := smooth_bounds b (i+1)
        constructor <;> linarith [mass_nn b (i+1),mass_le b (i+1)]
      refine (mul_le_of_le_one_right (by positivity) he).trans ?_
      have : (↑(i+1:ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : i+1 ≤ 4)
      linarith [gapC_ge]
    specialize ih (by omega)
    have hd : smooth b (i+1)-mass b (i+1) =
        ρ * ((smooth b i - mass b i) - (mass b (i+1) - mass b i)) := by
      rw [smooth_step]
      linear_combination mass b (i+1) * q_rho
    have he := abs_sub (smooth b i-mass b i) (mass b (i+1)-mass b i)
    have hv := mass_gap h
    have ha : (i:ℝ)+1 ≤ 1.25*i := by
      have : (4:ℝ) ≤ i := by exact_mod_cast (by omega : 4 ≤ i)
      linarith
    have h₁ := mul_le_mul_of_nonneg_right ha (abs_nonneg (smooth b i-mass b i))
    have h₂ := mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ (i:ℝ)+1)
    rw [Nat.cast_succ,hd,abs_mul,abs_of_pos rho_pos,mul_left_comm]
    refine (mul_le_mul rho_bounds.2.le (show ((i:ℝ)+1)*
        |(smooth b i-mass b i)-(mass b (i+1)-mass b i)| ≤ 13.5*gapC
      by linarith) (by positivity) (by norm_num)).trans ?_
    linarith

theorem smooth_tip (b m : ℕ) : tip b m = smooth b (m+1) := by
  rw [tip,smooth,show b+(m+1)+2=b+m+3 by omega]

theorem tip_gap {b m : ℕ} (h : 3*(m+1) ≤ 2*b) :
    (m:ℝ) * |tip b m - mass b m| ≤ 11*gapC := by
  have hs := smooth_error h
  rw [Nat.cast_add,Nat.cast_one] at hs
  have hm := mass_gap h
  rw [smooth_tip]
  have ht := abs_sub_le (smooth b (m+1)) (mass b (m+1)) (mass b m)
  have := mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ m)
  linarith [abs_nonneg (smooth b (m+1)-mass b (m+1)),abs_nonneg (mass b (m+1)-mass b m)]

def tipC := 11*gapC + localC
theorem tipC_pos : 0 < tipC := by unfold tipC; linarith [gapC_ge,localC_pos]

theorem tip_approx {b m : ℕ} (hm : 0 < m) (h : 3*(m+1) ≤ 2*b) (h' : b ≤ 6*m) :
    |√(m:ℝ) * tip b m - gaussian (Y b m)| ≤ tipC/√(m:ℝ) := by
  have he := tip_gap h
  have hp := point_error hm (nat_zone hm (by omega : 3*m ≤ 2*b) h')
  refine (abs_sub_le _ (√(m:ℝ)*mass b m) _).trans ?_
  rw [tipC,add_div,←mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  apply add_le_add _ hp
  rw [le_div_iff₀ (by positivity : 0 < √(m:ℝ)),mul_right_comm,←sq,sq_sqrt (by positivity)]
  exact he

end RunAppend
