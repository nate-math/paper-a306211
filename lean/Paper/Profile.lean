module

public import Paper.Local
public import Paper.Tails
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

noncomputable section Grid

/-! On a short interval, weighted errors are dominated by an increment
of arctan. Summing them needs no truncation of the normal tails. -/

open Real Set
open scoped goldenRatio
namespace RunAppend

theorem mv_real (f f' : ℝ → ℝ) (h : ∀ x, HasDerivAt f (f' x) x) {x y : ℝ} (hl : x < y) :
    ∃ t ∈ Ioo x y, f y - f x = f' t * (y-x) := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f f' hl
    ((continuous_iff_continuousAt.mpr fun t => (h t).continuousAt).continuousOn) (fun t _ => h t)
  exact ⟨t,ht,((eq_div_iff (by linarith : y-x ≠ 0)).mp he).symm⟩

theorem nearby_sq {x y : ℝ} (h : |x-y| ≤ 1) : 1+x^2 ≤ 3*(1+y^2) := by
  rw [abs_le] at h
  nlinarith [sq_nonneg (x-2*y),mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]

theorem near_ata {x h : ℝ} (hh : 0 < h) (hl : h ≤ 1) :
    h ≤ 3*(1+x^2)*(arctan (x+h)-arctan x) := by
  obtain ⟨u,hu,he⟩ := mv_real _ _ hasDerivAt_arctan (show x < x+h by linarith)
  have h' : |u-x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hu.1,hu.2]
  rw [he,add_sub_cancel_left,←mul_assoc]
  refine le_mul_of_one_le_left hh.le ?_
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
  exact nearby_sq h'

theorem density_damped (x : ℝ) : (1+x^2)*|-x*density x| ≤ exp 600 := by
  rw [abs_mul,abs_neg,abs_of_pos (density_pos _),←mul_assoc]
  have h₁ : (1+x^2)*|x| ≤ (1+|x|)^5 := by
    have h : 1+x^2 ≤ (1+|x|)^2 := by nlinarith [sq_abs x,abs_nonneg x]
    rw [show (5:ℕ)=2+3 by rfl,pow_add]
    refine mul_le_mul h ?_ (abs_nonneg _) (by positivity)
    exact (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans
      (le_self_pow₀ (by simp) (by decide))
  have h₂ : density x ≤ exp (0-x^2/81) := by
    rw [density]
    refine (div_le_self (exp_pos _).le (one_le_sqrt.mpr (by linarith [pi_gt_three]))).trans ?_
    exact exp_le_exp.mpr (by nlinarith)
  rw [mul_comm]
  refine (mul_le_mul h₂ h₁ (by positivity) (exp_pos _).le).trans ?_
  simpa using damp 0 x

theorem Φ_short {x h : ℝ} (hh : 0 < h) (hl : h ≤ 1) :
    (1+x^2)*|Φ (x+h) - Φ x - h*density x| ≤ 3*exp 600*h^2 := by
  obtain ⟨u,hu,he⟩ := mv_real _ _ Φ_deriv (show x < x+h by linarith)
  obtain ⟨v,hv,hv'⟩ := mv_real _ _ density_deriv hu.1
  have h' : |x-v| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hu.2,hv.1,hv.2]
  have hu' : 0 < u-x := by linarith [hu.1]
  rw [he,add_sub_cancel_left,mul_comm (density u),←mul_sub,abs_mul,abs_of_pos hh,hv',
    abs_mul,abs_of_pos hu']
  calc
    _ ≤ 3*(1+v^2)*(h*(|-v*density v| * h)) := by
      have := nearby_sq h'
      have : u-x ≤ h := by linarith [hu.2]
      gcongr
    _ = 3*((1+v^2)*|-v*density v|)*h^2 := by ring
    _ ≤ _ := by have := density_damped v; gcongr

theorem sigma_q : q * √φ = 1/σ := by
  have hp := goldenRatio_pos
  have hs := sigma_pos
  have hq := q_pos
  have he : (q * √φ * σ)^2 = 1 := by
    rw [mul_pow,mul_pow,sq_sqrt hp.le,sigma_sq,show q^2*φ*φ^3=(τ*q)^2 by unfold τ; ring,tau_q]
    norm_num
  rw [eq_div_iff hs.ne']
  nlinarith [show 0 < q * √φ * σ by positivity]

theorem step_small {m : ℕ} (hm : 0 < m) :
    0 < 1/(σ*√(m:ℝ)) ∧ 1/(σ*√(m:ℝ)) ≤ 1 := by
  have hs := sigma_bounds.1
  have hs' := sigma_pos
  have hh : 1 ≤ √(m:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hm)
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by nlinarith)⟩

end RunAppend

end Grid

noncomputable section Weighted

/-! A bound on adjacent masses removes the geometric smoothing
in the five-count kernel, uniformly up to order m⁻¹. -/

open Real Finset
open scoped goldenRatio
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

end Weighted

noncomputable section Cumulative

/-! A quantitative central limit theorem by summing the local estimates
in generation time, using the exact difference of the binomial tails. -/

open Real
open scoped goldenRatio
namespace RunAppend

def residue (b m : ℕ) := √(m:ℝ)*(lower b m + Φ (Y b m) - 1)
def gridC := 9 * (exp 600 + localC)
def cdfC := 44 + gridC * π

theorem gridC_pos : 0 < gridC := by
  have := localC_pos; unfold gridC; positivity
theorem cdfC_pos : 0 < cdfC := by
  have := gridC_pos; unfold cdfC; positivity

theorem grid_unit {m : ℕ} (hm : 0 < m) :
    √(m:ℝ) * (1/(σ*√(m:ℝ))) = 1/σ := by have := sigma_pos; field_simp

theorem grid_first {m : ℕ} (hm : 0 < m) (x : ℝ) :
    let h := 1/(σ*√(m:ℝ))
    (1+x^2)*|√(m:ℝ)*(Φ (x+h)-Φ x-h*density x)| ≤ 3*exp 600*h := by
  let h := 1/(σ*√(m:ℝ))
  have hh : 0 < h := (step_small hm).1
  have hu : √(m:ℝ)*h ≤ 1 := by
    rw [show √(m:ℝ)*h = 1/σ from grid_unit hm,div_le_one sigma_pos]
    linarith [sigma_bounds.1]
  dsimp only
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _),mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (Φ_short (x:=x) hh (step_small hm).2)
    (sqrt_nonneg (m:ℝ))).trans ?_
  change √(m:ℝ)*(3*exp 600*h^2) ≤ 3*exp 600*h
  nlinarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 3*exp 600*h)]

theorem grid_second {b m : ℕ} (hm : 0 < m) (hz : (b:ℝ)/m ∈ Zone) :
    let h := 1/(σ*√(m:ℝ))
    (1+(Y b m)^2)*|√(m:ℝ)*(h*density (Y b m)-q*mass b m)| ≤ 3*localC*h := by
  have hs := sigma_pos
  have hl := localC_pos
  have hq := q_pos
  have he : √(m:ℝ)*(1/(σ*√(m:ℝ))*density (Y b m)-q*mass b m) =
      q*(gaussian (Y b m)-√(m:ℝ)*mass b m) := by
    rw [mul_sub,←mul_assoc,grid_unit hm,←sigma_q,gaussian]; ring
  dsimp only
  rw [he,abs_mul,abs_of_pos q_pos,abs_sub_comm,mul_left_comm]
  have h₁ := local_limit hm hz
  rw [mul_assoc] at h₁
  refine (mul_le_mul_of_nonneg_left ((le_div_iff₀' (by positivity : 0 < √(m:ℝ))).mpr h₁)
    q_pos.le).trans ?_
  field_simp
  nlinarith [q_lt,sigma_bounds.2]

theorem residue_step {b m : ℕ} (hm : 0 < m) (hz : (b:ℝ)/m ∈ Zone) :
    |residue (b+1) m - residue b m| ≤
      gridC * (arctan (Y (b+1) m) - arctan (Y b m)) := by
  let x := Y b m
  let h := 1/(σ*√(m:ℝ))
  let u := √(m:ℝ)*(Φ (x+h)-Φ x-h*density x)
  let v := √(m:ℝ)*(h*density x-q*mass b m)
  have he : residue (b+1) m - residue b m = u+v := by
    unfold residue u v x h
    rw [lower_step,Y_step]
    ring
  have ha : (1+x^2)*|u| ≤ 3*exp 600*h := grid_first hm x
  have hb : (1+x^2)*|v| ≤ 3*localC*h := grid_second hm hz
  have hr : h ≤ 3*(1+x^2)*(arctan (x+h)-arctan x) :=
    near_ata (step_small hm).1 (step_small hm).2
  rw [he,Y_step,gridC]
  change |u+v| ≤ 9 * (exp 600 + localC) * (arctan (x+h)-arctan x)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+x^2)
  have hl := localC_pos
  have hu := mul_le_mul_of_nonneg_left (abs_add_le u v) (by positivity : 0 ≤ 1+x^2)
  have hh := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 3*(exp 600+localC))
  linarith only [ha,hb,hu,hh]

theorem residue_early {b m : ℕ} (hm : 0 < m) (hb : b ≤ 2*m) :
    |residue b m| ≤ 44 := by
  have hs : 1 ≤ √(m:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hm)
  have he := sq_sqrt (show 0 ≤ (m:ℝ) by positivity)
  have hh : √(m:ℝ) ≤ (m:ℝ) := by nlinarith
  have hp : √(m:ℝ)*(1-lower b m) ≤ 40 :=
    (mul_le_mul hh (upper_late hb) (sub_nonneg.mpr (lower_le _ _))
      (by positivity)).trans (small_geom m)
  have hx : √(m:ℝ) ≤ 4*(-Y b m) := by
    have ht : (b:ℝ) ≤ 2*m := by exact_mod_cast hb
    rw [Y,←neg_div,←mul_div_assoc,le_div_iff₀ (mul_pos sigma_pos (by positivity)),
        mul_left_comm,←sq,he]
    nlinarith [tau_bounds.1,sigma_bounds.2]
  have hc := mul_le_mul_of_nonneg_right hx (Φ_bounds (Y b m)).1
  have hd := (mills (Y b m)).1.trans (density_bound _)
  unfold residue
  rw [abs_le]
  constructor <;> linarith [mul_nonneg (sqrt_nonneg (m:ℝ)) (Φ_bounds (Y b m)).1,
    mul_nonneg (sqrt_nonneg (m:ℝ)) (sub_nonneg.mpr (lower_le b m))]

theorem residue_le {b m : ℕ} (hm : 0 < m) (hb : b ≤ 6*m) :
    |residue b m| ≤ 44 + gridC*(π/2+arctan (Y b m)) := by
  induction b with
  | zero =>
    refine (residue_early hm (by omega : 0 ≤ 2*m)).trans (le_add_of_nonneg_right ?_)
    exact mul_nonneg gridC_pos.le (by linarith [neg_pi_div_two_lt_arctan (Y 0 m)])
  | succ b ih =>
    by_cases h : b+1 ≤ 2*m
    · refine (residue_early hm h).trans (le_add_of_nonneg_right ?_)
      exact mul_nonneg gridC_pos.le (by linarith [neg_pi_div_two_lt_arctan (Y (b+1) m)])
    have hs := residue_step hm (nat_zone hm (by omega : 3*m ≤ 2*b) (by omega))
    have he := abs_add_le (residue b m) (residue (b+1) m-residue b m)
    rw [add_sub_cancel] at he
    linarith [ih (by omega)]

/-- Uniform in b, for the range needed in a doubling cycle. -/
theorem cdf_approx {b m : ℕ} (hm : 0 < m) (hb : b ≤ 6*m) :
    |lower b m - (1-Φ (Y b m))| ≤ cdfC/√(m:ℝ) := by
  have hh := residue_le hm hb
  rw [le_div_iff₀' (by positivity : 0 < √(m:ℝ)),←abs_of_nonneg (sqrt_nonneg (m:ℝ)),
    ←abs_mul,show lower b m-(1-Φ (Y b m))=lower b m+Φ (Y b m)-1 by ring]
  refine hh.trans ?_
  unfold cdfC
  have := gridC_pos
  gcongr
  linarith [arctan_lt_pi_div_two (Y b m)]

end RunAppend

end Cumulative

noncomputable section Profile

/-! Uniform profiles for the two statistics of the actual words. -/

open Real
open scoped goldenRatio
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

end Profile
