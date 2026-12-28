module

public import Paper.Stirling
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

noncomputable section Normal

/-! The normal density and the coordinates of a peak. -/

open Real
open scoped goldenRatio
namespace RunAppend

def density (x : ℝ) := exp (-(x^2)/2) / √(2*π)
def gaussian (x : ℝ) := √φ * density x
def Y (b m : ℕ) : ℝ := ((b:ℝ)-τ*m)/(σ*√(m:ℝ))
def dev (b m : ℕ) : ℝ := σ * Y b m

theorem density_pos (x : ℝ) : 0 < density x := by unfold density; positivity
theorem gaussian_pos (x : ℝ) : 0 < gaussian x :=
  mul_pos (sqrt_pos.mpr goldenRatio_pos) (density_pos _)

theorem density_deriv (x : ℝ) : HasDerivAt density (-x*density x) x := by
  have hd := (((((hasDerivAt_id' x).pow 2).neg).div_const 2).exp).div_const (√(2*π))
  convert hd using 1 <;> try rfl
  simp only [density,Pi.neg_apply,Pi.pow_apply]
  ring

theorem gaussian_log (x : ℝ) : log (gaussian x) = prefactor τ - x^2/2 := by
  have hp := goldenRatio_pos
  rw [gaussian,density,log_mul (by positivity) (by positivity),log_sqrt hp.le,
    log_div (x:=exp _) (by positivity) (by positivity),log_sqrt (by positivity),log_exp,prefactor,tau_sub,tau_log]
  ring

theorem density_bound (x : ℝ) : density x ≤ 1 := by
  rw [density,div_le_one (by positivity)]
  refine (exp_le_one_iff.mpr (by nlinarith)).trans ?_
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  linarith [Real.pi_gt_three]

theorem density_moment (x : ℝ) : (1+x^2)*density x ≤ 2 := by
  have he := Real.add_one_le_exp (x^2/2)
  have h : 1+x^2 ≤ 2*exp (x^2/2) := by linarith
  refine (mul_le_mul_of_nonneg_right h (density_pos x).le).trans ?_
  rw [density, mul_assoc,←mul_div_assoc, ←exp_add,show x^2/2 + -(x^2)/2 = 0 by ring,exp_zero]
  exact mul_le_of_le_one_right (by norm_num) (by
    rw [div_le_one (by positivity),Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Real.pi_gt_three])

theorem density_slope (x : ℝ) : |-x*density x| ≤ 2 := by
  rw [abs_mul,abs_neg,abs_of_pos (density_pos _)]
  have h : |x| ≤ 1+x^2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x+1),sq_nonneg (x-1)]
  exact (mul_le_mul_of_nonneg_right h (density_pos x).le).trans (density_moment _)

theorem density_lipschitz (x y : ℝ) : |density y-density x| ≤ 2*|y-x| :=
  arc_bound convex_univ (Set.mem_univ _) (Set.mem_univ _)
    (fun t _ => density_deriv t) (fun t _ _ => density_slope t)

theorem gaussian_bounds (x : ℝ) : gaussian x ≤ 2 ∧ (1+x^2)*gaussian x ≤ 4 := by
  have hp := goldenRatio_pos
  have h : √φ ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [goldenRatio_lt_two]
  unfold gaussian
  constructor
  · exact (mul_le_of_le_one_right (by positivity) (density_bound x)).trans h
  · rw [mul_left_comm]
    exact (mul_le_mul h (density_moment x) (mul_nonneg (by positivity)
      (density_pos _).le) (by norm_num)).trans (by norm_num)

theorem gaussian_lipschitz (x y : ℝ) : |gaussian y-gaussian x| ≤ 4*|y-x| := by
  have hp := goldenRatio_pos
  have h : √φ ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [goldenRatio_lt_two]
  rw [gaussian,gaussian,←mul_sub,abs_mul,abs_of_pos (sqrt_pos.mpr hp)]
  exact (mul_le_mul h (density_lipschitz x y) (abs_nonneg _) (by norm_num)).trans
    (le_of_eq (by ring))

theorem Y_step (b m : ℕ) : Y (b+1) m = Y b m + 1/(σ*√(m:ℝ)) := by
  rw [Y,Y,Nat.cast_add,Nat.cast_one,←add_div]; ring

theorem dev_eq {m : ℕ} (hm : 0 < m) (b : ℕ) :
    dev b m = √(m:ℝ) * ((b:ℝ)/m-τ) := by
  have hs := sigma_pos
  unfold dev Y
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem dev_sq (b m : ℕ) : (dev b m)^2 = σ^2*(Y b m)^2 := by rw [dev,mul_pow]

theorem dev_scale {m : ℕ} (hm : 0 < m) (b : ℕ) :
    (dev b m)^2 = (m:ℝ)*((b:ℝ)/m-τ)^2 := by
  rw [dev_eq hm,mul_pow,Real.sq_sqrt (by positivity)]

theorem Y_sq_le (b m : ℕ) : (Y b m)^2 ≤ (dev b m)^2 := by
  rw [dev_sq]; nlinarith [mul_le_mul_of_nonneg_right
    (show 1 ≤ σ^2 by nlinarith [sigma_bounds.1]) (sq_nonneg (Y b m))]

theorem Y_rate {m : ℕ} (hm : 0 < m) (b : ℕ) :
    (Y b m)^2/2 = (m:ℝ)*(((b:ℝ)/m-τ)^2/(2*σ^2)) := by
  have hs := sigma_pos
  have he := dev_scale hm b
  rw [dev_sq] at he
  rw [←mul_div_assoc,←he]
  field_simp

theorem zone_nat {b m : ℕ} (hm : 0 < m) (hz : (b:ℝ)/m ∈ Zone) :
    3*m ≤ 2*b ∧ b ≤ 6*m ∧ m < b := by
  obtain ⟨hl,hu⟩ := hz
  rw [le_div_iff₀ (by positivity : (0:ℝ) < m)] at hl
  rw [div_le_iff₀ (by positivity : (0:ℝ) < m)] at hu
  have hb : 3*m ≤ 2*b := by exact_mod_cast (by linarith : 3*(m:ℝ) ≤ 2*b)
  exact ⟨hb,by exact_mod_cast hu,by omega⟩

theorem nat_zone {b m : ℕ} (hm : 0 < m) (h : 3*m ≤ 2*b) (h' : b ≤ 6*m) :
    (b:ℝ)/m ∈ Zone := by
  constructor
  · rw [le_div_iff₀ (by positivity : (0:ℝ) < m)]
    linarith [show 3*(m:ℝ) ≤ 2*b by exact_mod_cast h]
  · rw [div_le_iff₀ (by positivity : (0:ℝ) < m)]
    exact_mod_cast h'

end RunAppend

end Normal

noncomputable section CDF

/-! Normalization of the standard Gaussian and two tail inequalities. -/

open Real MeasureTheory Filter Topology Set
open scoped goldenRatio
namespace RunAppend

def Φ (x : ℝ) := 1/2 + ∫ t in (0:ℝ)..x, density t

theorem density_cont : Continuous density := continuous_iff_continuousAt.mpr
  fun x => (density_deriv x).continuousAt

theorem density_formula :
    density = fun x : ℝ => exp (-(1/2)*x^2) / √(2*π) := by
  ext x; rw [density]; congr 2; ring

theorem density_int : Integrable density := by
  rw [density_formula]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).div_const _

theorem normal_mass : ∫ t : ℝ, density t = 1 := by
  rw [density_formula,integral_div,integral_gaussian,show π / (1/2) = 2*π by ring,
    div_self (by positivity)]

theorem normal_half : ∫ t in Ioi (0:ℝ), density t = 1/2 := by
  rw [density_formula,integral_div,integral_gaussian_Ioi,show π / (1/2) = 2*π by ring]
  field_simp

theorem Φ_deriv (x : ℝ) : HasDerivAt Φ (density x) x :=
  (intervalIntegral.integral_hasDerivAt_right
    (density_cont.intervalIntegrable 0 x)
    density_cont.stronglyMeasurable.stronglyMeasurableAtFilter
    density_cont.continuousAt).const_add _

theorem Φ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun x => (Φ_deriv x).continuousAt
theorem Φ_mono : Monotone Φ := monotone_of_hasDerivAt_nonneg Φ_deriv (fun x => (density_pos x).le)
theorem Φ_zero : Φ 0 = 1/2 := by simp [Φ]

theorem Φ_top : Tendsto Φ atTop (𝓝 1) := by
  have h := intervalIntegral_tendsto_integral_Ioi 0 density_int.integrableOn
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  rw [normal_half] at h
  convert (h.const_add (1/2:ℝ)) using 2 <;> norm_num [Φ]

theorem Φ_bot : Tendsto Φ atBot (𝓝 0) := by
  have h := intervalIntegral_tendsto_integral_Iic 0 density_int.integrableOn
    (tendsto_id : Tendsto (fun x : ℝ => x) atBot atBot)
  have he : ∫ t in Iic (0:ℝ), density t = 1/2 := by
    have h' := intervalIntegral.integral_Iic_add_Ioi (b:=(0:ℝ)) density_int.integrableOn
      density_int.integrableOn
    rw [normal_half,normal_mass] at h'
    linarith
  rw [he] at h
  have hu := h.const_sub (1/2:ℝ)
  rw [sub_self] at hu
  exact hu.congr (fun x => by rw [Φ,intervalIntegral.integral_symm,sub_eq_add_neg,neg_neg]; rfl)

theorem Φ_bounds (x : ℝ) : 0 ≤ Φ x ∧ Φ x ≤ 1 :=
  ⟨le_of_tendsto Φ_bot ((eventually_le_atBot x).mono fun _ h => Φ_mono h),
    ge_of_tendsto Φ_top ((eventually_ge_atTop x).mono fun _ h => Φ_mono h)⟩

theorem Φ_lipschitz (x y : ℝ) : |Φ y - Φ x| ≤ |y-x| := by
  simpa only [one_mul] using arc_bound convex_univ (mem_univ x) (mem_univ y)
    (fun t _ => Φ_deriv t) (C:=1)
    (fun t _ _ => by rw [abs_of_pos (density_pos t)]; exact density_bound t)

theorem density_zero_of_abs {ι : Type} {l : Filter ι} {f : ι → ℝ}
    (h : Tendsto (fun i => |f i|) l atTop) :
    Tendsto (fun i => density (f i)) l (𝓝 0) := by
  have hu : Tendsto (fun i => 1+(f i)^2) l atTop := by
    apply tendsto_atTop_mono _ h
    intro i
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (f i+1),sq_nonneg (f i-1)]
  refine squeeze_zero (fun i => (density_pos _).le) ?_ (hu.const_div_atTop 2)
  intro i
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact density_moment _

theorem density_bot : Tendsto density atBot (𝓝 0) := by
  exact density_zero_of_abs (f:=id) tendsto_abs_atBot_atTop

theorem density_top : Tendsto density atTop (𝓝 0) := by
  exact density_zero_of_abs (f:=id) tendsto_abs_atTop_atTop

theorem mills_function (a x : ℝ) :
    HasDerivAt (fun t => density t + a*Φ t) ((a-x)*density x) x := by
  convert (density_deriv x).add ((Φ_deriv x).const_mul a) using 1
  ring

theorem mills (a : ℝ) : -a * Φ a ≤ density a ∧ a*(1-Φ a) ≤ density a := by
  let f (x : ℝ) := density x + a*Φ x
  have hd (x : ℝ) : HasDerivAt f ((a-x)*density x) x := mills_function a x
  have hc : Continuous f := density_cont.add (continuous_const.mul Φ_cont)
  have hl : MonotoneOn f (Iic a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic _) hc.continuousOn
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hd x).deriv]
    exact mul_nonneg (sub_nonneg.mpr (interior_subset hx)) (density_pos x).le
  have hr : AntitoneOn f (Ici a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hc.continuousOn
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hd x).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (interior_subset hx)) (density_pos x).le
  have h₁ : Tendsto f atBot (𝓝 (0+a*0)) := density_bot.add (Φ_bot.const_mul a)
  have h₂ : Tendsto f atTop (𝓝 (0+a*1)) := density_top.add (Φ_top.const_mul a)
  have h₃ := le_of_tendsto h₁ (b:=f a) ((eventually_le_atBot a).mono
    fun _ h => hl h (mem_Iic.mpr le_rfl) h)
  have h₄ := le_of_tendsto h₂ (b:=f a) ((eventually_ge_atTop a).mono
    fun _ h => hr (mem_Ici.mpr le_rfl) h h)
  unfold f at h₃ h₄
  constructor <;> linarith

end RunAppend

end CDF

noncomputable section Local

/-! A uniform local limit theorem with a summable error.
The constants in this module are intentionally generous. -/

open Real
open scoped goldenRatio
namespace RunAppend

theorem exp_span {u v B : ℝ} (hu : u ≤ B) (hv : v ≤ B) :
    |exp u - exp v| ≤ exp B * |u-v| := by
  have h (a b : ℝ) (ha : a ≤ B) : exp a - exp b ≤ exp B * |a-b| := by
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (b-a)) (exp_pos a).le
    rw [←exp_add,add_sub_cancel] at he
    refine le_trans (b:=exp a*(a-b)) (by linarith) ?_
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ha) (abs_nonneg _))
  have hvu := h v u hv
  rw [abs_sub_comm v] at hvu
  exact abs_le.mpr ⟨by linarith, h u v hu⟩

theorem damp (a u : ℝ) :
    exp (a - u^2/81) * (1+|u|)^5 ≤ exp (a+600) := by
  have hp := add_one_le_exp |u|
  rw [add_comm |u|] at hp
  calc
    _ ≤ exp (a-u^2/81) * (exp |u|)^5 := by gcongr
    _ = exp (a-u^2/81 + (5:ℕ)*|u|) := by rw [exp_add,Real.exp_nat_mul]
    _ ≤ _ := by
      apply exp_le_exp.mpr
      push_cast
      nlinarith [sq_nonneg (2*|u| - 405),sq_abs u]

theorem log_gap {b m : ℕ} (hm : 0 < m) (hz : (b:ℝ)/m ∈ Zone) :
    √(m:ℝ)*|log (√(m:ℝ)*mass b m) - log (gaussian (Y b m))| ≤
      13 * (1+|dev b m|)^3 := by
  obtain ⟨hb,_,hl⟩ := zone_nat hm hz
  have h₁ := prefactor_span hz
  have h₂ := remBin_bound hm hb
  have h₃ := rate_taylor hz
  have ha : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hs : 1 ≤ √(m:ℝ) := Real.one_le_sqrt.mpr ha
  have ht : √(m:ℝ) ≤ (m:ℝ) := by nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (m:ℝ))]
  have hr : √(m:ℝ) * |remBin b m| ≤ 1 :=
    (mul_le_mul ht h₂ (abs_nonneg _) (by positivity)).trans_eq
      (mul_one_div_cancel (by positivity))
  have hd : |dev b m| = √(m:ℝ)*|(b:ℝ)/m-τ| := by
    rw [dev_eq hm,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  have hd' : |dev b m|^3 = √(m:ℝ)*m*|(b:ℝ)/m-τ|^3 := by
    rw [hd,mul_pow,pow_succ (√(m:ℝ)) 2,sq_sqrt (by positivity)]; ring
  rw [mass_log hm hl,gaussian_log, Y_rate hm, ← abs_of_nonneg (sqrt_nonneg (m:ℝ)),
    ←abs_mul, abs_le]
  have a := mul_le_mul_of_nonneg_left (abs_le.mp h₁).1 (sqrt_nonneg (m:ℝ))
  have a' := mul_le_mul_of_nonneg_left (abs_le.mp h₁).2 (sqrt_nonneg (m:ℝ))
  have e := mul_le_mul_of_nonneg_left (abs_le.mp h₃).1
    (show 0 ≤ √(m:ℝ)*m by positivity)
  have e' := mul_le_mul_of_nonneg_left (abs_le.mp h₃).2
    (show 0 ≤ √(m:ℝ)*m by positivity)
  rw [← abs_of_nonneg (sqrt_nonneg (m:ℝ)),←abs_mul,abs_le] at hr
  have h : 2*|dev b m| + 1 + 10*|dev b m|^3 ≤ 13*(1+|dev b m|)^3 := by
    nlinarith [abs_nonneg (dev b m),show 0 ≤ |dev b m|^3 by positivity]
  rw [hd',hd] at h
  rw [hd]
  constructor <;> linarith only [a,a',e,e',hr,h]

theorem log_ceiling {b m : ℕ} (hm : 0 < m) (hz : (b:ℝ)/m ∈ Zone) :
    log (√(m:ℝ)*mass b m) ≤ prefactor τ+12-(dev b m)^2/81 ∧
    log (gaussian (Y b m)) ≤ prefactor τ+12-(dev b m)^2/81 := by
  obtain ⟨hb,_,hl⟩ := zone_nat hm hz
  have h₁ := prefactor_span hz
  have h₂ := (remBin_bound hm hb).trans (one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast hm : (1:ℝ) ≤ m))
  have h₃ := mul_le_mul_of_nonneg_left (rate_lower hz) (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  have h₄ : |(b:ℝ)/m-τ| ≤ 5 := by
    rw [abs_le]; constructor <;> linarith [hz.1,hz.2,tau_bounds.1,tau_bounds.2]
  constructor
  · rw [mass_log hm hl,dev_scale hm]
    linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).2]
  · rw [gaussian_log,dev_sq]
    have he : σ^2 ≤ 6 := by nlinarith [sigma_bounds.1,sigma_bounds.2]
    nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg (Y b m))]

def localC := 13 * exp (prefactor τ + 12 + 600)
theorem localC_pos : 0 < localC := by unfold localC; positivity

/-- Uniform, with an integrable weight on the error. -/
theorem local_limit {b m : ℕ} (hm : 0 < m) (hz : (b:ℝ)/m ∈ Zone) :
    √(m:ℝ) * (1 + (Y b m)^2) * |√(m:ℝ) * mass b m - gaussian (Y b m)| ≤ localC := by
  have hp := mass_pos (zone_nat hm hz).2.2.le
  obtain ⟨h₁,h₂⟩ := log_ceiling hm hz
  have he := exp_span h₁ h₂
  rw [exp_log (by positivity),exp_log (gaussian_pos _)] at he
  have h₃ := log_gap hm hz
  have h₄ : 1 + (Y b m)^2 ≤ (1+|dev b m|)^2 := by
    nlinarith [sq_abs (dev b m),Y_sq_le b m,abs_nonneg (dev b m)]
  calc
    _ ≤ √(m:ℝ) * (1 + |dev b m|)^2 *
        (exp (prefactor τ+12-(dev b m)^2/81) *
        |log (√(m:ℝ)*mass b m) - log (gaussian (Y b m))|) := by gcongr
    _ = exp (prefactor τ+12-(dev b m)^2/81) * (1+|dev b m|)^2 *
        (√(m:ℝ) * |log (√(m:ℝ)*mass b m) - log (gaussian (Y b m))|) := by ring
    _ ≤ exp (prefactor τ+12-(dev b m)^2/81) * (1+|dev b m|)^2 *
        (13*(1+|dev b m|)^3) := by gcongr
    _ = 13 * (exp (prefactor τ+12-(dev b m)^2/81) * (1+|dev b m|)^5) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (damp _ _) (by norm_num)

theorem point_error {b m : ℕ} (hm : 0 < m) (hz : (b:ℝ)/m ∈ Zone) :
    |√(m:ℝ)*mass b m - gaussian (Y b m)| ≤ localC / √(m:ℝ) := by
  rw [le_div_iff₀ (by positivity : 0 < √(m:ℝ)),mul_comm]
  refine le_trans ?_ (local_limit hm hz)
  gcongr
  exact le_mul_of_one_le_right (by positivity) (by nlinarith)

end RunAppend

end Local
