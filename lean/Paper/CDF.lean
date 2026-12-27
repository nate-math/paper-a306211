module

public import Paper.Normal
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-! Normalization of the standard Gaussian and two tail inequalities. -/

open Real MeasureTheory Filter Topology Set
open scoped goldenRatio
noncomputable section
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
