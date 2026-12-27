module

public import Paper.Uniform

@[expose] public section

/-! The sharp constant for the frequency of fives, determined by a
tangent to the normal distribution function. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
namespace RunAppend

def pivot (y : ℝ) := y*(τ-Φ y)-density y
def bump (y : ℝ) := gaussian y/shape y
def scaledBump (y : ℝ) := √c*bump y

theorem pivot_diff (y : ℝ) : HasDerivAt pivot (τ-Φ y) y := by
  convert ((hasDerivAt_id' y).mul ((Φ_deriv y).const_sub τ)).sub (density_deriv y) using 1
  · rfl
  · ring

theorem pivot_strict : StrictMono pivot := by
  apply strictMono_of_deriv_pos
  intro y
  rw [(pivot_diff y).deriv]
  linarith [(Φ_bounds y).2,tau_bounds.1]

theorem pivot_root : ∃ y ∈ Ioo (0:ℝ) 1, pivot y = 0 := by
  have h : Continuous pivot := continuous_iff_continuousAt.mpr fun y => (pivot_diff y).continuousAt
  exact intermediate_value_Ioo zero_le_one h.continuousOn
    ⟨by rw [pivot,zero_mul]; linarith [density_pos 0],
      by rw [pivot,one_mul]; linarith [(Φ_bounds 1).2,density_bound 1,tau_bounds.1]⟩

def yStar := Classical.choose pivot_root
def sharp := √(5*φ*c)/2 * yStar

theorem yStar_pos : 0 < yStar := (Classical.choose_spec pivot_root).1.1
theorem yStar_eq : yStar*(τ-Φ yStar) = density yStar :=
  sub_eq_zero.mp (Classical.choose_spec pivot_root).2
theorem yStar_unique {y : ℝ} (h : y*(τ-Φ y) = density y) : y = yStar :=
  pivot_strict.injective (show pivot y = pivot yStar by rw [pivot,pivot,h,yStar_eq,sub_self,sub_self])

theorem sharp_pos : 0 < sharp := by
  have := c_pos
  have := goldenRatio_pos
  have := yStar_pos
  unfold sharp; positivity

theorem bump_pos (x : ℝ) : 0 < bump x :=
  div_pos (gaussian_pos x) (zero_lt_one.trans_le (shape_bounds x).1)

theorem bump_cont : Continuous bump := gaussian_cont.div shape_cont
  (fun x => (zero_lt_one.trans_le (shape_bounds x).1).ne')
theorem scaledBump_cont : Continuous scaledBump := continuous_const.mul bump_cont

theorem scaledBump_form (y : ℝ) :
    scaledBump y = √(5*φ*c)/2*(density y/(τ-Φ y)) := by
  rw [scaledBump,bump,gaussian,shape,sqrt_mul (mul_pos (by norm_num) goldenRatio_pos).le,
    sqrt_mul (by norm_num : (0:ℝ) ≤ 5)]
  have h : 0 < τ-Φ y := by linarith [tau_bounds.1,(Φ_bounds y).2]
  field_simp

theorem scaledBump_star : scaledBump yStar = sharp := by
  have h : 0 < τ-Φ yStar := by linarith [tau_bounds.1,(Φ_bounds yStar).2]
  rw [scaledBump_form,←yStar_eq,mul_div_cancel_right₀ _ h.ne',sharp]

theorem tangent_strict (a : ℝ) {x : ℝ} (h : x ≠ a) :
    density x + a*Φ x < density a + a*Φ a := by
  let f (t : ℝ) := density t + a*Φ t
  have hc : Continuous f := density_cont.add (continuous_const.mul Φ_cont)
  rcases lt_or_gt_of_ne h with hl|hr
  · have hm : StrictMonoOn f (Iic a) := by
      apply strictMonoOn_of_deriv_pos (convex_Iic _) hc.continuousOn
      intro t ht
      rw [interior_Iic,mem_Iio] at ht
      exact (mills_function a t).deriv.symm ▸ mul_pos (sub_pos.mpr ht) (density_pos t)
    exact hm (mem_Iic.mpr hl.le) (mem_Iic.mpr le_rfl) hl
  · have hm : StrictAntiOn f (Ici a) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _) hc.continuousOn
      intro t ht
      rw [interior_Ici,mem_Ioi] at ht
      rw [show deriv f t = _ from (mills_function a t).deriv]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr ht) (density_pos t)
    exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr.le) hr

theorem scaledBump_lt {x : ℝ} (hx : x ≠ yStar) : scaledBump x < sharp := by
  have h := c_pos
  have hp := goldenRatio_pos
  have he : 0 < τ-Φ x := by linarith [tau_bounds.1,(Φ_bounds x).2]
  rw [scaledBump_form,sharp]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  rw [div_lt_iff₀ he]
  linarith [tangent_strict yStar hx,yStar_eq]

theorem scaledBump_range (x : ℝ) : scaledBump x ∈ Icc (0:ℝ) sharp := by
  refine ⟨mul_nonneg (sqrt_nonneg _) (bump_pos x).le,?_⟩
  rcases eq_or_ne x yStar with he|he
  · rw [he,scaledBump_star]
  · exact (scaledBump_lt he).le

theorem bump_small {f : ℕ → ℝ} (h : Tendsto (fun i => |f i|) atTop atTop) :
    Tendsto (fun i => bump (f i)) atTop (𝓝 0) := by
  have he := (density_zero_of_abs h).const_mul (√φ)
  rw [mul_zero] at he
  exact squeeze_zero (fun i => (bump_pos _).le)
    (fun i => div_le_self (gaussian_pos _).le (shape_bounds _).1) he

theorem scaledBump_top : Tendsto scaledBump atTop (𝓝 0) := by
  have he := (density_top.const_mul (√φ)).const_mul (√c)
  rw [mul_zero,mul_zero] at he
  exact squeeze_zero (fun i => (scaledBump_range i).1)
    (fun i => mul_le_mul_of_nonneg_left (div_le_self (gaussian_pos _).le (shape_bounds _).1)
      (sqrt_nonneg _)) he

theorem response_rho : response ρ = 1/(φ*√5) := by
  have hp := goldenRatio_pos
  have hr := rho_pos
  have he : √5 = 2*φ-1 := by unfold goldenRatio; ring
  rw [response,div_eq_div_iff (by positivity) (by positivity),he,rho_expr]
  have hh : φ^2*φ=(φ+1)*φ := by rw [goldenRatio_sq]
  linarith [goldenRatio_sq]

end RunAppend
