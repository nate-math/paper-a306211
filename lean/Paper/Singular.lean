module

public import Paper.Split
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-! Pairwise singularity by a geometric bound on the mass common to
two laws. We need no probabilistic construction on the space of paths. -/
open Real Filter Topology Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace RunAppend

variable {w v : ℝ}

def staircase (hw : prob w) : StieltjesFunction ℝ :=
  ⟨law w,law_mono hw,fun _ => (law_cont hw).continuousAt.continuousWithinAt⟩

def distribution (hw : prob w) : Measure ℝ := (staircase hw).measure

theorem distribution_Ioc (hw : prob w) (x y : ℝ) :
    distribution hw (Ioc x y) = ENNReal.ofReal (law w y-law w x) :=
  (staircase hw).measure_Ioc _ _

theorem distribution_full (hw : prob w) : distribution hw univ = 1 := by
  have h₁ : Tendsto (staircase hw) atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun _ hx => (law_lo hw hx).symm)
  have h₂ : Tendsto (staircase hw) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun _ hx => (law_hi hw hx).symm)
  rw [distribution,(staircase hw).measure_univ h₁ h₂,sub_zero,ENNReal.ofReal_one]

theorem distribution_inside (hw : prob w) : distribution hw (Ioc 0 1) = 1 := by
  rw [distribution_Ioc,law_hi hw le_rfl,law_lo hw le_rfl,sub_zero,ENNReal.ofReal_one]

theorem distribution_support (hw : prob w) {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (h : x < y) :
    0 < distribution hw (Ioc x y) := by
  rw [distribution_Ioc,ENNReal.ofReal_pos]
  exact sub_pos.mpr (law_strict hw ⟨hx,h.le.trans hy⟩ ⟨hx.trans h.le,hy⟩ h)

def affinity (w v : ℝ) := √(w*v)+√((1-w)*(1-v))

theorem affinity_lt (hw : prob w) (hv : prob v) (he : w ≠ v) : affinity w v < 1 := by
  have hp := mul_pos hw.1 hv.1
  have hq := mul_pos (sub_pos.mpr hw.2) (sub_pos.mpr hv.2)
  have h₁ : √(w*v) < (w+v)/2 := by
    nlinarith [sq_sqrt hp.le,sq_pos_of_ne_zero (sub_ne_zero.mpr he),hw.1,hv.1]
  have h₂ : √((1-w)*(1-v)) ≤ (1-w+(1-v))/2 := by
    nlinarith [sq_sqrt hq.le,sq_nonneg (w-v),hw.2,hv.2]
  unfold affinity; linarith

def dominates (μ : Measure ℝ) (f : ℝ → ℝ) (w a : ℝ) :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → μ.real (Ioc (f x) (f y)) ≤ a*(law w y-law w x)

theorem dominates_left {μ f a} (hw : prob w) (h : dominates μ f w a) :
    dominates μ (fun x => f (ρ*x)) w (a*w) := by
  intro x y hx hxy hy
  have he := h (ρ*x) (ρ*y) (mul_nonneg rho_pos.le hx)
    (mul_le_mul_of_nonneg_left hxy rho_pos.le) ((mul_le_of_le_one_right rho_pos.le hy).trans rho_lt.le)
  rw [law_l hw hy,law_l hw (hxy.trans hy),←mul_sub,←mul_assoc] at he
  exact he

theorem dominates_right {μ f a} (hw : prob w) (h : dominates μ f w a) :
    dominates μ (fun x => f (ρ+q*x)) w (a*(1-w)) := by
  intro x y hx hxy hy
  have he := h (ρ+q*x) (ρ+q*y) (add_nonneg rho_pos.le (mul_nonneg q_pos.le hx))
    (add_le_add_right (mul_le_mul_of_nonneg_left hxy q_pos.le) _)
    (by linarith [rho_q,mul_le_of_le_one_right q_pos.le hy])
  rw [law_r hw (hx.trans hxy),law_r hw hx,add_sub_add_left_eq_sub,←mul_sub,←mul_assoc] at he
  exact he

theorem overlap_bound (hw : prob w) (hv : prob v) (μ : Measure ℝ) (d : ℕ)
    {f : ℝ → ℝ} (hf : Monotone f) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : dominates μ f w a) (h₂ : dominates μ f v b) :
    μ.real (Ioc (f 0) (f 1)) ≤ √(a*b)*affinity w v^d := by
  induction d generalizing f a b with
  | zero =>
    have h := h₁ 0 1 le_rfl zero_le_one le_rfl
    have h' := h₂ 0 1 le_rfl zero_le_one le_rfl
    rw [law_hi hw le_rfl,law_lo hw le_rfl,sub_zero,mul_one] at h
    rw [law_hi hv le_rfl,law_lo hv le_rfl,sub_zero,mul_one] at h'
    rw [pow_zero,mul_one]
    exact le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul h h' measureReal_nonneg ha)
  | succ d ih =>
    have hl := ih (f:=fun x => f (ρ*x)) (fun x y h => hf (mul_le_mul_of_nonneg_left h rho_pos.le))
      (mul_nonneg ha hw.1.le) (mul_nonneg hb hv.1.le)
      (dominates_left hw h₁) (dominates_left hv h₂)
    have hr := ih (f:=fun x => f (ρ+q*x))
      (fun x y h => hf (add_le_add_right (mul_le_mul_of_nonneg_left h q_pos.le) _))
      (mul_nonneg ha (sub_nonneg.mpr hw.2.le)) (mul_nonneg hb (sub_nonneg.mpr hv.2.le))
      (dominates_right hw h₁) (dominates_right hv h₂)
    rw [mul_zero,mul_one,mul_mul_mul_comm,sqrt_mul (mul_nonneg ha hb)] at hl
    rw [mul_zero,add_zero,mul_one,rho_q,mul_mul_mul_comm,sqrt_mul (mul_nonneg ha hb)] at hr
    rw [← Ioc_union_Ioc_eq_Ioc (hf rho_pos.le) (hf rho_lt.le)]
    refine (measureReal_union_le _ _).trans ((add_le_add hl hr).trans_eq ?_)
    rw [pow_succ']
    unfold affinity
    ring

theorem dominates_dist {μ : Measure ℝ} (hw : prob w) (h : μ ≤ distribution hw) :
    dominates μ id w 1 := by
  intro x y _ hxy _
  have hh := Measure.le_iff.mp h (Ioc x y) measurableSet_Ioc
  rw [distribution_Ioc] at hh
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (law_mono hw hxy))] at he
  rw [one_mul]
  exact he

theorem no_overlap (hw : prob w) (hv : prob v) (he : w ≠ v)
    {μ : Measure ℝ} (h : μ ≤ distribution hw) (h' : dominates μ id v 1) : μ = 0 := by
  have hu : μ (Ioc 0 1) ≤ 1 := by
    rw [←distribution_inside hw]
    exact Measure.le_iff.mp h _ measurableSet_Ioc
  have hz : μ.real (Ioc 0 1) ≤ 0 := by
    refine ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by unfold affinity; positivity) (affinity_lt hw hv he)) (Eventually.of_forall fun d => ?_)
    simpa using overlap_bound hw hv μ d monotone_id zero_le_one zero_le_one (dominates_dist hw h) h'
  have hz' := ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hz measureReal_nonneg)).resolve_right
    (ne_of_lt (hu.trans_lt ENNReal.one_lt_top))
  have hc := Measure.le_iff.mp h _ (measurableSet_Ioc (a:=(0:ℝ)) (b:=1)).compl
  rw [measure_compl (μ:=distribution hw) measurableSet_Ioc (by rw [distribution_inside]; simp),
    distribution_full,distribution_inside,tsub_self] at hc
  rw [←Measure.measure_univ_eq_zero,←union_compl_self (Ioc (0:ℝ) 1)]
  exact le_antisymm ((measure_union_le _ _).trans (by rw [hz',zero_add]; exact hc)) bot_le

theorem distributions_singular (hw : prob w) (hv : prob v) (he : w ≠ v) :
    distribution hw ⟂ₘ distribution hv := by
  rw [Measure.mutuallySingular_iff_disjoint,disjoint_iff]
  exact no_overlap hw hv he inf_le_left (dominates_dist hv inf_le_right)

theorem distribution_singular (hw : prob w) (he : w ≠ ρ) :
    distribution hw ⟂ₘ volume := by
  rw [Measure.mutuallySingular_iff_disjoint,disjoint_iff]
  apply no_overlap hw rho_prob he inf_le_left
  intro x y hx hxy hy
  have hu : (distribution hw ⊓ volume) (Ioc x y) ≤ volume (Ioc x y) :=
    Measure.le_iff.mp inf_le_right _ measurableSet_Ioc
  rw [Real.volume_Ioc] at hu
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)] at hh
  rw [one_mul,law_center ⟨hx.trans hxy,hy⟩,law_center ⟨hx,hxy.trans hy⟩]
  exact hh

end RunAppend
