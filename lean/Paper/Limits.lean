module

public import Paper.Profile
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Dyadic scales, rounding and limits along arbitrary sequences. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
namespace RunAppend

def α := logb 2 φ
def phaseX (n k : ℕ) := (n:ℝ)/2^k
def normL (n : ℕ) := (n:ℝ)^α * (ρ^n * lengthR n)
def endpoint := 2 * φ * c^α / √5

theorem alpha_pos : 0 < α := logb_pos (by norm_num) one_lt_goldenRatio
theorem two_alpha : (2:ℝ)^α = φ :=
  rpow_logb (by norm_num) (by norm_num) goldenRatio_pos

theorem scale_alpha (k : ℕ) : ((2:ℝ)^k)^α = φ^k := by
  rw [←rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm,
    rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),two_alpha]

theorem normL_eq (n k : ℕ) : normL n = (phaseX n k)^α * scaledL n k := by
  have hp := goldenRatio_pos
  rw [normL,phaseX,scaledL,Real.div_rpow (by positivity) (by positivity),
    scale_alpha, ←mul_assoc (_ / φ^k),div_mul_cancel₀ _ (by positivity)]

theorem c_pos : 0 < c := by linarith [c_bounds.1]
theorem endpoint_pos : 0 < endpoint := by
  have := c_pos; have := goldenRatio_pos; unfold endpoint; positivity

theorem shape_cont : Continuous shape :=
  continuous_const.mul (continuous_const.sub Φ_cont)
theorem gaussian_cont : Continuous gaussian := continuous_const.mul density_cont

theorem approach_zero {ι : Type} {l : Filter ι} {f g : ι → ℝ}
    (h : ∀ᶠ i in l, |f i| ≤ g i) (hg : Tendsto g l (𝓝 0)) :
    Tendsto f l (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero,Real.norm_eq_abs]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hg (Eventually.of_forall fun i => abs_nonneg _) h

theorem approach {ι : Type} {l : Filter ι} {f g e : ι → ℝ} {a : ℝ}
    (h : ∀ᶠ i in l, |f i-g i| ≤ e i)
    (he : Tendsto e l (𝓝 0)) (hg : Tendsto g l (𝓝 a)) :
    Tendsto f l (𝓝 a) := by
  have hx := (approach_zero (f:=fun i => f i-g i) h he).add hg
  simpa using hx

theorem const_approach {ι : Type} {l : Filter ι} {f e : ι → ℝ} {a : ℝ}
    (h : ∀ᶠ i in l, |f i-a| ≤ e i) (he : Tendsto e l (𝓝 0)) :
    Tendsto f l (𝓝 a) := approach (g:=fun _ => a) h he tendsto_const_nhds

theorem pow_top (x : ℝ) (hx : 1 < x) :
    Tendsto (fun i : ℕ => x^i) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hx

theorem dyadic_top : Tendsto (fun i : ℕ => (2:ℝ)^i) atTop atTop :=
  pow_top _ (by norm_num)
theorem root_top : Tendsto (fun i : ℕ => √((2:ℝ)^i)) atTop atTop :=
  tendsto_sqrt_atTop.comp dyadic_top

theorem shift_dyadic (x : ℝ) :
    Tendsto (fun i : ℕ => ((i:ℝ)+x)/2^i) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1
    (by norm_num : (1:ℝ) < 2)).add (dyadic_top.const_div_atTop x)
  simpa only [pow_one,zero_add,←add_div] using h

theorem scale_top : Tendsto scale atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  filter_upwards [eventually_ge_atTop (27*2^K)] with n hn
  exact Nat.le_log_of_pow_le (by decide) (by omega : 2^K ≤ 10*n/27)

theorem phase_bounds {n k : ℕ} (h : Active n k) :
    phaseX n k ∈ Icc (2.7:ℝ) 5.5 := by
  obtain ⟨_,l,u⟩ := h
  rw [phaseX,mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  have hl : 27*(2:ℝ)^k ≤ 10*n := by exact_mod_cast l
  have hu : 10*(n:ℝ) ≤ 55*2^k := by exact_mod_cast u
  constructor <;> linarith

theorem active_of_phase {n k : ℕ} (hk : 8 ≤ k)
    (h : phaseX n k ∈ Icc (2.7:ℝ) 5.5) : Active n k := by
  rw [phaseX,mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)] at h
  exact ⟨hk, by exact_mod_cast (by linarith : 27*(2:ℝ)^k ≤ 10*n),
    by exact_mod_cast (by linarith : 10*(n:ℝ) ≤ 55*2^k)⟩

structure Aligned (n k : ℕ → ℕ) : Prop where
  top : Tendsto k atTop atTop
  active : ∀ᶠ i in atTop, Active (n i) (k i)

variable {n k : ℕ → ℕ} {u y t p : ℝ}

theorem Aligned.select (h : Tendsto n atTop atTop) :
    Aligned n (fun i => scale (n i)) :=
  ⟨scale_top.comp h, (h.eventually (eventually_ge_atTop 700)).mono fun _ hx => (select_scale hx).1⟩

theorem Aligned.comp (h : Aligned n k) {v : ℕ → ℕ} (hv : Tendsto v atTop atTop) :
    Aligned (n ∘ v) (k ∘ v) := ⟨h.top.comp hv,hv.eventually h.active⟩

theorem Aligned.gen (h : Aligned n k) : Tendsto n atTop atTop := by
  apply tendsto_atTop_mono' _ _ h.top
  filter_upwards [h.active] with i hi
  have := hi.time.1
  unfold birth at this
  have := Nat.zero_le (2^(k i))
  omega

theorem Aligned.of_phase (hk : Tendsto k atTop atTop)
    (ht : t ∈ Ioo (2.7:ℝ) 5.5)
    (hx : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 t)) : Aligned n k := by
  refine ⟨hk,?_⟩
  filter_upwards [hk.eventually (eventually_ge_atTop 8),hx.eventually
    (Ioo_mem_nhds ht.1 ht.2)] with i hi hl
  exact active_of_phase hi (Ioo_subset_Icc_self hl)

theorem Aligned.length (h : Aligned n k)
    (hc : Tendsto (fun i => Φ (peak (n i) (k i))) atTop (𝓝 p)) :
    Tendsto (fun i => scaledL (n i) (k i)) atTop (𝓝 (2/√5*(τ-p))) := by
  exact approach (g:=fun i => shape (peak (n i) (k i)))
    (h.active.mono fun _ hi => length_profile hi)
    ((root_top.comp h.top).const_div_atTop profileLConst)
    ((hc.const_sub τ).const_mul _)

theorem Aligned.norm (h : Aligned n k)
    (hx : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 t))
    (hc : Tendsto (fun i => Φ (peak (n i) (k i))) atTop (𝓝 p)) :
    Tendsto (fun i => normL (n i)) atTop (𝓝 (t^α * (2/√5*(τ-p)))) := by
  exact ((hx.rpow_const (.inr alpha_pos.le)).mul (h.length hc)).congr
    (fun i => (normL_eq (n i) (k i)).symm)

theorem Aligned.fives (h : Aligned n k)
    (hc : Tendsto (fun i => gaussian (peak (n i) (k i))) atTop (𝓝 u)) :
    Tendsto (fun i => √((2:ℝ)^(k i))*scaledF (n i) (k i)) atTop (𝓝 u) := by
  exact approach (g:=fun i => gaussian (peak (n i) (k i)))
    (h.active.mono fun _ hi => fives_profile hi)
    ((root_top.comp h.top).const_div_atTop profileFConst) hc

theorem Aligned.displacement (h : Aligned n k)
    (hx : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 t)) :
    Tendsto (fun i => peak (n i) (k i)/√((2:ℝ)^(k i))) atTop (𝓝 ((t-c)/σ)) := by
  have he := (((hx.sub_const c).sub ((shift_dyadic 3).comp h.top)).div_const σ)
  rw [sub_zero] at he
  refine he.congr' ?_
  filter_upwards [h.active] with i hi
  have hs := sigma_pos
  rw [peak_formula hi]
  simp only [Function.comp_apply,phaseX]
  field_simp
  rw [sq_sqrt (by positivity)]
  ring

theorem Aligned.above (h : Aligned n k)
    (hx : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 t)) (ht : c < t) :
    Tendsto (fun i => peak (n i) (k i)) atTop atTop := by
  have he := (h.displacement hx).pos_mul_atTop (div_pos (sub_pos.mpr ht) sigma_pos)
    (root_top.comp h.top)
  refine he.congr fun i => ?_
  simp only [Function.comp_apply,div_mul_cancel₀ _ (by positivity : √((2:ℝ)^(k i)) ≠ 0)]

theorem Aligned.below (h : Aligned n k)
    (hx : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 t)) (ht : t < c) :
    Tendsto (fun i => peak (n i) (k i)) atTop atBot := by
  have he := (h.displacement hx).neg.pos_mul_atTop
    (neg_pos.mpr (div_neg_of_neg_of_pos (sub_neg.mpr ht) sigma_pos)) (root_top.comp h.top)
  refine (tendsto_neg_atTop_atBot.comp he).congr fun i => ?_
  simp only [Function.comp_apply,neg_mul,neg_neg,div_mul_cancel₀ _
    (by positivity : √((2:ℝ)^(k i)) ≠ 0)]

def realCenter (y : ℝ) (k : ℕ) :=
  c*2^k+(k:ℝ)+3+y*σ*√((2:ℝ)^k)
def roundCenter (y : ℝ) (k : ℕ) := ⌊realCenter y k⌋₊

theorem center_aspect (y : ℝ) :
    Tendsto (fun k => realCenter y k/2^k) atTop (𝓝 c) := by
  have h := (tendsto_const_nhds (x:=c)).add
    ((shift_dyadic 3).add (root_top.const_div_atTop (y*σ)))
  rw [zero_add,add_zero] at h
  refine h.congr fun k => ?_
  unfold realCenter
  field_simp
  linear_combination -y*σ * (sq_sqrt (by positivity : 0 ≤ (2:ℝ)^k))

theorem floor_aspect {f : ℕ → ℝ} (ht : 0 < t)
    (hf : Tendsto (fun i => f i / 2^i) atTop (𝓝 t)) :
    Tendsto (fun i => phaseX ⌊f i⌋₊ i) atTop (𝓝 t) := by
  refine approach ?_ (dyadic_top.const_div_atTop 1) hf
  filter_upwards [hf.eventually (lt_mem_nhds ht)] with i hi
  have hp : 0 < f i := (div_pos_iff_of_pos_right (by positivity : 0 < (2:ℝ)^i)).mp hi
  rw [phaseX,←sub_div,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^i)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_le]; constructor <;> linarith [Nat.floor_le hp.le,Nat.lt_floor_add_one (f i)]

theorem center_phase (y : ℝ) :
    Tendsto (fun k => phaseX (roundCenter y k) k) atTop (𝓝 c) :=
  floor_aspect c_pos (center_aspect y)

theorem center_aligned (y : ℝ) : Aligned (roundCenter y) id :=
  Aligned.of_phase tendsto_id
    ⟨by linarith [c_bounds.1],by linarith [c_bounds.2]⟩ (center_phase y)

theorem center_limit (y : ℝ) :
    Tendsto (fun k => peak (roundCenter y k) k) atTop (𝓝 y) := by
  refine const_approach ?_ ((root_top.const_mul_atTop sigma_pos).const_div_atTop 1)
  filter_upwards [(center_aligned y).active,
    (center_aspect y).eventually (lt_mem_nhds c_pos)] with k hk he
  have hp : 0 < realCenter y k := (div_pos_iff_of_pos_right (by positivity : 0 < (2:ℝ)^k)).mp he
  have hx := Nat.floor_le hp.le
  have hu := Nat.lt_floor_add_one (realCenter y k)
  have hs := sigma_pos
  change Active (roundCenter y k) k at hk
  rw [peak_formula hk]
  rw [div_sub' (by positivity : σ*√((2:ℝ)^k) ≠ 0),abs_div,
    abs_of_pos (by positivity : 0 < σ*√((2:ℝ)^k))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold roundCenter
  unfold realCenter at *
  rw [abs_le]; constructor <;> linarith

end RunAppend
