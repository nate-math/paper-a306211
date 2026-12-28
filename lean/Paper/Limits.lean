module

public import Paper.Profile
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section Limits

/-! Dyadic scales, rounding and limits along arbitrary sequences. -/
open Real Filter Topology Set
open scoped goldenRatio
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

end Limits

noncomputable section Spectrum

/-! All subsequential limits of the normalized generation lengths. -/
open Real Filter Topology Set
open scoped goldenRatio
namespace RunAppend

def centerShape (y : ℝ) := c^α * shape y

theorem centerShape_cont : Continuous centerShape := continuous_const.mul shape_cont

theorem left_endpoint : c^α * (2/√5*(τ-1)) = endpoint := by
  rw [endpoint,tau_sub]; ring

theorem right_endpoint : c^α * (2/√5*τ) = φ * endpoint := by
  rw [endpoint,τ]; ring

theorem endpoints_lt : endpoint < φ*endpoint :=
  lt_mul_of_one_lt_left endpoint_pos one_lt_goldenRatio

theorem centerShape_top : Tendsto centerShape atTop (𝓝 endpoint) := by
  rw [←left_endpoint]
  exact ((Φ_top.const_sub τ).const_mul (2/√5)).const_mul (c^α)

theorem centerShape_bot : Tendsto centerShape atBot (𝓝 (φ*endpoint)) := by
  have h := ((Φ_bot.const_sub τ).const_mul (2/√5)).const_mul (c^α)
  rw [sub_zero,right_endpoint] at h
  exact h

theorem center_length (y : ℝ) :
    Tendsto (fun i => normL (roundCenter y i)) atTop (𝓝 (centerShape y)) :=
  (center_aligned y).norm (center_phase y) (Φ_cont.continuousAt.tendsto.comp (center_limit y))

theorem cluster_center (y : ℝ) : MapClusterPt (centerShape y) atTop normL :=
  MapClusterPt.of_comp (center_aligned y).gen (center_length y).mapClusterPt

theorem centers_cover {v : ℝ} (hv : v ∈ Icc endpoint (φ*endpoint)) :
    MapClusterPt v atTop normL := by
  have hc : IsClosed {x | MapClusterPt x atTop normL} := isClosed_setOfPred_clusterPt
  have hh : ∀ᶠ y in (atTop : Filter ℝ), centerShape y ∈ {x | MapClusterPt x atTop normL} :=
    Eventually.of_forall cluster_center
  rcases hv.1.eq_or_lt with h|h
  · rw [←h]; exact hc.mem_of_tendsto centerShape_top hh
  rcases hv.2.eq_or_lt with h'|h'
  · rw [h']; exact hc.mem_of_tendsto centerShape_bot (Eventually.of_forall cluster_center)
  obtain ⟨a,ha⟩ := (centerShape_top.eventually (gt_mem_nhds h)).exists
  obtain ⟨b,hb⟩ := (centerShape_bot.eventually (lt_mem_nhds h')).exists
  obtain ⟨y,he⟩ := intermediate_value_univ a b centerShape_cont ⟨le_of_lt ha,le_of_lt hb⟩
  rw [←he]
  exact cluster_center y

theorem right_branch {t : ℝ} (hl : c ≤ t) (hu : t ≤ 2*c) :
    t^α * (2/√5*(τ-1)) ∈ Icc endpoint (φ*endpoint) := by
  have := c_pos
  have hp := goldenRatio_pos
  have hm : 0 ≤ 2/√5*(τ-1) := by rw [tau_sub]; positivity
  constructor
  · rw [←left_endpoint]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow this.le hl alpha_pos.le) hm
  · refine (mul_le_mul_of_nonneg_right (rpow_le_rpow (this.le.trans hl) hu alpha_pos.le) hm).trans_eq ?_
    rw [mul_rpow (by norm_num) this.le,two_alpha,mul_assoc,left_endpoint]

theorem left_branch {t : ℝ} (hl : c ≤ 2*t) (hu : t ≤ c) :
    t^α * (2/√5*(τ-0)) ∈ Icc endpoint (φ*endpoint) := by
  have := c_pos
  have hp := goldenRatio_pos
  have ht : 0 ≤ t := by linarith
  have he : t^α * (2/√5*(τ-0)) = (2*t)^α * (2/√5*(τ-1)) := by
    rw [mul_rpow (by norm_num) ht,two_alpha,sub_zero,tau_sub,τ]
    ring
  rw [he]
  exact right_branch hl (by linarith)

theorem center_branch {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    c^α * (2/√5*(τ-p)) ∈ Icc endpoint (φ*endpoint) := by
  have hc := c_pos
  constructor
  · rw [←left_endpoint]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by linarith [hp.2]) (by positivity)) (by positivity)
  · rw [←right_endpoint]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by linarith [hp.1]) (by positivity)) (by positivity)

theorem aligned_length_range {n k : ℕ → ℕ} {t v : ℝ} (h : Aligned n k)
    (hx : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 t))
    (hv : Tendsto (fun i => normL (n i)) atTop (𝓝 v)) :
    v ∈ Icc endpoint (φ*endpoint) := by
  have ht : t ∈ Icc (2.7:ℝ) 5.5 :=
    isClosed_Icc.mem_of_tendsto hx (h.active.mono (fun _ => phase_bounds))
  rcases lt_trichotomy t c with hl|rfl|hl
  · have hh := h.norm hx (Φ_bot.comp (h.below hx hl))
    rw [tendsto_nhds_unique hv hh]
    exact left_branch (by linarith [ht.1,c_bounds.2]) hl.le
  · obtain ⟨p,hp,w,hw,hw'⟩ := isCompact_Icc.tendsto_subseq
      (fun i => Φ_bounds (peak (n i) (k i)))
    have hh := (h.comp hw.tendsto_atTop).norm (hx.comp hw.tendsto_atTop) hw'
    rw [tendsto_nhds_unique (hv.comp hw.tendsto_atTop) hh]
    exact center_branch hp
  · have hh := h.norm hx (Φ_top.comp (h.above hx hl))
    rw [tendsto_nhds_unique hv hh]
    exact right_branch hl.le (by linarith [ht.2,c_bounds.1])

/-- The normalized length has exactly this interval of limit points. -/
theorem length_spectrum (v : ℝ) :
    MapClusterPt v atTop normL ↔ v ∈ Icc endpoint (φ*endpoint) := by
  refine ⟨fun hv => ?_, centers_cover⟩
  obtain ⟨n,hn,hn'⟩ := hv.tendsto_subseq
  have h := Aligned.select hn.tendsto_atTop
  have he : ∀ᶠ i in atTop, phaseX (n i) (scale (n i)) ∈ Icc (2.7:ℝ) 5.5 :=
    h.active.mono (fun _ => phase_bounds)
  obtain ⟨t,_,w,hw,hx⟩ := isCompact_Icc.tendsto_subseq' he.frequently
  exact aligned_length_range (h.comp hw.tendsto_atTop) hx (hn'.comp hw.tendsto_atTop)

end RunAppend

end Spectrum

noncomputable section Growth

/-! Two-sided growth estimates and the rate of convergence of successive
length ratios. -/
open Real Filter Topology Set
open scoped goldenRatio
namespace RunAppend

theorem L_pos {n : ℕ} (hn : 0 < n) : 0 < lengthR n := by
  unfold lengthR L
  exact_mod_cast lt_of_lt_of_le hn (generation_length n)

theorem length_top : Tendsto L atTop atTop := tendsto_atTop_mono generation_length tendsto_id
theorem lengthR_top : Tendsto lengthR atTop atTop := tendsto_natCast_atTop_atTop.comp length_top

theorem shape_lipschitz (x y : ℝ) : |shape y-shape x| ≤ |y-x| := by
  rw [shape,shape,← mul_sub,sub_sub_sub_cancel_left,abs_mul,
    abs_of_pos (by positivity : (0:ℝ) < 2/√5),abs_sub_comm]
  exact (mul_le_of_le_one_left (abs_nonneg _) factor_bounds.2).trans (Φ_lipschitz x y)

theorem Active.step {n k : ℕ} (h : Active n k) (hu : 10*n < 54*2^k) :
    Active (n+1) k := by
  have := h.size
  obtain ⟨hk,h₁,_⟩ := h
  exact ⟨hk,by omega,by omega⟩

theorem peak_step {n k : ℕ} (h : Active n k) :
    peak (n+1) k = peak n k + 1/(σ*√((2:ℝ)^k)) := by
  rw [peak,peak,show n+1-birth k=n-birth k+1 by have := h.time.1; omega,Y_step]
  push_cast
  rfl

theorem scaled_delta {n k : ℕ} (h : Active n k) (hu : 10*n < 54*2^k) :
    |scaledL (n+1) k - scaledL n k| ≤ (2*profileLConst+1)/√((2:ℝ)^k) := by
  have h₁ := length_profile h
  have h₂ := length_profile (h.step hu)
  have h₃ := shape_lipschitz (peak n k) (peak (n+1) k)
  rw [peak_step h,add_sub_cancel_left,abs_of_pos (by have := sigma_pos; positivity : 0 < 1/(σ*√((2:ℝ)^k)))] at h₃
  rw [peak_step h] at h₂
  have h₄ : 1/(σ*√((2:ℝ)^k)) ≤ 1/√((2:ℝ)^k) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact le_mul_of_one_le_left (by positivity) (by linarith [sigma_bounds.1])
  rw [add_div,mul_div_assoc]
  simp only [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

theorem ample : ∀ᶠ k : ℕ in atTop,
    profileLConst / √((2:ℝ)^k) ≤ 1/2 ∧ profileFConst / √((2:ℝ)^k) ≤ 1 := by
  exact ((root_top.const_div_atTop profileLConst).eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
    ((root_top.const_div_atTop profileFConst).eventually (ge_mem_nhds zero_lt_one))

theorem scaled_bounds : ∀ᶠ n : ℕ in atTop,
    scaledL n (scale n) ∈ Icc (1/2:ℝ) 4 ∧
    √((2:ℝ)^(scale n)) * scaledF n (scale n) ≤ 3 := by
  filter_upwards [scale_top.eventually ample,eventually_ge_atTop 700] with n hn h
  have hs := (select_scale h).1
  have hl := abs_le.mp (length_profile hs)
  have hf := abs_le.mp (fives_profile hs)
  have hx := shape_bounds (peak n (scale n))
  have hy := (gaussian_bounds (peak n (scale n))).1
  exact ⟨⟨by linarith,by linarith⟩, by linarith⟩

theorem growth_bounds :
    ∀ᶠ n in atTop, normL n ∈ Icc (1/2:ℝ) (6^α*4) := by
  filter_upwards [scaled_bounds,eventually_ge_atTop 700] with n hn h
  have hx := phase_bounds (select_scale h).1
  rw [normL_eq n (scale n)]
  have hp : 1 ≤ phaseX n (scale n)^α :=
    one_le_rpow (by linarith [hx.1]) alpha_pos.le
  have hh : 0 ≤ scaledL n (scale n) := by linarith [hn.1.1]
  refine ⟨hn.1.1.trans (le_mul_of_one_le_left hh hp),?_⟩
  exact mul_le_mul (rpow_le_rpow (by linarith [hx.1]) (by linarith [hx.2]) alpha_pos.le)
    hn.1.2 hh (by positivity)

theorem root_ratio {n k : ℕ} (h : Active n k) : √(n:ℝ) ≤ 3 * √((2:ℝ)^k) := by
  have ht : (n:ℝ) ≤ 9 * (2:ℝ)^k := by exact_mod_cast (by have := h.2; omega : n ≤ 9*2^k)
  rw [sqrt_le_left (by positivity),mul_pow, sq_sqrt (by positivity)]
  norm_num; exact ht

theorem scaled_ratio {n k : ℕ} (hn : 0 < n) : lengthR (n+1)/lengthR n =
    φ * (scaledL (n+1) k / scaledL n k) := by
  have hx := L_pos hn
  have hp := goldenRatio_pos
  rw [scaledL,scaledL,pow_succ,ρ]
  field_simp

def ratioC := 12*(2*profileLConst+1)
theorem ratioC_pos : 0 < ratioC := by
  have := profileLConst_pos; unfold ratioC; positivity

theorem length_ratio_rate :
    ∀ᶠ n : ℕ in atTop, |lengthR (n+1)/lengthR n - φ| ≤ ratioC / √(n:ℝ) := by
  filter_upwards [scaled_bounds,eventually_ge_atTop 700] with n h h₁
  obtain ⟨ha,hb⟩ := select_scale h₁
  let k := scale n
  have hp : 0 < scaledL n k := lt_of_lt_of_le (by norm_num) h.1.1
  have hu : 1/2 ≤ scaledL n k := h.1.1
  have he := scaled_delta ha hb
  have hm : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ht := root_ratio ha
  have hg := profileLConst_pos
  rw [scaled_ratio (k:=k) (by omega), ←mul_sub_one,div_sub_one hp.ne',abs_mul,
    abs_of_pos goldenRatio_pos,abs_div,abs_of_pos hp]
  calc
    _ ≤ 2 * (((2*profileLConst+1)/√((2:ℝ)^k))/(1/2)) := by
      exact mul_le_mul goldenRatio_lt_two.le (div_le_div₀ (by positivity) he (by norm_num) hu)
        (by positivity) (by norm_num)
    _ = 4*(2*profileLConst+1)/√((2:ℝ)^k) := by ring
    _ ≤ _ := by
      unfold ratioC
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      change √(n:ℝ) ≤ 3 * √((2:ℝ)^k) at ht
      nlinarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4*(2*profileLConst+1))]

theorem length_ratio : Tendsto (fun n => lengthR (n+1)/lengthR n) atTop (𝓝 φ) :=
  const_approach length_ratio_rate
    ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _)

theorem fives_fraction_cap :
    ∀ᶠ n : ℕ in atTop, √(n:ℝ)*F n ≤ 18 * lengthR n := by
  filter_upwards [scaled_bounds,eventually_ge_atTop 700] with n hn h
  let k := scale n
  have hs : 0 ≤ scaledF n k :=
    mul_nonneg (pow_nonneg goldenRatio_pos.le _) (mul_nonneg (pow_nonneg rho_pos.le _) (F_nn n))
  have he := mul_le_mul_of_nonneg_right (root_ratio (select_scale h).1) hs
  have hz : √(n:ℝ)*scaledF n k ≤ 18 * scaledL n k := by
    unfold k at *
    linarith [hn.1.1, hn.2]
  have := goldenRatio_pos
  have := rho_pos
  apply le_of_mul_le_mul_left _ (by positivity : 0 < φ^k*ρ^n)
  unfold scaledF scaledL at hz
  linarith only [hz]

end RunAppend

end Growth
