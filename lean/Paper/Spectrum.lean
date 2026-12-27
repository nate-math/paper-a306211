module

public import Paper.Limits

@[expose] public section

/-! All subsequential limits of the normalized generation lengths. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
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
