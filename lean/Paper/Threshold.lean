module

public import Paper.Longer

@[expose] public section

/-! Sharpness. Larger windows at the peaks are asymptotically
distinguishable with certainty. Monotone growth schedules have an
if and only if criterion, without a regular variation assumption. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
namespace RunAppend

variable {N s k : ℕ → ℕ} {y : ℝ}

theorem supercritical_at_peak (g : Aligned (loc ∘ N) k) (hN : Tendsto N atTop atTop)
    (hs : ∀ᶠ i in atTop, 0 < s i ∧ s i ≤ N i)
    (hy : Tendsto (fun i => peak (loc (N i)) (k i)) atTop (𝓝 y))
    (hw : Tendsto (fun i => logWidth (N i) (s i)) atTop atTop) :
    Tendsto (fun i => TV (N i) (s i)) atTop (𝓝 1) ∧
    Tendsto (fun i => seeFive (N i) (s i)) atTop (𝓝 1) := by
  have he : Tendsto (fun i => seeFive (N i) (s i)) atTop (𝓝 1) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      have hm := (mismatch_top y).comp (tendsto_id.atTop_mul_const (sqrt_pos.mpr c_pos))
      obtain ⟨u,hu,hh⟩ := ((eventually_ge_atTop 0).and (hm.eventually (lt_mem_nhds ha))).exists
      have hf := (critical_at_peak (s:=criticalSize u ∘ N) g hN
        (.of_forall fun _ => criticalSize_pos hu _) ((criticalSize_scale hu).comp hN) hy).2
      filter_upwards [hf.eventually (lt_mem_nhds hh),hw.eventually (eventually_ge_atTop u),
        hs,(time_top.comp hN).eventually (eventually_gt_atTop 0)] with i hi hl hs ht
      exact hi.trans_le (seeFive_mono _ (window_larger hs.1 hl ht))
    · exact fun _ ha => .of_forall fun _ =>
        ((seeFive_le _ _).2.trans (TV_mem _ _).2).trans_lt ha
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le he tendsto_const_nhds
    (fun _ => (seeFive_le _ _).2) (fun _ => (TV_mem _ _).2),he⟩

def nextScale (N : ℕ) := scale (loc N)+1
def nextPeak (N : ℕ) := peakPrefix 0 (nextScale N)

theorem nextScale_top : Tendsto nextScale atTop atTop :=
  (tendsto_add_atTop_nat 1).comp (scale_top.comp loc_top)

theorem nextPeak_top : Tendsto nextPeak atTop atTop :=
  (peakPrefix_top 0).comp nextScale_top

theorem nextPeak_bounds :
    ∀ᶠ N in atTop, N ≤ nextPeak N ∧ 0 < timeN N ∧ 0 < timeN (nextPeak N) ∧
      √(timeN (nextPeak N)) ≤ 5*√(timeN N) := by
  have hc := (center_phase 0).eventually (Ioo_mem_nhds
    (show 3 < c by linarith [c_bounds.1]) (show c < 4 by linarith [c_bounds.2]))
  filter_upwards [(Aligned.select loc_top).active,nextScale_top.eventually hc,
    time_loc.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    (time_loc.comp nextPeak_top).eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2)),
    loc_top.eventually (eventually_gt_atTop 0),
    time_top.eventually (eventually_gt_atTop 0),
    (time_top.comp nextPeak_top).eventually (eventually_gt_atTop 0)] with N ha hb hl hu hn hp hq
  have hloc : loc (nextPeak N) = roundCenter 0 (nextScale N) := loc_full _
  have he : loc N ≤ loc (nextPeak N) ∧ loc (nextPeak N) ≤ 4*loc N := by
    rw [phaseX,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)] at hb
    have h₁ : 3*2^(nextScale N) < roundCenter 0 (nextScale N) := by exact_mod_cast hb.1
    have h₂ : roundCenter 0 (nextScale N) < 4*2^(nextScale N) := by exact_mod_cast hb.2
    rw [nextScale,pow_succ] at h₁ h₂
    rw [hloc,nextScale]
    obtain ⟨_,hx,hy⟩ := ha
    omega
  have hh : N ≤ nextPeak N := by
    have hx := L_strict.monotone he.1
    rw [hloc] at hx
    exact (loc_upper N).trans hx
  refine ⟨hh,hp,hq,?_⟩
  have hl' := (le_div_iff₀ (by positivity : (0:ℝ) < loc N)).mp hl
  have hu' := (div_le_iff₀ (by exact_mod_cast hn.trans_le he.1 : (0:ℝ) < loc (nextPeak N))).mp hu
  have hw : (loc (nextPeak N):ℝ) ≤ 4*loc N := by exact_mod_cast he.2
  rw [sqrt_le_iff,mul_pow,sq_sqrt hp.le]
  exact ⟨by positivity,by linarith⟩

theorem seeFive_threshold (hs : ∀ᶠ N in atTop, 0 < s N ∧ s N ≤ N)
    (hm : Monotone s) (hv : Tendsto (fun N => seeFive N (s N)) atTop (𝓝 0)) :
    Tendsto (fun N => logWidth N (s N)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let u := ε/5
  have hu : 0 < u := by unfold u; positivity
  have hh := ((critical_example hu 0).2.2).comp nextScale_top
  have hl := (hv.comp nextPeak_top).eventually_lt hh (critical_example hu 0).1.1
  filter_upwards [hs,nextPeak_bounds,hl] with N hs hb hl
  obtain ⟨hN,hp,hq,hb⟩ := hb
  have hx : 0 ≤ logWidth N (s N) := div_nonneg (time_nonneg hs.1) (sqrt_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hx]
  by_contra! he
  have hc : u ≤ logWidth (nextPeak N) (s (nextPeak N)) := by
    rw [logWidth,le_div_iff₀ (sqrt_pos.mpr hq)]
    have ha := (le_div_iff₀ (sqrt_pos.mpr hp)).mp he
    refine le_trans ?_ (time_mono hs.1 (hm hN))
    unfold u
    linarith [mul_le_mul_of_nonneg_left hb hε.le]
  exact (not_le_of_gt hl) (seeFive_mono _ (window_larger (hs.1.trans_le (hm hN)) hc hq))

/-- A sharp criterion for every nondecreasing, eventually valid schedule. -/
theorem window_threshold (hs : ∀ᶠ N in atTop, 0 < s N ∧ s N ≤ N)
    (hm : Monotone s) :
    Tendsto (fun N => TV N (s N)) atTop (𝓝 0) ↔
      Tendsto (fun N => logWidth N (s N)) atTop (𝓝 0) := by
  refine ⟨fun hv => seeFive_threshold hs hm ?_, growing_windows_sharp hs⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
    (fun _ => (seeFive_le _ _).1) (fun _ => (seeFive_le _ _).2)

end RunAppend
