module

public import Paper.Transition
public import Paper.Frequencies

@[expose] public section

/-! Measuring the window by the length of the observed prefix alone. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
namespace RunAppend

def logWidth (N s : ℕ) := timeN s/√(timeN N)

variable {k s N : ℕ → ℕ} {t u y : ℝ}

theorem width_factor (hN : Tendsto N atTop atTop)
    (hx : Tendsto (fun i => phaseX (loc (N i)) (k i)) atTop (𝓝 t)) :
    Tendsto (fun i => √(timeN (N i))/rootM (k i)) atTop (𝓝 (√t)) := by
  have he := (time_loc.comp hN).mul hx
  rw [one_mul] at he
  refine he.sqrt.congr' ?_
  filter_upwards [(loc_top.comp hN).eventually (eventually_gt_atTop 0),
    (time_top.comp hN).eventually (eventually_ge_atTop 0)] with i hi hp
  simp only [Function.comp_apply] at hp hi ⊢
  rw [phaseX,div_mul_div_cancel₀ (by positivity : (loc (N i):ℝ) ≠ 0),sqrt_div hp]
  rfl

theorem width_factor_mul {N : ℕ} (h : 0 < timeN N) (k s : ℕ) :
    logWidth N s * (√(timeN N)/rootM k) = width k s := by
  rw [logWidth,width,div_mul_div_cancel₀ (sqrt_pos.mpr h).ne']

theorem clock_window (g : Aligned (loc ∘ N) k) (hN : Tendsto N atTop atTop)
    (hs : ∀ᶠ i in atTop, 0 < s i)
    (hw : Tendsto (fun i => logWidth (N i) (s i)) atTop (𝓝 u)) :
    Tendsto (fun i => windowError (N i) (s i) (mismatch (peak (loc (N i)) (k i)) (u*√c)))
      atTop (𝓝 0) := by
  apply by_subseq
  intro w h
  obtain ⟨t,_,v,hv,hx⟩ := isCompact_Icc.tendsto_subseq'
    ((g.comp h).active.mono fun _ hi => phase_bounds hi).frequently
  have ht := h.comp hv.tendsto_atTop
  have hN' := hN.comp ht
  have hs' := ht.eventually hs
  have hw' : Tendsto (fun i => width (k (w (v i))) (s (w (v i)))) atTop (𝓝 (u*√t)) := by
    refine ((hw.comp ht).mul (width_factor (k:=k ∘ w ∘ v) hN' hx)).congr' ?_
    filter_upwards [(time_top.comp hN').eventually (eventually_gt_atTop 0)] with i hi
    exact width_factor_mul hi _ _
  have g' := g.comp ht
  refine ⟨v,hv.tendsto_atTop,?_⟩
  by_cases he : t=c
  · subst t
    exact window_limit (s:=s ∘ w ∘ v) (N:=N ∘ w ∘ v) (k:=k ∘ w ∘ v) g' hN' hs' hw'
  · have hm := g'.off_curve hx he (u*√c)
    have hl := g'.off_curve hx he (u*√t)
    have hh := (window_limit (s:=s ∘ w ∘ v) (N:=N ∘ w ∘ v) (k:=k ∘ w ∘ v)
      g' hN' hs' hw').add (hm.sub hl).abs
    rw [sub_zero,abs_zero,add_zero] at hh
    refine approach_zero (Eventually.of_forall fun i => ?_) hh
    simp only [Function.comp_apply,abs_of_nonneg (windowError_nn _ _ _)]
    exact windowError_shift _ _ _ _

theorem mismatch_x_cont (z : ℝ) : Continuous (fun y => mismatch y z) :=
  by
    have hp : Continuous (fun y : ℝ => (y,z)) := continuous_id.prodMk continuous_const
    have hh := mismatch_cont.comp hp
    simp only [Function.comp_def] at hh
    exact hh

theorem critical_at_peak (g : Aligned (loc ∘ N) k) (hN : Tendsto N atTop atTop)
    (hs : ∀ᶠ i in atTop, 0 < s i)
    (hw : Tendsto (fun i => logWidth (N i) (s i)) atTop (𝓝 u))
    (hy : Tendsto (fun i => peak (loc (N i)) (k i)) atTop (𝓝 y)) :
    Tendsto (fun i => TV (N i) (s i)) atTop (𝓝 (mismatch y (u*√c))) ∧
    Tendsto (fun i => seeFive (N i) (s i)) atTop (𝓝 (mismatch y (u*√c))) := by
  have hc : Tendsto (fun i => mismatch (peak (loc (N i)) (k i)) (u*√c)) atTop
      (𝓝 (mismatch y (u*√c))) :=
    by
      have hh := ((mismatch_x_cont (u*√c)).continuousAt (x:=y)).tendsto.comp hy
      simp only [Function.comp_def] at hh
      exact hh
  have he := clock_window g hN hs hw
  exact ⟨approach (.of_forall fun i => (windowError_bounds _ _ _).1) he hc,
    approach (.of_forall fun i => (windowError_bounds _ _ _).2) he hc⟩

def peakPrefix (y : ℝ) (k : ℕ) := L (roundCenter y k)

theorem peakPrefix_top (y : ℝ) : Tendsto (peakPrefix y) atTop atTop :=
  length_top.comp (center_aligned y).gen

theorem peakPrefix_alignment (y : ℝ) : Aligned (loc ∘ peakPrefix y) id := by
  rw [show loc ∘ peakPrefix y = roundCenter y from funext fun _ => loc_full _]
  exact center_aligned y

theorem peakPrefix_y (y : ℝ) :
    Tendsto (fun k => peak (loc (peakPrefix y k)) k) atTop (𝓝 y) := by
  simpa only [peakPrefix,loc_full] using! center_limit y

theorem critical_windows (hs : ∀ᶠ N in atTop, 0 < s N ∧ s N ≤ N)
    (hw : Tendsto (fun N => logWidth N (s N)) atTop (𝓝 u)) (y : ℝ) :
    Tendsto (fun k => TV (peakPrefix y k) (s (peakPrefix y k))) atTop
      (𝓝 (mismatch y (u*√c))) ∧
    Tendsto (fun k => seeFive (peakPrefix y k) (s (peakPrefix y k))) atTop
      (𝓝 (mismatch y (u*√c))) :=
  critical_at_peak (s:=s ∘ peakPrefix y) (peakPrefix_alignment y) (peakPrefix_top y)
    ((peakPrefix_top y).eventually (hs.mono fun _ h => h.1))
    (hw.comp (peakPrefix_top y)) (peakPrefix_y y)

theorem growing_windows_sharp (hs : ∀ᶠ N in atTop, 0 < s N ∧ s N ≤ N)
    (hw : Tendsto (fun N => logWidth N (s N)) atTop (𝓝 0)) :
    Tendsto (fun N => TV N (s N)) atTop (𝓝 0) := by
  have he := clock_window (s:=s) (N:=id) (Aligned.select loc_top) tendsto_id
    (hs.mono fun _ h => h.1) hw
  refine approach_zero (Eventually.of_forall fun i => ?_) he
  have hh := (windowError_bounds i (s i) (mismatch (peak (loc i) (scale (loc i))) (0*√c))).1
  rw [zero_mul,mismatch_zero,sub_zero] at hh
  rw [zero_mul,mismatch_zero]
  exact hh

end RunAppend
