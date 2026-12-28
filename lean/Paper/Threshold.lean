module

public import Paper.Frequencies
public import Paper.Transition

@[expose] public section

noncomputable section Critical

/-! Measuring the window by the length of the observed prefix alone. -/
open Real Filter Topology Set
open scoped goldenRatio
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

end Critical

noncomputable section CriticalSize

/-! Explicit integer window lengths at any prescribed point of the critical scale. -/
open Real Filter Topology Set
open scoped goldenRatio
namespace RunAppend

def criticalSize (u : ℝ) (N : ℕ) := ⌊φ^(u*√(timeN N))⌋₊

variable {u : ℝ}

theorem criticalSize_pos (hu : 0 ≤ u) (N : ℕ) : 0 < criticalSize u N :=
  Nat.le_floor (by push_cast; exact one_le_rpow one_lt_goldenRatio.le (mul_nonneg hu (sqrt_nonneg _)))

theorem criticalSize_small (u : ℝ) : ∀ᶠ N in atTop, 4*criticalSize u N ≤ N := by
  filter_upwards [eventually_ge_atTop 16,
    (tendsto_sqrt_atTop.comp time_top).eventually (eventually_ge_atTop (2*u)),
    time_top.eventually (eventually_ge_atTop 0)] with N hn he hp
  have hi : 2*u ≤ √(timeN N) := he
  have hl : 2*(u*√(timeN N)) ≤ timeN N := by
    nlinarith [sq_sqrt hp,mul_le_mul_of_nonneg_right hi (sqrt_nonneg (timeN N))]
  have hh : (criticalSize u N:ℝ)^2 ≤ N := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.floor_le (rpow_nonneg goldenRatio_pos.le _)) 2).trans ?_
    rw [←rpow_mul_natCast goldenRatio_pos.le,←time_power (by omega : 0 < N)]
    apply rpow_le_rpow_of_exponent_le one_lt_goldenRatio.le
    push_cast; linarith
  have ht : (16:ℝ) ≤ N := by exact_mod_cast hn
  exact_mod_cast (by nlinarith [sq_nonneg ((criticalSize u N:ℝ)-4)]
    : 4*(criticalSize u N:ℝ) ≤ N)

theorem criticalSize_valid (hu : 0 ≤ u) :
    ∀ᶠ N in atTop, 0 < criticalSize u N ∧ criticalSize u N ≤ N :=
  (criticalSize_small u).mono fun N hn => ⟨criticalSize_pos hu N,by omega⟩

theorem criticalSize_scale (hu : 0 ≤ u) :
    Tendsto (fun N => logWidth N (criticalSize u N)) atTop (𝓝 u) := by
  refine const_approach ?_ ((tendsto_sqrt_atTop.comp time_top).const_div_atTop (logb φ 2))
  filter_upwards [time_top.eventually (eventually_gt_atTop 0)] with N hn
  have hh := criticalSize_pos hu N
  have hp := goldenRatio_pos
  have hr := rpow_pos_of_pos hp (u*√(timeN N))
  have hl : (criticalSize u N:ℝ) ≤ φ^(u*√(timeN N)) := Nat.floor_le hr.le
  have hc : (1:ℝ) ≤ criticalSize u N := by exact_mod_cast hh
  have he : φ^(u*√(timeN N)) ≤ 2*criticalSize u N := by
    have hd : φ^(u*√(timeN N)) < (criticalSize u N:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have h₁ := logb_le_logb_of_le one_lt_goldenRatio (by positivity) hl
  have h₂ := logb_le_logb_of_le one_lt_goldenRatio hr he
  rw [logb_mul (by norm_num) (by positivity)] at h₂
  rw [logb_rpow_eq_mul_logb_of_pos hp,logb_self_eq_one one_lt_goldenRatio,mul_one] at h₁ h₂
  change |timeN (criticalSize u N)/√(timeN N)-u| ≤ logb φ 2/√(timeN N)
  rw [div_sub' (by positivity),abs_div,abs_of_pos (sqrt_pos.mpr hn)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold timeN at *
  rw [abs_le]
  constructor <;> linarith [logb_nonneg one_lt_goldenRatio (show (1:ℝ) ≤ 2 by norm_num)]

theorem critical_example (hu : 0 < u) (y : ℝ) :
    mismatch y (u*√c) ∈ Ioo (0:ℝ) 1 ∧
    Tendsto (fun k => TV (peakPrefix y k) (criticalSize u (peakPrefix y k))) atTop
      (𝓝 (mismatch y (u*√c))) ∧
    Tendsto (fun k => seeFive (peakPrefix y k) (criticalSize u (peakPrefix y k))) atTop
      (𝓝 (mismatch y (u*√c))) :=
  ⟨mismatch_mem _ (mul_pos hu (sqrt_pos.mpr c_pos)),
    critical_windows (criticalSize_valid hu.le) (criticalSize_scale hu.le) y⟩

end RunAppend

end CriticalSize

noncomputable section Longer

/-! Monotonicity for ordinary windows, including both ends of the
word. Every nonempty set of avoiding starts loses at least one start
at the next length, unless the new count is already zero. -/
open Real Filter Topology
open scoped goldenRatio
namespace RunAppend
open Finset

open scoped Classical in
def clearStarts (s : ℕ) (x : Word) :=
  (range (samples s x)).filter (fun i => window x s i ∈ avoid)

theorem clearStarts_count (s : ℕ) (x : Word) :
    ordinary s avoid x = ((clearStarts s x).card:ℝ) := by
  classical
  rw [ordinary,startsIn,clearStarts]
  simp only [testWord,sum_boole]

theorem clearStarts_step (s : ℕ) (x : Word) (i : ℕ) (hi : i ∈ clearStarts (s+1) x) :
    i ∈ clearStarts s x ∧ i+1 ∈ clearStarts s x := by
  simp only [clearStarts,mem_filter,mem_range,samples] at hi ⊢
  have hl : (window x (s+1) i).take s = window x s i := by
    rw [window,window,List.take_take,min_eq_left (by omega)]
  have hr : (window x (s+1) i).drop 1 = window x s (i+1) := by
    rw [window,window,List.drop_take,List.drop_drop,Nat.add_sub_cancel]
  refine ⟨⟨by omega,?_⟩,⟨by omega,?_⟩⟩
  · rw [←hl]
    exact fun he => hi.2 (List.mem_of_mem_take he)
  · rw [←hr]
    exact fun he => hi.2 (List.mem_of_mem_drop he)

theorem clearStarts_loss (s : ℕ) (x : Word) (h : (clearStarts (s+1) x).Nonempty) :
    ordinary (s+1) avoid x + 1 ≤ ordinary s avoid x := by
  have hl : clearStarts (s+1) x ⊆ clearStarts s x :=
    fun i hi => (clearStarts_step _ _ _ hi).1
  have hh : clearStarts (s+1) x ⊂ clearStarts s x := by
    let b := clearStarts (s+1) x
    refine (ssubset_iff_of_subset hl).mpr
      ⟨b.max' h+1,(clearStarts_step _ _ _ (max'_mem b h)).2,?_⟩
    intro hi
    have he : b.max' h + 1 ≤ b.max' h := le_max' b _ hi
    omega
  rw [clearStarts_count,clearStarts_count]
  exact_mod_cast (Nat.succ_le_of_lt (card_lt_card hh))

theorem avoid_antitone (x : Word) : Antitone (fun s => empirical s avoid x) := by
  classical
  apply antitone_nat_of_succ_le
  intro s
  by_cases h : (clearStarts (s+1) x).Nonempty
  · have hp : 0 < samples (s+1) x := by
      obtain ⟨i,hi⟩ := h
      exact (Nat.zero_le i).trans_lt (mem_range.mp (mem_filter.mp hi).1)
    have he : (samples s x:ℝ) = (samples (s+1) x:ℝ)+1 := by
      exact_mod_cast (by unfold samples at *; omega : samples s x = samples (s+1) x+1)
    rw [empirical,empirical,he,div_le_div_iff₀ (by positivity) (by positivity)]
    have hm : ordinary (s+1) avoid x ≤ (samples (s+1) x:ℝ) :=
      (sum_test _ (window x (s+1)) _).2
    linarith [mul_le_mul_of_nonneg_right (clearStarts_loss s x h)
      (Nat.cast_nonneg (α:=ℝ) (samples (s+1) x))]
  · rw [empirical,clearStarts_count,not_nonempty_iff_eq_empty.mp h,card_empty,
      Nat.cast_zero,zero_div]
    exact (empirical_mem _ _ _).1

theorem seeFive_mono (N : ℕ) : Monotone (seeFive N) :=
  fun _ _ h => sub_le_sub_left (avoid_antitone _ h) 1

theorem window_larger {N s : ℕ} (hs : 0 < s) {u : ℝ} (h : u ≤ logWidth N s)
    (ht : 0 < timeN N) : criticalSize u N ≤ s := by
  apply Nat.floor_le_of_le
  rw [←time_power hs]
  exact rpow_le_rpow_of_exponent_le one_lt_goldenRatio.le ((le_div_iff₀ (sqrt_pos.mpr ht)).mp h)

end RunAppend

end Longer

noncomputable section Threshold

/-! Sharpness. Larger windows at the peaks are asymptotically
distinguishable with certainty. Monotone growth schedules have an
if and only if criterion, without a regular variation assumption. -/
open Real Filter Topology Set
open scoped goldenRatio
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

end Threshold
