module

public import Paper.OffWindows

@[expose] public section

/-! The critical window theorem, uniform over all prefixes and over
compact intervals of normalized logarithmic width. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
namespace RunAppend

variable {k s N n : ℕ → ℕ} {x z : ℝ}

theorem Aligned.off_curve (g : Aligned n k)
    (hx : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 x)) (he : x ≠ c) (z : ℝ) :
    Tendsto (fun i => mismatch (peak (n i) (k i)) z) atTop (𝓝 0) := by
  obtain ⟨v,hv,h⟩ : ∃ v ∈ Icc (0:ℝ) 1, ∀ d : ℝ,
      Tendsto (fun i => Φ (peak (n i) (k i)+d)) atTop (𝓝 v) := by
    rcases he.lt_or_gt with hl|hl
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,fun d =>
        Φ_bot.comp (tendsto_atBot_add_const_right _ d (g.below hx hl))⟩
    · exact ⟨1,⟨zero_le_one,le_rfl⟩,fun d =>
        Φ_top.comp (tendsto_atTop_add_const_right _ d (g.above hx hl))⟩
  have hm := ((((h (τ*z/σ)).const_sub 1).const_mul τ).add
    ((h (-(z/σ))).const_mul φ)).const_mul (2/√5)
  rw [show τ*(1-v)+φ*v=τ-v by rw [tau_eq]; ring] at hm
  have hp := ((h 0).const_sub τ).const_mul (2/√5)
  simp only [add_zero] at hp
  have hd : 0 < 2/√5 * (τ-v) := mul_pos (by positivity) (by linarith [hv.2,tau_bounds.1])
  have hh := (hm.div hp hd.ne').const_sub 1
  rw [div_self hd.ne',sub_self] at hh
  exact hh.congr fun i => by simp only [mismatch,retainedMass,passMass,shape,sub_eq_add_neg,Pi.div_apply]

theorem window_centered_or_off (g : Aligned (loc ∘ N) k) (hN : Tendsto N atTop atTop)
    (hs : ∀ᶠ i in atTop, 0 < s i)
    (hw : Tendsto (fun i => width (k i) (s i)) atTop (𝓝 z))
    (hx : Tendsto (fun i => phaseX (loc (N i)) (k i)) atTop (𝓝 x)) :
    Tendsto (fun i => windowError (N i) (s i) (mismatch (peak (loc (N i)) (k i)) z))
      atTop (𝓝 0) := by
  by_cases he : x = c
  · subst x
    have hg : WindowSeq (loc ∘ N) k s z := ⟨⟨g,hx⟩,hs,hw⟩
    exact hg.prefix_limit (show (0:ℝ) < 1/2 by norm_num) (.of_forall fun i => loc_upper _)
      ((hN.eventually phase_part).mono fun _ hi => hi.1)
  · have hm := g.off_curve hx he z
    have ht := TV_off g hN hs hw hx he
    have hf : Tendsto (fun i => seeFive (N i) (s i)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ => (seeFive_le _ _).1) (fun _ => (seeFive_le _ _).2)
    have hh := (hm.sub hf).max (ht.sub hm)
    rw [sub_zero,max_self] at hh
    exact hh

theorem window_limit (g : Aligned (loc ∘ N) k) (hN : Tendsto N atTop atTop)
    (hs : ∀ᶠ i in atTop, 0 < s i)
    (hw : Tendsto (fun i => width (k i) (s i)) atTop (𝓝 z)) :
    Tendsto (fun i => windowError (N i) (s i) (mismatch (peak (loc (N i)) (k i)) z))
      atTop (𝓝 0) := by
  apply by_subseq
  intro w hw'
  have hx := (g.comp hw').active.mono fun _ hi => phase_bounds hi
  obtain ⟨x,_,v,hv,he⟩ := isCompact_Icc.tendsto_subseq' hx.frequently
  have hl := hw'.comp hv.tendsto_atTop
  exact ⟨v,hv.tendsto_atTop,window_centered_or_off (N:=N ∘ w ∘ v) (k:=k ∘ w ∘ v)
    (s:=s ∘ w ∘ v) (g.comp hl) (hN.comp hl) (hl.eventually hs) (hw.comp hl) he⟩

theorem window_drift (g : Aligned (loc ∘ N) k) (hN : Tendsto N atTop atTop)
    (hs : ∀ᶠ i in atTop, 0 < s i)
    (hw : Tendsto (fun i => width (k i) (s i)) atTop (𝓝 z)) :
    Tendsto (fun i => windowError (N i) (s i)
      (mismatch (peak (loc (N i)) (k i)) (width (k i) (s i)))) atTop (𝓝 0) := by
  have he := (window_limit g hN hs hw).add ((hw.sub_const z).abs.const_mul 6)
  rw [sub_self,abs_zero,mul_zero,zero_add] at he
  refine approach_zero (Eventually.of_forall fun i => ?_) he
  rw [abs_of_nonneg (windowError_nn _ _ _)]
  exact (windowError_shift _ _ _ _).trans (add_le_add le_rfl (mismatch_lipschitz _ _ _))

theorem aligned_from_active (hn : Tendsto n atTop atTop)
    (ha : ∀ᶠ i in atTop, Active (n i) (k i)) : Aligned n k := by
  refine ⟨tendsto_atTop.2 fun b => ?_,ha⟩
  filter_upwards [hn.eventually (eventually_gt_atTop (55*2^b)),ha] with i hi hh
  by_contra! he
  have hu : 2^(k i) ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide) he.le
  have := hh.2.2
  omega

/-- The same approximation describes total variation and the probability
of seeing a five, even when the endpoint cuts a generation short. -/
theorem window_transition (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ k s : ℕ, Active (loc N) k → 0 < s → s ≤ N → width k s ≤ B →
      let r := mismatch (peak (loc N) k) (width k s)
      r - ε ≤ seeFive N s ∧ TV N s ≤ r + ε := by
  by_contra hh
  rw [eventually_atTop] at hh
  simp only [not_exists,not_forall] at hh
  choose N hN k s hk hs hle hB he using hh
  have hn : Tendsto N atTop atTop := tendsto_atTop_mono hN tendsto_id
  have g : Aligned (loc ∘ N) k := aligned_from_active (loc_top.comp hn) (.of_forall hk)
  have hu (i) : width (k i) (s i) ∈ Icc (0:ℝ) B := ⟨width_nn _ (hs i),hB i⟩
  obtain ⟨z,_,v,hv,hw⟩ := isCompact_Icc.tendsto_subseq hu
  have hc := window_drift (s:=s ∘ v) (N:=N ∘ v) (k:=k ∘ v)
    (g.comp hv.tendsto_atTop) (hn.comp hv.tendsto_atTop) (.of_forall fun i => hs (v i)) hw
  obtain ⟨i,hi⟩ := (hc.eventually (ge_mem_nhds hε)).exists
  exact he (v i) (windowError_le.mp hi)

end RunAppend
