module

public import Paper.Ratios

@[expose] public section

/-! The two-scale decomposition is stable under every bounded shift in generation. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
namespace RunAppend

structure Regime (n k : ℕ → ℕ) (t p : ℝ) : Prop where
  gen : Tendsto n atTop atTop
  top : Tendsto k atTop atTop
  phase : t ∈ Icc c (2*c)
  portion : p ∈ Icc (0:ℝ) 1
  aspect : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 t)
  split : Tendsto (fun i => share (n i) (k i)) atTop (𝓝 p)

theorem by_subseq {X : Type*} [TopologicalSpace X] {u : ℕ → X} {x : X}
    (he : ∀ w : ℕ → ℕ, Tendsto w atTop atTop → ∃ v : ℕ → ℕ, Tendsto v atTop atTop ∧
      Tendsto (u ∘ w ∘ v) atTop (𝓝 x)) :
    Tendsto u atTop (𝓝 x) := by
  intro s hs
  change ∀ᶠ i in atTop, u i ∈ s
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose w hw hn using h
  obtain ⟨v,_,hv⟩ := he w (tendsto_atTop_mono hw tendsto_id)
  obtain ⟨i,hi⟩ := (hv.eventually hs).exists
  exact hn (v i) hi

variable {n k : ℕ → ℕ} {t p : ℝ}

theorem extract_regime (hn : Tendsto n atTop atTop) :
    ∃ t p : ℝ, ∃ w : ℕ → ℕ, StrictMono w ∧ Regime (n ∘ w) (indexK ∘ n ∘ w) t p := by
  obtain ⟨t,ht,w,hw,hx⟩ := extract_bracket hn
  obtain ⟨p,hp,v,hv,hs⟩ := isCompact_Icc.tendsto_subseq
    (fun i => share_mem (n (w i)) (indexK (n (w i))))
  have hh := hn.comp (hw.comp hv).tendsto_atTop
  exact ⟨t,p,w ∘ v,hw.comp hv,hh,index_top.comp hh,ht,hp,hx.comp hv.tendsto_atTop,hs⟩

theorem Regime.comp (g : Regime n k t p) {v : ℕ → ℕ} (hv : Tendsto v atTop atTop) :
    Regime (n ∘ v) (k ∘ v) t p :=
  ⟨g.gen.comp hv,g.top.comp hv,g.phase,g.portion,g.aspect.comp hv,g.split.comp hv⟩

theorem Regime.low (g : Regime n k t p) : 1 < t := by linarith [c_bounds.1,g.phase.1]
theorem Regime.half (g : Regime n k t p) : 1 < t/2 := by linarith [c_bounds.1,g.phase.1]
theorem Regime.w₁ (g : Regime n k t p) : wt t ∈ Icc (1/2:ℝ) (9/10) :=
  wt_mem g.low (by linarith [g.phase.2,c_bounds.2])
theorem Regime.w₂ (g : Regime n k t p) : wt (t/2) ∈ Icc (1/2:ℝ) (9/10) :=
  wt_mem g.half (by linarith [g.phase.2,c_bounds.2])
theorem Regime.top' (g : Regime n k t p) : Tendsto (fun i => k i+1) atTop atTop :=
  (tendsto_add_atTop_nat 1).comp g.top

theorem regime_left (hn : Tendsto n atTop atTop) (hk : Tendsto k atTop atTop)
    (hl : c ≤ t) (hu : t < crossing)
    (hx : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 t)) :
    Regime n k t 1 := by
  have ht : 1 < t/2 := by linarith [c_bounds.1]
  have h := ratio_winner hn (fun i => scaleB_pos (n i) (k i+1))
    (fun i => scaleB_pos (n i) (k i))
    (scale_rate hn ((tendsto_add_atTop_nat 1).comp hk) ht (phase_half hx))
    (scale_rate hn hk (by linarith) hx) (crossing_left hl hu)
  refine ⟨hn,hk,⟨hl,(hu.trans crossing_window.2).le⟩,⟨zero_le_one,le_rfl⟩,hx,?_⟩
  have he := h.const_sub 1
  rw [sub_zero] at he
  refine he.congr fun i => ?_
  rw [add_comm (scaleB (n i) (k i+1))]
  change 1 - scaleB (n i) (k i+1)/pairSum (n i) (k i) = _
  rw [←share_other,sub_sub_cancel]

theorem regime_right (hn : Tendsto n atTop atTop) (hk : Tendsto k atTop atTop)
    (hl : crossing < t) (hu : t ≤ 2*c)
    (hx : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 t)) :
    Regime n k t 0 := by
  have ht : 1 < t/2 := by linarith [crossing_bounds.1]
  refine ⟨hn,hk,⟨(crossing_window.1.trans hl).le,hu⟩,⟨le_rfl,zero_le_one⟩,hx,?_⟩
  exact ratio_winner hn (fun i => scaleB_pos (n i) (k i))
    (fun i => scaleB_pos (n i) (k i+1)) (scale_rate hn hk (by linarith) hx)
    (scale_rate hn ((tendsto_add_atTop_nat 1).comp hk) ht (phase_half hx))
    (crossing_right hl hu)

theorem Regime.left (g : Regime n k t p) (h : t < crossing) : p = 1 :=
  tendsto_nhds_unique g.split (regime_left g.gen g.top g.phase.1 h g.aspect).split

theorem Regime.right (g : Regime n k t p) (h : crossing < t) : p = 0 :=
  tendsto_nhds_unique g.split (regime_right g.gen g.top h g.phase.2 g.aspect).split

theorem Regime.approx (g : Regime n k t p) :
    Tendsto (fun i => F (n i)/pairSum (n i) (k i)) atTop (𝓝 1) :=
  pair_approx g.gen (wide_of_phase g.top g.phase g.aspect)

theorem Regime.shift (g : Regime n k t p) (a h : ℕ) :
    Tendsto (fun i => F (n i-h+a)/F (n i)) atTop
      (𝓝 (p*(wt t^h/wt t^a) + (1-p)*(wt (t/2)^h/wt (t/2)^a))) := by
  have hn := (tendsto_add_atTop_nat a).comp (top_rewind g.gen h)
  have hu := phase_advance g.top (phase_rewind g.gen g.top g.aspect h) a
  have he := pair_approx hn (wide_of_phase g.top g.phase hu)
  have hb := ((g.split.mul (scale_shift g.gen g.top g.low g.aspect a h)).add
    ((g.split.const_sub 1).mul (scale_shift g.gen g.top' g.half (phase_half g.aspect) a h)))
  have hc := (he.mul hb).div g.approx one_ne_zero
  rw [one_mul,div_one] at hc
  refine hc.congr' ?_
  filter_upwards [g.gen.eventually F_positive] with i hi
  simp only [Pi.div_apply,Function.comp_apply,share_other]
  have ha := pairSum_pos (n i-h+a) (k i)
  have hb := pairSum_pos (n i) (k i)
  have h₁ := scaleB_pos (n i) (k i)
  have h₂ := scaleB_pos (n i) (k i+1)
  unfold share
  field_simp
  unfold pairSum
  ring

theorem Regime.back (g : Regime n k t p) (h : ℕ) :
    Tendsto (fun i => F (n i-h)/F (n i)) atTop
      (𝓝 (p*wt t^h + (1-p)*wt (t/2)^h)) := by
  simpa using g.shift 0 h

end RunAppend
