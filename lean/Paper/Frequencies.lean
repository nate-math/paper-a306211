module

public import Paper.AtPeak

@[expose] public section

/-! Pointwise asymptotics at arbitrary prefix lengths. We obtain the
estimates in either the scale variable m or the logarithmic clock. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
namespace RunAppend

def localFreq (S : ℕ → ℝ) (N k : ℕ) := rootM k*S N/N
def freq (S : ℕ → ℝ) (N : ℕ) := √(timeN N)*S N/N
def freqError (S : ℕ → ℝ) (a : ℝ) (N k : ℕ) :=
  let y := peak (loc N) k
  |localFreq S N k-a*bump y| + |freq S N-a*scaledBump y|

structure LetterStat (S : ℕ → ℝ) (a : ℝ) : Prop where
  bounded : ∀ {N n k : ℕ → ℕ} {x t p : ℝ}, Regime n k t p →
    (∀ᶠ i in atTop, N i ≤ L (n i)) →
    Tendsto (fun i => part (N i) (n i)) atTop (𝓝 x) →
      ∃ u, Tendsto (fun i => S (N i)/F (n i)) atTop (𝓝 u)
  central : ∀ {N n k : ℕ → ℕ} {x y : ℝ}, Aligned n k →
    Tendsto (fun i => peak (n i) (k i)) atTop (𝓝 y) →
    (∀ᶠ i in atTop, N i ≤ L (n i)) → x ∈ Icc (0:ℝ) 1 →
    Tendsto (fun i => part (N i) (n i)) atTop (𝓝 x) →
      Tendsto (fun i => S (N i)/F (n i)) atTop (𝓝 (a*x))

theorem five_stat : LetterStat Fstar 1 := by
  constructor
  · exact fun g hc hx => ⟨_,(g.positions hc hx).1⟩
  · intro N n k x y h hy hc hxx hx
    rw [one_mul]; exact (h.peak_positions hy hc hxx hx).1

theorem three_stat : LetterStat deficit (1+response ρ) :=
  ⟨fun g hc hx => ⟨_,(g.positions hc hx).2.1⟩,
   fun g hy hc hxx hx => (g.peak_positions hy hc hxx hx).2.1⟩

theorem one_stat : LetterStat excess (response ρ) :=
  ⟨fun g hc hx => ⟨_,(g.positions hc hx).2.2⟩,
   fun g hy hc hxx hx => (g.peak_positions hy hc hxx hx).2.2⟩

variable {S : ℕ → ℝ} {a x y z t u : ℝ} {N n k : ℕ → ℕ}

theorem localFreq_limit (hn : Tendsto n atTop atTop) (hx : 0 < x)
    (hp : Tendsto (fun i => part (N i) (n i)) atTop (𝓝 x))
    (h : Tendsto (fun i => heightF (n i) (k i)) atTop (𝓝 z))
    (hu : Tendsto (fun i => S (N i)/F (n i)) atTop (𝓝 u)) :
    Tendsto (fun i => localFreq S (N i) (k i)) atTop (𝓝 (z*u/x)) := by
  refine ((h.mul hu).div hp hx.ne').congr' ?_
  filter_upwards [hn.eventually F_positive,hn.eventually (eventually_gt_atTop 0)] with i hi hl
  have hh := L_pos hl
  simp only [Pi.div_apply,heightF,part,localFreq]
  rw [div_mul_div_comm, mul_assoc,div_div_eq_mul_div]
  field_simp

theorem freq_limit (hn : Tendsto N atTop atTop)
    (ht : Tendsto (fun i => phaseX (loc (N i)) (k i)) atTop (𝓝 t))
    (hz : Tendsto (fun i => localFreq S (N i) (k i)) atTop (𝓝 z)) :
    Tendsto (fun i => freq S (N i)) atTop (𝓝 (√t*z)) := by
  have he := (time_loc.comp hn).mul ht
  rw [one_mul] at he
  refine (he.sqrt.mul hz).congr' ?_
  filter_upwards [(loc_top.comp hn).eventually (eventually_gt_atTop 0),
    (time_top.comp hn).eventually (eventually_ge_atTop 0)] with i hi hp
  simp only [Function.comp_apply] at hp hi ⊢
  rw [phaseX,div_mul_div_cancel₀ (by positivity : (loc (N i):ℝ) ≠ 0),
    sqrt_div hp,localFreq,freq,rootM]
  field_simp

theorem LetterStat.at_peak (g : LetterStat S a) (hn : Tendsto N atTop atTop)
    (h : Aligned (loc ∘ N) k)
    (hy : Tendsto (fun i => peak (loc (N i)) (k i)) atTop (𝓝 y))
    (hp : Tendsto (fun i => part (N i) (loc (N i))) atTop (𝓝 x))
    (hx : x ∈ Icc (1/2:ℝ) 1) :
    Tendsto (fun i => freqError S a (N i) (k i)) atTop (𝓝 0) := by
  have h₀ : 0 < x := by linarith [hx.1]
  have hu := g.central (N:=N) h hy (Eventually.of_forall fun i => loc_upper _)
    ⟨h₀.le,hx.2⟩ hp
  have hl := localFreq_limit h.gen h₀ hp (h.peak_height hy) hu
  rw [show bump y * (a*x)/x=a*bump y by field_simp] at hl
  have hf := freq_limit hn (h.central hy) hl
  rw [mul_left_comm] at hf
  have hh := (hl.sub ((bump_cont.continuousAt.tendsto.comp hy).const_mul a)).abs.add
    (hf.sub ((scaledBump_cont.continuousAt.tendsto.comp hy).const_mul a)).abs
  change Tendsto _ _ (𝓝 (|a*bump y-a*bump y|+|a*scaledBump y-a*scaledBump y|)) at hh
  rw [sub_self,sub_self,abs_zero,add_zero] at hh
  exact hh

theorem LetterStat.off_peak (g : LetterStat S a) (hn : Tendsto N atTop atTop)
    (h : Aligned (loc ∘ N) k)
    (hy : Tendsto (fun i => |peak (loc (N i)) (k i)|) atTop atTop)
    (ht : Tendsto (fun i => phaseX (loc (N i)) (k i)) atTop (𝓝 t))
    (hp : Tendsto (fun i => part (N i) (loc (N i))) atTop (𝓝 x)) (hx : 0 < x) :
    Tendsto (fun i => freqError S a (N i) (k i)) atTop (𝓝 0) := by
  refine by_subseq fun w hw => ?_
  obtain ⟨t',p,v,hv,hr⟩ := extract_regime (h.gen.comp hw)
  have he := hw.comp hv.tendsto_atTop
  obtain ⟨u,hu⟩ := g.bounded (N:=N ∘ w ∘ v) hr (Eventually.of_forall (fun _ => loc_upper _))
    (hp.comp he)
  have hl := localFreq_limit hr.gen hx (hp.comp he) ((h.off_height hy).comp he) hu
  rw [zero_mul,zero_div] at hl
  have hf := freq_limit (hn.comp he) (ht.comp he) hl
  rw [mul_zero] at hf
  have hh := (bump_small hy).comp he
  have ha := (hl.sub (hh.const_mul a)).abs.add (hf.sub ((hh.const_mul (√c)).const_mul a)).abs
  simp only [mul_zero,sub_zero,abs_zero,add_zero] at ha
  exact ⟨v,hv.tendsto_atTop,ha⟩

theorem LetterStat.aligned (g : LetterStat S a) (hn : Tendsto N atTop atTop)
    (h : Aligned (loc ∘ N) k) :
    Tendsto (fun i => freqError S a (N i) (k i)) atTop (𝓝 0) := by
  refine by_subseq fun w hw => ?_
  obtain ⟨x,hx,u,hu,hp⟩ := isCompact_Icc.tendsto_subseq'
    ((hn.comp hw).eventually phase_part).frequently
  have hw' := hw.comp hu.tendsto_atTop
  have h' := h.comp hw'
  rcases peak_subseq (fun i => peak (loc (N (w (u i)))) (k (w (u i)))) with ⟨y,v,hv,hy⟩|hy
  · exact ⟨u ∘ v,hu.tendsto_atTop.comp hv,
      g.at_peak (hn.comp (hw'.comp hv)) (h'.comp hv) hy (hp.comp hv) hx⟩
  · obtain ⟨t,_,v,hv,ht⟩ := isCompact_Icc.tendsto_subseq'
      (h'.active.mono (fun _ hi => phase_bounds hi)).frequently
    have hv' := hv.tendsto_atTop
    exact ⟨u ∘ v,hu.tendsto_atTop.comp hv',
      g.off_peak (hn.comp (hw'.comp hv')) (h'.comp hv') (hy.comp hv') ht (hp.comp hv')
        (by linarith [hx.1])⟩

theorem LetterStat.uniform (g : LetterStat S a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k, Active (loc N) k → freqError S a N k < ε := by
  by_contra hh
  rw [eventually_atTop] at hh
  push Not at hh
  choose N hN k hk he using hh
  have hn : Tendsto N atTop atTop := tendsto_atTop_mono hN tendsto_id
  have ht : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    have h₁ : Tendsto (fun i => phaseX (loc (N i)) b) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (loc_top.comp hn)).atTop_div_const
        (by positivity : (0:ℝ) < 2^b)
    filter_upwards [h₁.eventually (eventually_gt_atTop 5.5)] with i hi
    exact le_of_not_ge (fun h => (not_le.mpr hi) ((phase_down _ h).trans (phase_bounds (hk i)).2))
  obtain ⟨i,hi⟩ := ((g.aligned hn ⟨ht,Eventually.of_forall hk⟩).eventually (gt_mem_nhds hε)).exists
  exact (not_lt.mpr (he i)) hi

def nearPeak (N : ℕ) := peak (loc N) (scale (loc N))

theorem LetterStat.asymptotic (g : LetterStat S a) :
    Tendsto (fun N => freq S N - a*scaledBump (nearPeak N)) atTop (𝓝 0) := by
  refine approach_zero ?_ (g.aligned (N:=id) tendsto_id (Aligned.select loc_top))
  exact Eventually.of_forall fun _ => le_add_of_nonneg_left (abs_nonneg _)

theorem freq_five :
    Tendsto (fun N => freq Fstar N - scaledBump (nearPeak N)) atTop (𝓝 0) := by
  simpa only [one_mul] using five_stat.asymptotic

theorem freq_corrections :
    Tendsto (fun N => freq deficit N-(1+1/(φ*√5))*freq Fstar N) atTop (𝓝 0) ∧
    Tendsto (fun N => freq excess N-1/(φ*√5)*freq Fstar N) atTop (𝓝 0) := by
  have hh {S a} (g : LetterStat S a) :
      Tendsto (fun N => freq S N-a*freq Fstar N) atTop (𝓝 0) := by
    have he := g.asymptotic.sub (freq_five.const_mul a)
    rw [mul_zero,sub_zero] at he
    exact he.congr fun i => by ring
  rw [←response_rho]
  exact ⟨hh three_stat,hh one_stat⟩

end RunAppend
