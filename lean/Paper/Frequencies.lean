module

public import Paper.Uniform

@[expose] public section

noncomputable section Frequencies

/-! Pointwise asymptotics at arbitrary prefix lengths. We obtain the
estimates in either the scale variable m or the logarithmic clock. -/
open Real Filter Topology Set
open scoped goldenRatio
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

end Frequencies

noncomputable section Sharp

/-! All subsequential limits of the scaled frequency on arbitrary prefixes. -/
open Real Filter Topology Set
open scoped goldenRatio
namespace RunAppend

theorem peak_attained (y : ℝ) : MapClusterPt (scaledBump y) atTop (freq Fstar) := by
  have hn := (center_aligned y).gen
  have ht := length_top.comp hn
  have h : Tendsto (fun i => localFreq Fstar (L (roundCenter y i)) i) atTop (𝓝 (bump y)) := by
    refine ((center_aligned y).peak_height (center_limit y)).congr fun i => ?_
    rw [localFreq,Fstar_full]; rfl
  have hh := freq_limit (k:=id) ht (t:=c) (by
    simp only [Function.comp_apply,loc_full,id_eq]
    exact center_phase y) h
  exact MapClusterPt.of_comp ht hh.mapClusterPt

theorem sharp_attained {v : ℝ} (hv : v ∈ Icc (0:ℝ) sharp) :
    MapClusterPt v atTop (freq Fstar) := by
  rcases hv.1.eq_or_lt with h|h
  · rw [←h]
    have hc : IsClosed {x | MapClusterPt x atTop (freq Fstar)} := isClosed_setOfPred_clusterPt
    exact hc.mem_of_tendsto scaledBump_top (Eventually.of_forall peak_attained)
  obtain ⟨t,ht,hu⟩ := ((eventually_ge_atTop yStar).and
    (scaledBump_top.eventually (ge_mem_nhds h))).exists
  obtain ⟨x,_,he⟩ := intermediate_value_Icc' ht scaledBump_cont.continuousOn
    (show v ∈ Icc (scaledBump t) (scaledBump yStar) from
      ⟨hu,by rw [scaledBump_star]; exact hv.2⟩)
  rw [←he]; exact peak_attained _

theorem freq_spectrum (v : ℝ) : MapClusterPt v atTop (freq Fstar) ↔ v ∈ Icc (0:ℝ) sharp := by
  refine ⟨fun hv => ?_,sharp_attained⟩
  obtain ⟨n,hn,he⟩ := hv.tendsto_subseq
  have hh := he.sub (freq_five.comp hn.tendsto_atTop)
  rw [sub_zero] at hh
  simp only [Function.comp_apply,sub_sub_cancel] at hh
  exact isClosed_Icc.mem_of_tendsto hh (Eventually.of_forall fun i => scaledBump_range _)

theorem freq_bounds : ∀ᶠ N in atTop, freq Fstar N ∈ Icc (-1:ℝ) (sharp+1) := by
  filter_upwards [freq_five.eventually (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)]
    with N h
  have hh := scaledBump_range (nearPeak N)
  exact ⟨by linarith [h.1,hh.1],by linarith [h.2,hh.2]⟩

theorem sharp_extremes :
    liminf (freq Fstar) atTop = 0 ∧ limsup (freq Fstar) atTop = √(5*φ*c)/2*yStar :=
  interval_extremes sharp_pos.le freq_bounds freq_spectrum

theorem LetterStat.zero {S : ℕ → ℝ} {a : ℝ} (g : LetterStat S a) :
    Tendsto (fun N => S N/(N:ℝ)) atTop (𝓝 0) := by
  have ht := tendsto_sqrt_atTop.comp time_top
  have hb : Tendsto (fun N => |freq S N-a*scaledBump (nearPeak N)| + |a| * sharp) atTop
      (𝓝 (|a| * sharp)) := by
    simpa only [abs_zero,zero_add] using g.asymptotic.abs.add_const (|a| * sharp)
  refine approach_zero ?_ (hb.div_atTop ht)
  filter_upwards [time_top.eventually (eventually_gt_atTop 0)] with N hn
  have hp : 0 < √(timeN N) := by positivity
  have he := scaledBump_range (nearPeak N)
  rw [show S N/(N:ℝ) = freq S N/√(timeN N) by rw [freq,mul_div_assoc,mul_div_cancel_left₀ _ hp.ne'],
    abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  have ht' := abs_sub_le (freq S N) (a*scaledBump (nearPeak N)) 0
  simp only [sub_zero] at ht'
  refine ht'.trans ?_
  rw [abs_mul,abs_of_nonneg he.1]
  gcongr
  exact he.2

theorem even_density {z : ℕ} (hz : z ∈ [2,4]) :
    Tendsto (fun N => counts z N/(N:ℝ)) atTop (𝓝 0) := by
  have he := evens_small (N:=id) loc_top (Eventually.of_forall loc_upper)
  have hh := ((five_stat.zero).const_mul 3).mul he
  rw [mul_zero] at hh
  refine approach_zero ?_ hh
  filter_upwards [prefix_F_bounds,loc_top.eventually F_positive] with N hl hp
  have hn := counts_nn z N
  have hv : counts z N ≤ counts 2 N + counts 4 N := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl <;> linarith [counts_nn 2 N,counts_nn 4 N]
  have hb : 0 ≤ (counts 2 N+counts 4 N)/F (loc N) := by
    exact div_nonneg (hn.trans hv) hp.le
  rw [abs_of_nonneg (by positivity : 0 ≤ counts z N / (N:ℝ)),←mul_div_assoc 3]
  simp only [id_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hl.2 (Nat.cast_nonneg (α:=ℝ) N)) hb)
  rw [div_mul_eq_mul_div,mul_div_cancel₀ _ hp.ne']
  exact div_le_div_of_nonneg_right hv (by positivity)

theorem densities :
    Tendsto (fun N => counts 1 N/(N:ℝ)) atTop (𝓝 (1-ρ/2)) ∧
    Tendsto (fun N => counts 2 N/(N:ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun N => counts 3 N/(N:ℝ)) atTop (𝓝 (ρ/2)) ∧
    Tendsto (fun N => counts 4 N/(N:ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun N => counts 5 N/(N:ℝ)) atTop (𝓝 0) := by
  refine ⟨?_,even_density (by decide),?_,even_density (by decide),five_stat.zero⟩
  · have hh := one_stat.zero.add_const (1-ρ/2)
    rw [zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hn
    rw [excess,sub_div,mul_div_cancel_right₀ _ (by positivity : (N:ℝ) ≠ 0),sub_add_cancel]
  · have hh := three_stat.zero.const_sub (ρ/2)
    rw [sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hn
    rw [deficit,sub_div,mul_div_cancel_right₀ _ (by positivity : (N:ℝ) ≠ 0),sub_sub_cancel]

end RunAppend

end Sharp
