module

public import Paper.Exponent
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

noncomputable section PrefixSize

/-! Locating arbitrary prefixes on the logarithmic scale. -/
open Real Filter Topology Set
open scoped goldenRatio
namespace RunAppend

def counts (i N : ℕ) : ℝ := hist i N
def Fstar := counts 5
def timeN (N : ℕ) := logb φ N
def shiftN (N : ℕ) := (loc N:ℝ) - timeN N - logb 2 (timeN N)
def clockE := |logb φ (1/2)| + |logb φ (6^α*4)|

theorem clockE_nn : 0 ≤ clockE := by unfold clockE; positivity
theorem counts_mono (i : ℕ) : Monotone (counts i) :=
  fun _ _ h => Nat.cast_le.mpr (hist_mono i h)
theorem counts_nn (i N : ℕ) : 0 ≤ counts i N := Nat.cast_nonneg _
theorem counts_le (i N : ℕ) : counts i N ≤ N := Nat.cast_le.mpr (hist_le _ _)

theorem counts_full (i n : ℕ) : counts i (L n) = (countAt i n : ℝ) := by
  rw [counts, ←hist_full,Int.cast_natCast]
theorem Fstar_full (n : ℕ) : Fstar (L n) = F n := counts_full _ _

theorem loc_top : Tendsto loc atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_gt_atTop (L b)] with N hn
  exact (lt_of_not_ge (mt loc_iff.mp (not_le.mpr hn))).le

theorem locR_top : Tendsto (fun N => (loc N:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp loc_top

theorem time_top : Tendsto timeN atTop atTop :=
  (tendsto_logb_atTop one_lt_goldenRatio).comp tendsto_natCast_atTop_atTop

theorem time_mono {M N : ℕ} (hm : 0 < M) (h : M ≤ N) : timeN M ≤ timeN N :=
  logb_le_logb_of_le one_lt_goldenRatio (by positivity) (Nat.cast_le.mpr h)

theorem norm_log {n : ℕ} (hn : 0 < n) :
    logb φ (normL n) = logb 2 n - n + timeN (L n) := by
  have hp := L_pos hn
  have hr := rho_pos
  have hα : α * logb φ n = logb 2 n := by
    unfold α logb
    field_simp [(log_pos one_lt_goldenRatio).ne']
  rw [normL,logb_mul (by positivity) (by positivity),
    logb_mul (by positivity) hp.ne',
    logb_rpow_eq_mul_logb_of_pos (by positivity),hα,logb_pow,ρ,logb_inv,
    logb_self_eq_one one_lt_goldenRatio]
  unfold timeN lengthR; ring

theorem length_log_error :
    ∀ᶠ n : ℕ in atTop, |(n:ℝ)-timeN (L n)-logb 2 n| ≤ clockE := by
  filter_upwards [growth_bounds,eventually_gt_atTop 0] with n h hn
  have h₁ := logb_le_logb_of_le one_lt_goldenRatio (by norm_num) h.1
  have h₂ := logb_le_logb_of_le one_lt_goldenRatio (lt_of_lt_of_le (by norm_num) h.1) h.2
  rw [norm_log hn] at h₁ h₂
  rw [clockE,abs_le]
  constructor <;> linarith [neg_le_abs (logb φ (1/2)), le_abs_self (logb φ (6^α*4)),
    abs_nonneg (logb φ (1/2)), abs_nonneg (logb φ (6^α*4))]

theorem prefix_log_error :
    ∀ᶠ N : ℕ in atTop, |(loc N:ℝ)-timeN N-logb 2 (loc N)| ≤ clockE+1 := by
  have hs : Tendsto (fun N => loc N-1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [loc_top.eventually (eventually_ge_atTop (b+1))] with N h
    omega
  filter_upwards [loc_top.eventually length_log_error,hs.eventually length_log_error,
    loc_top.eventually (eventually_ge_atTop 2),eventually_gt_atTop 0] with N hu hl hn hp
  have ha := time_mono hp (loc_upper N)
  have hb := time_mono (lt_of_lt_of_le (show 0 < loc N-1 by omega) (generation_length _))
    (loc_lower (N:=N) (by omega)).le
  change timeN (L (loc N-1)) ≤ timeN N at hb
  have hc : logb 2 (loc N-1:ℕ) ≤ logb 2 (loc N) :=
    logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < loc N-1))
      (Nat.cast_le.mpr (by omega))
  have he : (↑(loc N-1:ℕ):ℝ) = (loc N:ℝ)-1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_one]
  rw [abs_le] at hu hl ⊢
  constructor <;> linarith

theorem logb_small (b : ℝ) :
    Tendsto (fun x : ℝ => logb b x/x) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero).div_const
    (log b)
  simpa only [Real.rpow_one, zero_div,logb,div_right_comm (log _) (log b)] using h

theorem time_relative {a b : ℕ → ℕ} {E : ℝ}
    (ha : Tendsto a atTop atTop)
    (h : ∀ᶠ i in atTop, |(a i:ℝ)-timeN (b i)-logb 2 (a i)| ≤ E) :
    Tendsto (fun i => timeN (b i)/(a i:ℝ)) atTop (𝓝 1) := by
  have h₁ : Tendsto (fun i => (a i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ha
  have h₂ := (logb_small 2).comp h₁
  have h₃ : Tendsto (fun i => ((a i:ℝ)-timeN (b i)-logb 2 (a i))/(a i:ℝ)) atTop (𝓝 0) := by
    refine approach_zero ?_ (h₁.const_div_atTop E)
    filter_upwards [h] with i hi
    rw [abs_div,abs_of_nonneg (show 0 ≤ (a i:ℝ) from Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right hi (by positivity)
  have he := (h₂.const_sub 1).sub h₃
  rw [sub_zero,sub_zero] at he
  refine he.congr' ?_
  filter_upwards [ha.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply,sub_div,div_self (by positivity : (a i:ℝ) ≠ 0)]
  ring

theorem time_loc : Tendsto (fun N => timeN N/(loc N:ℝ)) atTop (𝓝 1) :=
  time_relative (b:=id) loc_top prefix_log_error

theorem time_length : Tendsto (fun n => timeN (L n)/(n:ℝ)) atTop (𝓝 1) :=
  time_relative (a:=id) (b:=L) tendsto_id length_log_error

theorem log_ratio_one {f g : ℕ → ℝ} (b : ℝ)
    (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop)
    (h : Tendsto (fun i => f i/g i) atTop (𝓝 1)) :
    Tendsto (fun i => logb b (f i)-logb b (g i)) atTop (𝓝 0) := by
  have hu := (h.log (by norm_num)).div_const (log b)
  rw [log_one,zero_div] at hu
  refine hu.congr' ?_
  filter_upwards [hf.eventually (eventually_gt_atTop 0),hg.eventually (eventually_gt_atTop 0)]
    with i hi hj
  exact logb_div hi.ne' hj.ne'

theorem clock_shift :
    ∀ᶠ N : ℕ in atTop, |shiftN N| ≤ clockE+2 := by
  have hz := log_ratio_one 2 time_top locR_top time_loc
  filter_upwards [prefix_log_error,
    hz.eventually (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)] with N hn h
  rw [shiftN,abs_le]
  rw [abs_le] at hn
  constructor <;> linarith [h.1,h.2]

end RunAppend

end PrefixSize

noncomputable section Exponent

/-! Exact growth exponents at generations and at arbitrary prefix lengths. -/
open Real Filter Topology Set
open scoped goldenRatio
namespace RunAppend

def logRate (n : ℕ) := log (F n)/n
def rootF (n : ℕ) := F n ^ (1/(n:ℝ))
def prefixRate (N : ℕ) := log (Fstar N)/log N
def logPad (n : ℕ) := log (6*slackB n)

theorem prefix_F_bounds : ∀ᶠ N : ℕ in atTop, Fstar N ≤ F (loc N) ∧ F (loc N) ≤ 3 * Fstar N := by
  have he : Tendsto (fun N => loc N-1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [loc_top.eventually (eventually_ge_atTop (b+1))] with N h
    omega
  filter_upwards [loc_top.eventually (eventually_gt_atTop 0),he.eventually F_step_bound]
    with N hn hu
  have hl : Fstar (L (loc N-1)) ≤ Fstar N := counts_mono 5 (loc_lower hn).le
  have hh : Fstar N ≤ Fstar (L (loc N)) := counts_mono 5 (loc_upper _)
  rw [Fstar_full] at hl hh
  rw [Nat.sub_add_cancel (by omega : 1 ≤ loc N)] at hu
  exact ⟨hh,hu.trans (by gcongr)⟩

theorem Fstar_top : Tendsto Fstar atTop atTop := by
  have h := (F_top.comp loc_top).atTop_mul_const (by norm_num : (0:ℝ) < 1/3)
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [prefix_F_bounds] with N hN
  simp only [Function.comp_apply]
  linarith [hN.2]

theorem exponent_error :
    ∀ᶠ n : ℕ in atTop, ∀ k, Wide n k → ∀ u : ℝ, u ≤ F n → F n ≤ 3*u →
      |log u - n*envelope (phaseX n k)| ≤ logPad n := by
  filter_upwards [pair_comparable,F_positive] with n hn hp
  intro k h u hu hl
  have hx : 0 < u := by linarith
  obtain ⟨h₁,h₂⟩ := hn k h
  have hs := slackB_pos n
  obtain ⟨ha,hb⟩ := h.cost
  have hm : 0 < model n k := exp_pos _
  have h₃ : model n k ≤ 6*slackB n*u := by
    refine hb.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (show pairSum n k ≤ 6*u by linarith) hs.le]
  have h₄ : u ≤ 6*slackB n*model n k := by
    linarith [mul_pos hs hm]
  have a := log_le_log hm h₃
  have b := log_le_log hx h₄
  rw [log_mul (by positivity) hx.ne',model,log_exp] at a
  rw [log_mul (by positivity) hm.ne',model,log_exp] at b
  rw [abs_le,logPad]
  constructor <;> linarith

theorem F_log_bound : ∀ᶠ n : ℕ in atTop, ∀ k, Wide n k →
      |log (F n) - n*envelope (phaseX n k)| ≤ logPad n :=
  exponent_error.mono fun n h k hk => h k hk _ le_rfl (by linarith [F_nn n])

theorem prefix_log_bound :
    ∀ᶠ N : ℕ in atTop, ∀ k, Wide (loc N) k →
      |log (Fstar N) - loc N*envelope (phaseX (loc N) k)| ≤ logPad (loc N) := by
  filter_upwards [loc_top.eventually exponent_error,prefix_F_bounds] with N he h
  exact fun k hk => he k hk _ h.1 h.2

theorem logPad_formula (n : ℕ) :
    logPad n = log (48*binPad) + 2*log ((n:ℝ)+1) := by
  have hp : 0 < binPad := zero_lt_one.trans_le binPad_ge
  rw [logPad,slackB,←mul_assoc,show (6:ℝ)*(8*binPad) = 48*binPad by ring,
    log_mul (by positivity) (by positivity),Real.log_pow]
  push_cast; rfl

theorem nat_log_small :
    Tendsto (fun n : ℕ => log (n:ℝ)/n) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  simp only [Real.rpow_one] at h
  exact h.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem logPad_small :
    Tendsto (fun n : ℕ => logPad n/(n:ℝ)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ => log ((n:ℝ)+1)/n) atTop (𝓝 0) := by
    have he := nat_log_small.add ((tendsto_log_nat_add_one_sub_log).div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ)))
    rw [zero_add] at he
    refine he.congr fun n => ?_
    rw [←add_div,add_sub_cancel]
  have he := (tendsto_natCast_atTop_atTop.const_div_atTop (log (48*binPad))).add
    (h₁.const_mul 2)
  rw [mul_zero,zero_add] at he
  exact he.congr fun n => by rw [logPad_formula,add_div,mul_div_assoc]

theorem phase_rate_limit {n k : ℕ → ℕ} {u : ℕ → ℝ} {t : ℝ}
    (hn : Tendsto n atTop atTop) (ht : 0 < t)
    (hx : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 t))
    (he : ∀ᶠ i in atTop,
        |log (u i) - (n i:ℝ)*envelope (phaseX (n i) (k i))| ≤ logPad (n i)) :
    Tendsto (fun i => log (u i)/(n i:ℝ)) atTop (𝓝 (envelope t)) := by
  refine approach (g:=fun i => envelope (phaseX (n i) (k i))) ?_
    (logPad_small.comp hn) ((envelope_cont ht).tendsto.comp hx)
  filter_upwards [he,hn.eventually (eventually_gt_atTop 0)] with i hi hp
  rw [div_sub' (by positivity : (n i:ℝ) ≠ 0),abs_div,abs_of_nonneg
    (by positivity : 0 ≤ (n i:ℝ))]
  exact div_le_div_of_nonneg_right hi (by positivity)

theorem rate_limit {n k : ℕ → ℕ} {t : ℝ}
    (hn : Tendsto n atTop atTop) (hw : ∀ᶠ i in atTop, Wide (n i) (k i))
    (hx : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 t)) :
    Tendsto (logRate ∘ n) atTop (𝓝 (envelope t)) := by
  have ht : t ∈ Icc (3.5:ℝ) 7.5 :=
    isClosed_Icc.mem_of_tendsto hx (hw.mono fun _ h => h.2)
  exact phase_rate_limit (u:=F ∘ n) hn (by linarith [ht.1]) hx
    (((hn.eventually F_log_bound).and hw).mono fun i h => h.1 _ h.2)

theorem root_limit {n : ℕ → ℕ} {t : ℝ}
    (hn : Tendsto n atTop atTop) (h : Tendsto (logRate ∘ n) atTop (𝓝 t)) :
    Tendsto (rootF ∘ n) atTop (𝓝 (exp t)) := by
  refine (Real.continuous_exp.continuousAt.tendsto.comp h).congr' ?_
  filter_upwards [hn.eventually F_positive] with i hi
  simp only [Function.comp_apply,rootF,logRate,Real.rpow_def_of_pos hi]
  ring_nf

theorem extract_bracket {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    ∃ t ∈ Icc c (2*c), ∃ w : ℕ → ℕ, StrictMono w ∧
      Tendsto (fun i => phaseX (n (w i)) (indexK (n (w i)))) atTop (𝓝 t) := by
  have hx : ∀ᶠ i in atTop, phaseX (n i) (indexK (n i)) ∈ Icc c (2*c) :=
    (hn.eventually selected).mono fun _ h => h.2
  exact isCompact_Icc.tendsto_subseq' hx.frequently

theorem extract_rate {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    ∃ t ∈ Icc c (2*c), ∃ w : ℕ → ℕ, StrictMono w ∧
      Tendsto (logRate ∘ (n ∘ w)) atTop (𝓝 (envelope t)) := by
  obtain ⟨t,ht,w,hw,hx⟩ := extract_bracket hn
  have hn' := hn.comp hw.tendsto_atTop
  exact ⟨t,ht,w,hw,rate_limit hn'
    ((hn'.eventually selected).mono (fun _ h => h.wide)) hx⟩

def along (t : ℝ) (k : ℕ) := ⌊t*2^k⌋₊

theorem along_top {t : ℝ} (ht : 0 < t) : Tendsto (along t) atTop atTop :=
  tendsto_nat_floor_atTop.comp (dyadic_top.const_mul_atTop ht)

theorem along_phase {t : ℝ} (ht : 0 < t) :
    Tendsto (fun i => phaseX (along t i) i) atTop (𝓝 t) := by
  refine floor_aspect (f:=fun i => t*2^i) ht ?_
  refine tendsto_const_nhds.congr fun i => ?_
  rw [mul_div_cancel_right₀ _ (by positivity)]

theorem wide_of_phase {n k : ℕ → ℕ} {t : ℝ}
    (hk : Tendsto k atTop atTop) (ht : t ∈ Icc c (2*c))
    (hx : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 t)) :
    ∀ᶠ i in atTop, Wide (n i) (k i) := by
  have h₁ : 3.5 < t := by linarith [ht.1,c_bounds.1]
  have h₂ : t < 7.5 := by linarith [ht.2,c_bounds.2]
  filter_upwards [hk.eventually (eventually_ge_atTop 8),
    hx.eventually (Icc_mem_nhds h₁ h₂)] with i hi h
  exact ⟨hi,h⟩

theorem rate_attained {v : ℝ} (hv : v ∈ Icc floorG (log φ)) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ Tendsto (logRate ∘ n) atTop (𝓝 v) := by
  have hc : ContinuousOn envelope (Icc c crossing) := fun _ ht =>
    (envelope_cont (c_pos.trans_le ht.1)).continuousWithinAt
  have hu : v ∈ Icc (envelope crossing) (envelope c) := by
    rw [envelope_crossing,envelope_c]; exact hv
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' crossing_window.1.le hc hu
  have hp := c_pos.trans_le ht.1
  refine ⟨along t,along_top hp,?_⟩
  rw [←he]
  exact rate_limit (along_top hp)
    (wide_of_phase (k:=id) tendsto_id ⟨ht.1,ht.2.trans crossing_window.2.le⟩
      (along_phase hp)) (along_phase hp)

theorem rate_spectrum (v : ℝ) :
    MapClusterPt v atTop logRate ↔ v ∈ Icc floorG (log φ) := by
  constructor
  · intro hv
    obtain ⟨n,hn,he⟩ := hv.tendsto_subseq
    obtain ⟨t,ht,w,hw,h⟩ := extract_rate hn.tendsto_atTop
    rw [tendsto_nhds_unique (he.comp hw.tendsto_atTop) h]
    exact envelope_bounds ht
  · intro hv
    obtain ⟨n,hn,he⟩ := rate_attained hv
    exact MapClusterPt.of_comp hn he.mapClusterPt

theorem fives_spectrum (v : ℝ) :
    MapClusterPt v atTop rootF ↔ v ∈ Icc (exp floorG) φ := by
  constructor
  · intro hv
    obtain ⟨n,hn,he⟩ := hv.tendsto_subseq
    obtain ⟨t,ht,w,hw,h⟩ := extract_rate hn.tendsto_atTop
    have hu := root_limit (hn.tendsto_atTop.comp hw.tendsto_atTop) h
    rw [tendsto_nhds_unique (he.comp hw.tendsto_atTop) hu]
    exact ⟨exp_le_exp.mpr (envelope_bounds ht).1,
      (exp_le_exp.mpr (envelope_bounds ht).2).trans_eq (exp_log goldenRatio_pos)⟩
  · intro hv
    have hp := (exp_pos _).trans_le hv.1
    obtain ⟨n,hn,he⟩ := rate_attained (v:=log v)
      ⟨(le_log_iff_exp_le hp).mpr hv.1,log_le_log hp hv.2⟩
    have h := root_limit hn he
    rw [exp_log hp] at h
    exact MapClusterPt.of_comp hn h.mapClusterPt

theorem prefix_log_ratio :
    Tendsto (fun N : ℕ => log N/(loc N:ℝ)) atTop (𝓝 (log φ)) := by
  have hh := time_loc.mul_const (log φ)
  rw [one_mul] at hh
  refine hh.congr fun N => ?_
  rw [timeN,logb,div_right_comm,div_mul_cancel₀ _ (log_pos one_lt_goldenRatio).ne']

theorem prefix_rate_spectrum (v : ℝ) :
    MapClusterPt v atTop prefixRate ↔ v ∈ Icc (floorG/log φ) 1 := by
  have hp := log_pos one_lt_goldenRatio
  constructor
  · intro hv
    obtain ⟨n,hn,he⟩ := hv.tendsto_subseq
    obtain ⟨t,ht,w,hw,hx⟩ := extract_bracket (loc_top.comp hn.tendsto_atTop)
    let N := n ∘ w
    have hN : Tendsto N atTop atTop := hn.tendsto_atTop.comp hw.tendsto_atTop
    have ha := loc_top.comp hN
    have hb := phase_rate_limit (n:=loc ∘ N) (k:=indexK ∘ (loc ∘ N)) (u:=Fstar ∘ N)
      ha (c_pos.trans_le ht.1) hx
      (((hN.eventually prefix_log_bound).and (ha.eventually selected)).mono
        (fun i h => h.1 _ h.2.wide))
    have hu : Tendsto (prefixRate ∘ N) atTop (𝓝 (envelope t/log φ)) := by
      refine (hb.div (prefix_log_ratio.comp hN) hp.ne').congr' ?_
      filter_upwards [ha.eventually (eventually_gt_atTop 0)] with i hi
      simp only [Pi.div_apply,Function.comp_apply,prefixRate]
      exact div_div_div_cancel_right₀ (by exact_mod_cast hi.ne' : (loc (N i):ℝ) ≠ 0) _ _
    rw [tendsto_nhds_unique (he.comp hw.tendsto_atTop) hu]
    exact ⟨div_le_div_of_nonneg_right (envelope_bounds ht).1 hp.le,
      (div_le_one hp).mpr (envelope_bounds ht).2⟩
  · intro hv
    have hx : v*log φ ∈ Icc floorG (log φ) :=
      ⟨(div_le_iff₀ hp).mp hv.1,mul_le_of_le_one_left hp.le hv.2⟩
    obtain ⟨n,hn,he⟩ := rate_attained hx
    have hh := (he.div (prefix_log_ratio.comp (length_top.comp hn)) hp.ne')
    rw [mul_div_cancel_right₀ _ hp.ne'] at hh
    refine MapClusterPt.of_comp (length_top.comp hn) (Tendsto.mapClusterPt ?_)
    refine hh.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    simp only [Pi.div_apply,Function.comp_apply,loc_full,logRate,prefixRate,Fstar_full]
    exact div_div_div_cancel_right₀ (by exact_mod_cast hi.ne' : (n i:ℝ) ≠ 0) _ _

end RunAppend

end Exponent

noncomputable section Extrema

/-! The extrema of the logarithmic spectra and a rigorous lower bound
for the number of fives in every sufficiently long prefix. -/
open Real Filter Topology Set
open scoped goldenRatio
namespace RunAppend

theorem interval_extremes {f : ℕ → ℝ} {a b l u : ℝ} (hab : a ≤ b)
    (bounded : ∀ᶠ n in atTop, f n ∈ Icc l u)
    (spectrum : ∀ v, MapClusterPt v atTop f ↔ v ∈ Icc a b) :
    liminf f atTop = a ∧ limsup f atTop = b := by
  have hl : IsBoundedUnder (· ≥ ·) atTop f :=
    isBoundedUnder_of_eventually_ge (bounded.mono fun _ h => h.1)
  have hu : IsBoundedUnder (· ≤ ·) atTop f :=
    isBoundedUnder_of_eventually_le (bounded.mono fun _ h => h.2)
  have ha := (spectrum a).mpr ⟨le_rfl,hab⟩
  have hb := (spectrum b).mpr ⟨hab,le_rfl⟩
  exact ⟨le_antisymm (ha.liminf_le hl)
      ((spectrum _).mp (MapClusterPt.liminf hu.isCoboundedUnder_ge hl)).1,
    le_antisymm ((spectrum _).mp (MapClusterPt.limsup hl.isCoboundedUnder_le hu)).2
      (hb.le_limsup hu)⟩

theorem length_extremes :
    liminf normL atTop = endpoint ∧ limsup normL atTop = φ*endpoint :=
  interval_extremes endpoints_lt.le growth_bounds length_spectrum

theorem scan_length_bound (a k : ℕ) (x : Word) : (scan a k x).length ≤ x.length+1 := by
  induction x generalizing a k with
  | nil => simp [scan]
  | cons b x ih =>
    rw [scan]; split
    · simp only [List.length_cons]; exact le_trans (ih _ _) (by omega)
    · simp only [List.length_cons]; exact Nat.succ_le_succ (ih _ _)

theorem R_length_bound (x : Word) : (R x).length ≤ x.length := by
  cases x with
  | nil => exact le_rfl
  | cons a x => exact scan_length_bound _ _ _

theorem L_double (n : ℕ) (hn : 0 < n) : L (n+1) ≤ 2*L n := by
  rw [L,W_pos_step hn,List.length_append,L]
  have := R_length_bound (W n)
  omega

theorem L_power (n : ℕ) : L n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases h : 0 < n
    · exact (L_double n h).trans (by rw [pow_succ]; omega)
    · rw [show n=0 by omega]; decide

theorem F_le_L (n : ℕ) : F n ≤ lengthR n := by
  rw [←Fstar_full]; exact counts_le 5 _

theorem rootF_bounds : ∀ᶠ n in atTop, rootF n ∈ Icc (0:ℝ) 2 := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : F n ≤ 2^n := (F_le_L n).trans (by unfold lengthR; exact_mod_cast L_power n)
  refine ⟨rpow_nonneg (F_nn n) _,(rpow_le_rpow (F_nn n) he (by positivity :
    0 ≤ 1/(n:ℝ))).trans_eq ?_⟩
  rw [←rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_one_div_cancel (by positivity),rpow_one]

theorem fives_extremes :
    liminf rootF atTop = exp floorG ∧ limsup rootF atTop = φ :=
  interval_extremes ((exp_le_exp.mpr floorG_high.le).trans_eq (exp_log goldenRatio_pos))
    rootF_bounds fives_spectrum

theorem prefix_rate_bounds : ∀ᶠ N in atTop, prefixRate N ∈ Icc (0:ℝ) 1 := by
  filter_upwards [Fstar_top.eventually (eventually_ge_atTop 1),eventually_gt_atTop 1] with N hf hn
  have hp := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  exact ⟨div_nonneg (log_nonneg hf) hp.le, (div_le_one hp).mpr
    (log_le_log (zero_lt_one.trans_le hf) (counts_le 5 N))⟩

theorem prefix_rate_extremes :
    liminf prefixRate atTop = floorG/log φ ∧ limsup prefixRate atTop = 1 :=
  interval_extremes ((div_le_one (log_pos one_lt_goldenRatio)).mpr floorG_high.le)
    prefix_rate_bounds prefix_rate_spectrum

theorem crossing_lower : (27:ℝ)/5 < crossing := by
  have h : log ((5:ℝ)^5 * 34^17) < log (22^22) := log_lt_log (by norm_num) (by norm_num)
  rw [log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at h
  push_cast at h
  have hl : G ((27/5)/2) < G (27/5) := by
    rw [G_low (by norm_num : ((27:ℝ)/5)/2 ≤ 3),G_high (by norm_num : (3:ℝ) ≤ 27/5),
      Ecurve,entropy,show (27:ℝ)/5-1=22/5 by norm_num,
      show (22:ℝ)/5-1=17/5 by norm_num, log_div (by norm_num : (22:ℝ) ≠ 0) (by norm_num),
      log_div (by norm_num : (17:ℝ) ≠ 0) (by norm_num)]
    rw [show (34:ℝ)=2*17 by norm_num,log_mul (by norm_num) (by norm_num)] at h
    linarith
  rcases lt_trichotomy (27/5:ℝ) crossing with he|he|he
  · exact he
  · rw [he,←crossing_eq] at hl; exact (lt_irrefl _ hl).elim
  · exact (hl.asymm (crossing_right he (by linarith [c_bounds.1]))).elim

theorem floorG_lower : 0.9 < floorG/log φ := by
  have h : log (φ^23) < log (2^16) := by
    apply log_lt_log (pow_pos goldenRatio_pos _)
    exact (pow_lt_pow_left₀ phi_bounds.2 goldenRatio_pos.le (by decide : (23:ℕ) ≠ 0)).trans
      (by norm_num)
  rw [Real.log_pow,Real.log_pow] at h
  push_cast at h
  have hu := G_low_lt (by norm_num : (0:ℝ) < 27/5/2)
      (show 27/5/2 < crossing/2 by linarith [crossing_lower])
      (by linarith [crossing_bounds.2])
  rw [G_low (by norm_num : (27:ℝ)/5/2 ≤ 3),←crossing_eq] at hu
  rw [lt_div_iff₀ (log_pos one_lt_goldenRatio),floorG]
  linarith [log_pos (by norm_num : (1:ℝ) < 2)]

theorem prefix_growth_lower :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^(0.9:ℝ) < Fstar N := by
  have hh := floorG_lower
  rw [←prefix_rate_extremes.1] at hh
  have hl : IsBoundedUnder (· ≥ ·) atTop prefixRate :=
    isBoundedUnder_of_eventually_ge (prefix_rate_bounds.mono fun _ h => h.1)
  filter_upwards [eventually_lt_of_lt_liminf hh hl,eventually_gt_atTop 1,
    Fstar_top.eventually (eventually_gt_atTop 0)] with N h hn hp
  have hz : (1:ℝ) < N := by exact_mod_cast hn
  rw [prefixRate,lt_div_iff₀ (log_pos hz)] at h
  rw [rpow_def_of_pos (by linarith : 0 < (N:ℝ)),←lt_log_iff_exp_lt hp,mul_comm]
  exact h

end RunAppend

end Extrema
