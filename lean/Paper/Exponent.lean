module

public import Paper.PrefixSize
public import Paper.Remote

@[expose] public section

/-! Exact growth exponents at generations and at arbitrary prefix lengths. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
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
