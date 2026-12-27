module

public import Paper.Frequencies

@[expose] public section

/-! All subsequential limits of the scaled frequency on arbitrary prefixes. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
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
