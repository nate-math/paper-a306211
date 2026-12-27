module

public import Paper.PrefixFit

@[expose] public section

/-! Outside the central range the exponential gap between fives and
length dominates any subexponential window size. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
namespace RunAppend

theorem envelope_gap {x : ℝ} (hx : x ∈ Ioo c (2*c)) : envelope x < log φ := by
  rw [envelope,←G_center,max_lt_iff]
  have h₁ : 1 ≤ x/2 := by linarith [hx.1,c_bounds.1]
  have h₂ : x/2 < c := by linarith [hx.2]
  exact ⟨G_down le_rfl hx.1.le hx.1,G_up ⟨h₁,h₂.le⟩ ⟨h₁.trans h₂.le,le_rfl⟩ h₂⟩

variable {n k s N : ℕ → ℕ} {x z u : ℝ}

theorem Aligned.off_rate (g : Aligned n k)
    (hx : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 x)) (he : x ≠ c) :
    ∃ v < log φ, Tendsto (logRate ∘ n) atTop (𝓝 v) := by
  have hm := isClosed_Icc.mem_of_tendsto hx (g.active.mono (fun _ hi => phase_bounds hi))
  rcases he.lt_or_gt with hl|hl
  · have ht : 2*x ∈ Ioo c (2*c) :=
      ⟨by linarith [hm.1,c_bounds.2],by linarith⟩
    have hu : Tendsto (fun i => phaseX (n i) (k i-1)) atTop (𝓝 (2*x)) := by
      refine (hx.const_mul 2).congr' ?_
      filter_upwards [g.top.eventually (eventually_gt_atTop 0)] with i hi
      have hh := phase_next (n i) (k i-1)
      rw [Nat.sub_add_cancel hi] at hh
      linarith
    exact ⟨_,envelope_gap ht,rate_limit g.gen
      (wide_of_phase (top_rewind g.top 1) (Ioo_subset_Icc_self ht) hu) hu⟩
  · have ht : x ∈ Ioo c (2*c) := ⟨hl,by linarith [hm.2,c_bounds.1]⟩
    exact ⟨_,envelope_gap ht,rate_limit g.gen
      (wide_of_phase g.top (Ioo_subset_Icc_self ht) hx) hx⟩

theorem Aligned.log_window (g : Aligned n k)
    (hs : ∀ᶠ i in atTop, 0 < s i)
    (hw : Tendsto (fun i => width (k i) (s i)) atTop (𝓝 z)) :
    Tendsto (fun i => log (s i)/(n i:ℝ)) atTop (𝓝 0) := by
  have he := (hw.div_atTop (rootM_top.comp g.top)).mul_const (log φ)
  rw [zero_mul] at he
  refine approach_zero ?_ he
  filter_upwards [hs,g.active] with i hi ha
  have hl : (2:ℝ)^(k i) ≤ n i :=
    by exact_mod_cast (by have := ha.2.1; omega : 2^(k i) ≤ n i)
  have hp := log_pos one_lt_goldenRatio
  have hh := log_nonneg (show (1:ℝ) ≤ s i by exact_mod_cast hi)
  change |log (s i)/(n i:ℝ)| ≤ width (k i) (s i)/rootM (k i)*log φ
  rw [width,timeN,logb,div_div _ (rootM _) (rootM _),←sq,rootM_sq,
    abs_of_nonneg (by positivity)]
  rw [div_right_comm,div_mul_cancel₀ _ hp.ne']
  exact div_le_div_of_nonneg_left hh (by positivity) hl

theorem log_loc (hN : Tendsto N atTop atTop) :
    Tendsto (fun i => log (N i)/(loc (N i):ℝ)) atTop (𝓝 (log φ)) := by
  have he := (time_loc.comp hN).mul_const (log φ)
  rw [one_mul] at he
  refine he.congr fun i => ?_
  simp only [Function.comp_apply,timeN,logb]
  rw [div_right_comm,div_mul_cancel₀ _ (log_pos one_lt_goldenRatio).ne']

theorem window_decay (hN : Tendsto N atTop atTop) (hs : ∀ᶠ i in atTop, 0 < s i)
    (hw : Tendsto (fun i => log (s i)/(loc (N i):ℝ)) atTop (𝓝 0))
    (hu : u < log φ) (hf : Tendsto (logRate ∘ loc ∘ N) atTop (𝓝 u)) :
    Tendsto (fun i => (s i:ℝ)^2 * F (loc (N i)) / N i) atTop (𝓝 0) := by
  have hn := loc_top.comp hN
  have he := (log_loc hN).sub ((hw.const_mul 2).add hf)
  rw [mul_zero,zero_add] at he
  have ht := tendsto_exp_atTop.comp (he.pos_mul_atTop (sub_pos.mpr hu)
    (tendsto_natCast_atTop_atTop.comp hn))
  refine (tendsto_inv_atTop_zero.comp ht).congr' ?_
  filter_upwards [hs,hN.eventually (eventually_gt_atTop 0),
    hn.eventually (eventually_gt_atTop 0),hn.eventually F_positive] with i hi hp hl hh
  simp only [Function.comp_apply,logRate] at *
  rw [←mul_div_assoc,←add_div,←sub_div,div_mul_cancel₀ _ (by positivity),
    ←Nat.cast_ofNat (R:=ℝ) (n:=2),←Real.log_pow,←log_mul (by positivity) hh.ne',
    ←log_div (by positivity) (by positivity),exp_log (by positivity),inv_div]

theorem TV_off (g : Aligned (loc ∘ N) k) (hN : Tendsto N atTop atTop)
    (hs : ∀ᶠ i in atTop, 0 < s i)
    (hw : Tendsto (fun i => width (k i) (s i)) atTop (𝓝 z))
    (hx : Tendsto (fun i => phaseX (loc (N i)) (k i)) atTop (𝓝 x)) (he : x ≠ c) :
    Tendsto (fun i => TV (N i) (s i)) atTop (𝓝 0) := by
  obtain ⟨v,hv,hf⟩ := g.off_rate hx he
  have hl := window_decay hN hs (g.log_window hs hw) hv hf
  have hh := hl.const_mul 216000
  rw [mul_zero] at hh
  refine approach_zero ?_ hh
  filter_upwards [hs,hN.eventually TV_relative,hN.eventually prefix_F_bounds,
    (F_top.comp g.gen).eventually (eventually_ge_atTop 1),
    hl.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hN.eventually (eventually_gt_atTop 0)] with i hi ht hf hu ha hp
  have h₁ : (1:ℝ) ≤ s i := by exact_mod_cast hi
  have h₂ : 1 ≤ F (loc (N i)) := hu
  rw [div_le_iff₀ (by positivity)] at ha
  have he : 2*s i ≤ N i := by
    exact_mod_cast (by nlinarith [le_mul_of_one_le_right (sq_nonneg (s i:ℝ)) h₂] : 2*(s i:ℝ) ≤ N i)
  have hb : (baseIndex (s i):ℝ) ≤ s i := Nat.cast_le.mpr (Nat.find_min' (base_exists _)
    (by linarith [Gword_long (s i)]))
  rw [abs_of_nonneg (TV_mem _ _).1,←mul_div_assoc]
  refine (ht _ hi he).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hu := mul_le_mul_of_nonneg_left (show (baseIndex (s i):ℝ)+5 ≤ 6*s i by linarith)
    (show 0 ≤ 36000*(s i:ℝ) by positivity)
  have hd := counts_nn 5 (N i)
  exact (mul_le_mul hu hf.1 hd (by positivity)).trans_eq (by ring)

end RunAppend
