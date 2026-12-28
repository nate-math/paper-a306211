module

public import Paper.WindowFit

@[expose] public section

noncomputable section PrefixFit

/-! Descend through one incomplete child. All completed children have
the same profile. The remaining error can be made arbitrarily small. -/
open Real Filter Topology Set
open scoped goldenRatio
namespace RunAppend

def windowError (N s : ℕ) (r : ℝ) := max (r-seeFive N s) (TV N s-r)

theorem windowError_le {N s : ℕ} {r ε : ℝ} :
    windowError N s r ≤ ε ↔ r-ε ≤ seeFive N s ∧ TV N s ≤ r+ε := by
  rw [windowError,max_le_iff]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem windowError_bounds (N s : ℕ) (r : ℝ) :
    |TV N s-r| ≤ windowError N s r ∧ |seeFive N s-r| ≤ windowError N s r := by
  have h₁ := le_max_left (r-seeFive N s) (TV N s-r)
  have h₂ := le_max_right (r-seeFive N s) (TV N s-r)
  unfold windowError
  constructor <;> rw [abs_le] <;> constructor <;> linarith [(seeFive_le N s).2]

theorem windowError_nn (N s : ℕ) (r : ℝ) : 0 ≤ windowError N s r :=
  (abs_nonneg _).trans (windowError_bounds _ _ _).1

theorem windowError_shift (N s : ℕ) (r u : ℝ) :
    windowError N s u ≤ windowError N s r + |u-r| := by
  have he := windowError_le.mp (le_refl (windowError N s r))
  rw [windowError_le]
  constructor <;> linarith [le_abs_self (u-r),neg_le_abs (u-r)]

namespace WindowSeq
variable {n k s N : ℕ → ℕ} {z : ℝ} (g : WindowSeq n k s z)
include g

theorem descend (d : ℕ) {h j : ℕ} (hj : j ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x : Word, x <+: block (n i) h j →
      WindowFit (s i) (mismatch (peak (n i) (k i)) z) x
        ((ε+(9/10)^(d+h))*lengthR (n i)) := by
  induction d generalizing h j ε with
  | zero =>
    have hm : ρ ∈ Icc (1/2:ℝ) (9/10) := by constructor <;> linarith [rho_bounds]
    have he : span h j < ε+(9/10)^h := by
      have hu : span h j ≤ (9/10)^h := branch_bound hm hj
      linarith
    rw [zero_add]
    filter_upwards [(block_size g.gen hj).eventually (ge_mem_nhds he),
      g.gen.eventually (eventually_gt_atTop 0)] with i hi hn
    intro x hx
    refine (WindowFit.trivial _ (mismatch_range _ g.nn) x).weaken ?_
    exact (Nat.cast_le.mpr hx.length_le).trans ((div_le_iff₀ (L_pos hn)).mp hi)
  | succ d ih =>
    have hL : j ≤ h+1 := by omega
    have hR : j+1 ≤ h+1 := by omega
    have hε' : 0 < ε/3 := by positivity
    filter_upwards [g.gen.eventually (block_split h j),g.positive,
      ih hL hε',ih hR hε',g.whole hL hε',g.spare (show 0 < ε/150 by positivity),
      g.gen.eventually (eventually_gt_atTop 0)] with i he hs hl hr hf hc hn
    intro x hx
    have hm := mismatch_range (peak (n i) (k i)) g.nn
    obtain ⟨v,hv,hp⟩ := he.prefix hx
    rw [show d+1+h=d+(h+1) by omega]
    rcases prefix_split hv with ha|⟨y,hy,rfl⟩
    · refine (WindowFit.patch hs hm hp (hl _ ha)).weaken ?_
      linarith [mul_pos hε (L_pos hn)]
    · refine (WindowFit.join hs hm hp hf (hr _ hy)).weaken ?_
      linarith

theorem all_prefixes {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x : Word, x <+: W (n i) →
      WindowFit (s i) (mismatch (peak (n i) (k i)) z) x (ε*lengthR (n i)) := by
  obtain ⟨d,hd⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 9/10 by norm_num)
    (by norm_num)).eventually (ge_mem_nhds (half_pos hε))).exists
  filter_upwards [g.descend d (show 0 ≤ 0 by omega) (half_pos hε),
    g.gen.eventually (eventually_gt_atTop 0)] with i hi hn
  intro x hx
  exact (hi x hx).weaken (mul_le_mul_of_nonneg_right (by rw [Nat.add_zero]; linarith)
    (L_pos hn).le)

theorem prefix_limit {δ : ℝ} (hδ : 0 < δ)
    (hc : ∀ᶠ i in atTop, N i ≤ L (n i))
    (hh : ∀ᶠ i in atTop, δ ≤ part (N i) (n i)) :
    Tendsto (fun i => windowError (N i) (s i) (mismatch (peak (n i) (k i)) z))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hu : 0 < ε*δ/3 := by positivity
  filter_upwards [g.all_prefixes hu,g.spare hu,g.positive,hc,hh,
    g.gen.eventually (eventually_gt_atTop 0)] with i hi he hs hc hh hn
  have hl := L_pos hn
  have hδn := (le_div_iff₀ hl).mp hh
  have hp : (0:ℝ) < N i := (mul_pos hδ hl).trans_le hδn
  have hx : initial (N i) <+: W (n i) := by rw [initial_at hc]; exact List.take_prefix _ _
  have hm := (hi _ hx).compare hs (Nat.cast_pos.mp hp)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (windowError_nn _ _ _)]
  refine (windowError_le.mpr hm).trans_lt ((div_lt_iff₀ hp).mpr ?_)
  linarith [mul_le_mul_of_nonneg_left hδn hε.le,mul_pos hu hl]

end WindowSeq
end RunAppend

end PrefixFit

noncomputable section OffWindows

/-! Outside the central range the exponential gap between fives and
length dominates any subexponential window size. -/
open Real Filter Topology Set
open scoped goldenRatio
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

end OffWindows

noncomputable section Transition

/-! The critical window theorem, uniform over all prefixes and over
compact intervals of normalized logarithmic width. -/
open Real Filter Topology Set
open scoped goldenRatio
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

end Transition
