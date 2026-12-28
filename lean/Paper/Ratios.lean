module

public import Paper.Growth

@[expose] public section

noncomputable section Ratios

/-! Backward and forward ratios, including the central truncation. -/

open Real Filter Topology Set
open scoped goldenRatio
namespace RunAppend

def wt (t : ℝ) := 1 - min (1/(t-1)) (1/2)
def share (n k : ℕ) := scaleB n k / pairSum n k

theorem share_mem (n k : ℕ) : share n k ∈ Icc (0:ℝ) 1 := by
  have hp := pairSum_pos n k
  exact ⟨div_nonneg (scaleB_pos n k).le hp.le,(div_le_one hp).mpr
    (le_add_of_nonneg_right (scaleB_pos n (k+1)).le)⟩

theorem share_other (n k : ℕ) : 1 - share n k = scaleB n (k+1) / pairSum n k := by
  rw [share,one_sub_div (pairSum_pos n k).ne',pairSum,add_sub_cancel_left]

theorem wt_mem {t : ℝ} (ht : 1 < t) (hu : t ≤ 8) :
    wt t ∈ Icc (1/2:ℝ) (9/10) := by
  have hl : 1/10 ≤ 1/(t-1) := by gcongr; linarith
  unfold wt
  exact ⟨by linarith [min_le_right (1/(t-1)) (1/2)],
    by linarith [le_min hl (show (1:ℝ)/10 ≤ 1/2 by norm_num)]⟩

theorem wt_pos {t : ℝ} : 0 < wt t := by
  unfold wt; linarith [min_le_right (1/(t-1)) (1/2)]

theorem wt_cont {t : ℝ} (ht : 1 < t) : ContinuousAt wt t :=
  continuousAt_const.sub ((continuousAt_const.div (continuousAt_id.sub continuousAt_const)
    (sub_pos.mpr ht).ne').min continuousAt_const)

theorem wt_center : wt c = ρ := by
  have he : 1/(c-1) = q := by
    rw [c,add_sub_cancel_left,div_eq_iff (by linarith [tau_bounds.1] : τ ≠ 0),mul_comm,tau_q]
  rw [wt,he,min_eq_left (by linarith [q_bounds.2] : q ≤ 1/2)]
  linarith [q_rho]

theorem top_rewind {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (h : ℕ) :
    Tendsto (fun i => n i-h) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hn.eventually (eventually_ge_atTop (b+h))] with i hi
  omega

variable {n k : ℕ → ℕ} {t : ℝ}

theorem phase_rewind (hn : Tendsto n atTop atTop) (hk : Tendsto k atTop atTop)
    (hx : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 t)) (h : ℕ) :
    Tendsto (fun i => phaseX (n i-h) (k i)) atTop (𝓝 t) := by
  have hp := hx.sub ((dyadic_top.comp hk).const_div_atTop (h:ℝ))
  rw [sub_zero] at hp
  refine hp.congr' ?_
  filter_upwards [hn.eventually (eventually_ge_atTop h)] with i hi
  simp only [phaseX,Nat.cast_sub hi,sub_div,Function.comp_apply]

theorem phase_advance (hk : Tendsto k atTop atTop)
    (hx : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 t)) (h : ℕ) :
    Tendsto (fun i => phaseX (n i+h) (k i)) atTop (𝓝 t) := by
  have hp := hx.add ((dyadic_top.comp hk).const_div_atTop (h:ℝ))
  rw [add_zero] at hp
  exact hp.congr fun i => by simp only [phaseX,Nat.cast_add,add_div,Function.comp_apply]

theorem phase_half (hx : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 t)) :
    Tendsto (fun i => phaseX (n i) (k i+1)) atTop (𝓝 (t/2)) :=
  (hx.div_const 2).congr (fun _ => (phase_next _ _).symm)

theorem phase_born (hk : Tendsto k atTop atTop) (ht : 1 < t)
    (hx : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 t)) :
    ∀ᶠ i in atTop, birth (k i) < n i := by
  have h : Tendsto (fun i => phaseX (birth (k i)) (k i)) atTop (𝓝 1) := by
    have he := ((shift_dyadic 3).comp hk).const_add 1
    rw [add_zero] at he
    refine he.congr fun i => ?_
    simp only [phaseX,birth,Function.comp_apply]
    push_cast
    field_simp; ring
  filter_upwards [(hx.sub h).eventually (lt_mem_nhds (sub_pos.mpr ht))] with i hi
  have hi : phaseX (birth (k i)) (k i) < phaseX (n i) (k i) := sub_pos.mp hi
  rw [phaseX,phaseX,div_lt_div_iff_of_pos_right (by positivity)] at hi
  exact_mod_cast hi

theorem phase_birth (hk : Tendsto k atTop atTop) (ht : 1 < t)
    (hx : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 t)) :
    Tendsto (fun i => ((n i-birth (k i):ℕ):ℝ)/2^(k i)) atTop (𝓝 (t-1)) := by
  have he := (hx.sub_const 1).sub ((shift_dyadic 3).comp hk)
  rw [sub_zero] at he
  refine he.congr' ?_
  filter_upwards [phase_born hk ht hx] with i hi
  rw [Nat.cast_sub hi.le]
  simp only [Function.comp_apply,phaseX,birth]
  push_cast
  field_simp; ring

theorem birth_top (hk : Tendsto k atTop atTop) (ht : 1 < t)
    (hx : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 t)) :
    Tendsto (fun i => n i-birth (k i)) atTop atTop := by
  have he := (phase_birth hk ht hx).pos_mul_atTop (sub_pos.mpr ht) (dyadic_top.comp hk)
  rw [←tendsto_natCast_atTop_iff (R:=ℝ)]
  exact he.congr fun i => div_mul_cancel₀ _ (by positivity)

theorem cutoff_limit (hk : Tendsto k atTop atTop) (ht : 1 < t)
    (hx : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 t)) :
    Tendsto (fun i => ((2^(k i)+1:ℕ):ℝ)/((n i-birth (k i):ℕ):ℝ)) atTop (𝓝 (1/(t-1))) := by
  have he := ((dyadic_top.comp hk).const_div_atTop (1:ℝ)).const_add 1
  rw [add_zero] at he
  refine (he.div (phase_birth hk ht hx) (sub_pos.mpr ht).ne').congr fun i => ?_
  simp only [Function.comp_apply,Pi.div_apply]
  push_cast
  rw [← div_div_div_cancel_right₀ (show (2:ℝ)^k i ≠ 0 by positivity)
    ((2:ℝ)^k i+1) ((n i-birth (k i):ℕ):ℝ),add_div ((2:ℝ)^k i) 1,div_self (by positivity : (2:ℝ)^k i ≠ 0)]

theorem average_limit {b J : ℕ → ℕ} {u : ℝ} (hb : Tendsto b atTop atTop)
    (hu : Tendsto (fun i => (J i:ℝ)/b i) atTop (𝓝 u)) :
    Tendsto (fun i => average (b i) (J i)/b i) atTop (𝓝 (min u (1/2))) := by
  exact approach ((hb.eventually (eventually_gt_atTop 0)).mono
    (fun _ hi => mean_fraction hi _))
    ((tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hb)).const_div_atTop 1)
    (hu.min tendsto_const_nhds)

theorem scale_partial (n k : ℕ) : scaleB n k = partialB (n-birth k) (2^k+1) := by
  simp [scaleB,partialB,chunk]

theorem scale_prev (hk : Tendsto k atTop atTop) (ht : 1 < t)
    (hx : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 t)) :
    Tendsto (fun i => scaleB (n i-1) (k i)/scaleB (n i) (k i)) atTop (𝓝 (wt t)) := by
  have h := birth_top hk ht hx
  refine ((average_limit h (cutoff_limit hk ht hx)).const_sub 1).congr' ?_
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with i hi
  rw [scale_partial,scale_partial,show n i-1-birth (k i) = n i-birth (k i)-1 by omega,backwards hi]

theorem scale_back (hn : Tendsto n atTop atTop) (hk : Tendsto k atTop atTop) (ht : 1 < t)
    (hx : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 t)) (h : ℕ) :
    Tendsto (fun i => scaleB (n i-h) (k i)/scaleB (n i) (k i)) atTop (𝓝 (wt t^h)) := by
  induction h with
  | zero =>
    rw [pow_zero]
    exact tendsto_const_nhds.congr fun i => (div_self (scaleB_pos (n i) (k i)).ne').symm
  | succ h ih =>
    rw [pow_succ']
    refine ((scale_prev hk ht (phase_rewind hn hk hx h)).mul ih).congr fun i => ?_
    rw [div_mul_div_cancel₀ (scaleB_pos (n i-h) (k i)).ne',Nat.sub_sub]

theorem scale_forward (hn : Tendsto n atTop atTop) (hk : Tendsto k atTop atTop) (ht : 1 < t)
    (hx : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 t)) (a : ℕ) :
    Tendsto (fun i => scaleB (n i+a) (k i)/scaleB (n i) (k i)) atTop (𝓝 ((wt t^a)⁻¹)) := by
  have he := scale_back ((tendsto_add_atTop_nat a).comp hn) hk ht (phase_advance hk hx a) a
  simpa only [Function.comp_apply,Nat.add_sub_cancel,inv_div] using
    he.inv₀ (pow_pos wt_pos a).ne'

theorem scale_shift (hn : Tendsto n atTop atTop) (hk : Tendsto k atTop atTop) (ht : 1 < t)
    (hx : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 t)) (a h : ℕ) :
    Tendsto (fun i => scaleB (n i-h+a) (k i)/scaleB (n i) (k i)) atTop (𝓝 (wt t^h/wt t^a)) := by
  rw [div_eq_mul_inv (wt t ^ h),mul_comm]
  refine ((scale_forward (top_rewind hn h) hk ht (phase_rewind hn hk hx h) a).mul
    (scale_back hn hk ht hx h)).congr fun i => ?_
  exact div_mul_div_cancel₀ (scaleB_pos _ _).ne'

theorem scale_rate (hn : Tendsto n atTop atTop) (hk : Tendsto k atTop atTop) (ht : 1 < t)
    (hx : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 t)) :
    Tendsto (fun i => log (scaleB (n i) (k i))/(n i:ℝ)) atTop (𝓝 (G t)) := by
  refine approach (g:=fun i => G (phaseX (n i) (k i))) ?_ (logPad_small.comp hn)
    ((G_cont (zero_lt_one.trans ht)).tendsto.comp hx)
  filter_upwards [phase_born hk ht hx,hn.eventually (eventually_gt_atTop 0)] with i hi hp
  rw [div_sub' (by positivity : (n i:ℝ) ≠ 0),abs_div,abs_of_nonneg (Nat.cast_nonneg (n i) (α:=ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  obtain ⟨ha,hb⟩ := scaleB_cost hi.le
  have hs := slackB_pos (n i)
  have hu := scaleB_pos (n i) (k i)
  have ha := log_le_log hu ha
  have hb := log_le_log (exp_pos _) hb
  rw [log_mul hs.ne' (exp_pos _).ne',log_exp] at ha
  rw [log_mul hs.ne' hu.ne',log_exp] at hb
  rw [abs_le,logPad,log_mul (by norm_num) hs.ne']
  unfold expo at ha hb
  unfold phaseX
  constructor <;> linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 6)]

theorem ratio_winner {A B : ℕ → ℝ} {u v : ℝ} (hn : Tendsto n atTop atTop)
    (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i)
    (ha : Tendsto (fun i => log (A i)/(n i:ℝ)) atTop (𝓝 u))
    (hb : Tendsto (fun i => log (B i)/(n i:ℝ)) atTop (𝓝 v)) (h : u < v) :
    Tendsto (fun i => A i/(A i+B i)) atTop (𝓝 0) := by
  have he := (hb.sub ha).pos_mul_atTop (sub_pos.mpr h) (tendsto_natCast_atTop_atTop.comp hn)
  have hh : Tendsto (fun i => B i/A i) atTop atTop := by
    refine (tendsto_exp_atTop.comp he).congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    simp only [Function.comp_apply,←sub_div,div_mul_cancel₀ _ (by positivity :
      (n i:ℝ) ≠ 0),←log_div (hB i).ne' (hA i).ne',exp_log (div_pos (hB i) (hA i))]
  refine (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 hh)).congr fun i => ?_
  simp only [Function.comp_apply]
  rw [one_add_div (hA i).ne',inv_div]

end RunAppend

end Ratios

noncomputable section Regime

/-! The two-scale decomposition is stable under every bounded shift in generation. -/
open Real Filter Topology Set
open scoped goldenRatio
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

end Regime
