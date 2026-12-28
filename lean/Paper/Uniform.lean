module

public import Paper.Positions

@[expose] public section

noncomputable section Uniform

/-! Uniformity over all prefix positions and explicit contrasting phases. -/
open Real Filter Topology Set
open scoped goldenRatio
namespace RunAppend

def cutAt (n : ℕ) (x : ℝ) := ⌊x*lengthR n⌋₊

def positionError (n k : ℕ) (x : ℝ) :=
  let N := cutAt n x
  let t := phaseX n k
  let p := share n k
  |Fstar N/F n - fiveLaw t p x| + |deficit N/F n-threeLaw t p x| +
  |excess N/F n - oneLaw t p x|

variable {n k : ℕ → ℕ} {z : ℕ → ℝ} {t p x : ℝ}

theorem cut_le (n : ℕ) {x : ℝ} (hx : x ≤ 1) : cutAt n x ≤ L n :=
  Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hx)

theorem cut_part (hn : Tendsto n atTop atTop) (hz : ∀ᶠ i in atTop, 0 ≤ z i)
    (hx : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun i => part (cutAt (n i) (z i)) (n i)) atTop (𝓝 x) := by
  refine approach ?_ ((lengthR_top.comp hn).const_div_atTop 1) hx
  filter_upwards [hz,hn.eventually (eventually_gt_atTop 0)] with i hi hp
  have hl := L_pos hp
  rw [part,cutAt,div_sub' hl.ne',abs_div,abs_of_pos hl]
  apply div_le_div_of_nonneg_right _ hl.le
  rw [abs_le]
  constructor <;> linarith [Nat.floor_le (mul_nonneg hi hl.le),
    Nat.lt_floor_add_one (z i*lengthR (n i))]

theorem Regime.laws (g : Regime n k t p) (hx : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun i => fiveLaw (phaseX (n i) (k i)) (share (n i) (k i)) (z i))
      atTop (𝓝 (fiveLaw t p x)) ∧
    Tendsto (fun i => threeLaw (phaseX (n i) (k i)) (share (n i) (k i)) (z i))
      atTop (𝓝 (threeLaw t p x)) ∧
    Tendsto (fun i => oneLaw (phaseX (n i) (k i)) (share (n i) (k i)) (z i))
      atTop (𝓝 (oneLaw t p x)) := by
  have h₁ := (wt_cont g.low).tendsto.comp g.aspect
  have h₂ := (wt_cont g.half).tendsto.comp (g.aspect.div_const 2)
  have hf := law_tendsto (wt_prob g.low) h₁ hx
  have hh := law_tendsto (wt_prob g.half) h₂ hx
  have hl := (g.split.mul hf).add ((g.split.const_sub 1).mul hh)
  have hr := ((g.split.mul ((response_cont wt_pos).tendsto.comp h₁)).mul hf).add
    (((g.split.const_sub 1).mul ((response_cont wt_pos).tendsto.comp h₂)).mul hh)
  exact ⟨hl,hl.add hr,hr⟩

theorem Regime.cut_error (g : Regime n k t p) (hz : ∀ᶠ i in atTop, z i ∈ Icc (0:ℝ) 1)
    (hx : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun i => positionError (n i) (k i) (z i)) atTop (𝓝 0) := by
  obtain ⟨h₁,h₂,h₃⟩ := g.positions
    (hz.mono fun i hi => cut_le (n i) hi.2) (cut_part g.gen (hz.mono fun i hi => hi.1) hx)
  obtain ⟨l₁,l₂,l₃⟩ := g.laws hx
  have hh := (((h₁.sub l₁).abs).add (h₂.sub l₂).abs).add (h₃.sub l₃).abs
  rw [sub_self,sub_self,sub_self,abs_zero,zero_add,zero_add] at hh
  exact hh

theorem top_bracket (hn : Tendsto n atTop atTop)
    (hb : ∀ᶠ i in atTop, Bracket (n i) (k i)) : Tendsto k atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have ht : Tendsto (fun i => phaseX (n i) b) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hn).atTop_div_const (by positivity : (0:ℝ) < 2^b)
  filter_upwards [ht.eventually (eventually_gt_atTop (2*c)),hb] with i hi hh
  exact le_of_not_ge (fun h => (not_le.mpr hi) ((phase_down _ h).trans hh.2.2))

theorem extract_choices (hn : Tendsto n atTop atTop) (hk : Tendsto k atTop atTop)
    (hb : ∀ᶠ i in atTop, Bracket (n i) (k i)) :
    ∃ t p : ℝ, ∃ w : ℕ → ℕ, StrictMono w ∧ Regime (n ∘ w) (k ∘ w) t p := by
  obtain ⟨t,ht,w,hw,hx⟩ := isCompact_Icc.tendsto_subseq' (hb.mono fun i hi => hi.2).frequently
  obtain ⟨p,hp,v,hv,hs⟩ := isCompact_Icc.tendsto_subseq
    (fun i => share_mem (n (w i)) (k (w i)))
  have hh := (hw.comp hv).tendsto_atTop
  exact ⟨t,p,w ∘ v,hw.comp hv,hn.comp hh,hk.comp hh,ht,hp,hx.comp hv.tendsto_atTop,hs⟩

theorem uniform_positions {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k, Bracket n k → ∀ x ∈ Icc (0:ℝ) 1, positionError n k x < ε := by
  by_contra hh
  rw [eventually_atTop] at hh
  push Not at hh
  choose n hn k hk z hz he using hh
  have ht : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have hb : ∀ᶠ i in atTop, Bracket (n i) (k i) := Eventually.of_forall hk
  obtain ⟨t,p,w,hw,g⟩ := extract_choices ht (top_bracket ht hb) hb
  obtain ⟨x,_,v,hv,hx⟩ := isCompact_Icc.tendsto_subseq (fun i => hz (w i))
  have hu := (g.comp hv.tendsto_atTop).cut_error
    (Eventually.of_forall (fun i => hz (w (v i)))) hx
  obtain ⟨i,hi⟩ := (hu.eventually (gt_mem_nhds hε)).exists
  exact (not_lt.mpr (he (w (v i)))) hi

theorem cut_rho (g : Regime n k t p) :
    Tendsto (fun i => Fstar (cutAt (n i) ρ)/F (n i)) atTop
      (𝓝 (p*wt t+(1-p)*wt (t/2))) := by
  have hh := (g.positions (Eventually.of_forall (fun i => cut_le (n i) rho_lt.le))
    (cut_part g.gen (Eventually.of_forall fun _ => rho_pos.le) tendsto_const_nhds)).1
  rw [fiveLaw,law_mid (wt_prob g.low),law_mid (wt_prob g.half)] at hh
  exact hh

theorem position_examples :
    Tendsto (fun i => Fstar (cutAt (4*2^i) ρ)/F (4*2^i)) atTop (𝓝 (2/3)) ∧
    Tendsto (fun i => Fstar (cutAt (6*2^i) ρ)/F (6*2^i)) atTop (𝓝 (1/2)) := by
  have h₁ := cut_rho (regime_left (along_top (by norm_num : (0:ℝ) < 4))
    (k:=id) tendsto_id (by linarith [c_bounds.2]) (by linarith [crossing_bounds.1])
    (along_phase (by norm_num)))
  have h₂ := cut_rho (regime_right (along_top (by norm_num : (0:ℝ) < 6))
    (k:=id) tendsto_id crossing_bounds.2 (by linarith [c_bounds.1])
    (along_phase (by norm_num)))
  have h (m i : ℕ) : along m i = m*2^i := by
    rw [along,←Nat.cast_ofNat (n:=2),←Nat.cast_pow,←Nat.cast_mul,Nat.floor_natCast]
  rw [show along 4 = fun i => 4*2^i by simpa using funext (h 4)] at h₁
  rw [show along 6 = fun i => 6*2^i by simpa using funext (h 6)] at h₂
  norm_num [wt,min_def] at h₁ h₂
  exact ⟨h₁,h₂⟩

end RunAppend

end Uniform

noncomputable section ShiftRatio

/-! The generation shift estimate in its uniform form. A fixed signed
increment is written as a forward shift a and a backward shift h. -/
open Real Filter Topology Set
open scoped goldenRatio
namespace RunAppend

def shiftMix (a h : ℕ) (x p : ℝ) :=
  p*(wt x^h/wt x^a)+(1-p)*(wt (x/2)^h/wt (x/2)^a)

theorem Regime.mixture {n k : ℕ → ℕ} {x p : ℝ}
    (g : Regime n k x p) (a h : ℕ) :
    Tendsto (fun i => shiftMix a h (phaseX (n i) (k i)) (share (n i) (k i))) atTop
      (𝓝 (shiftMix a h x p)) := by
  have hl := (wt_cont g.low).tendsto.comp g.aspect
  have hr := (wt_cont g.half).tendsto.comp (g.aspect.div_const 2)
  have hu : (wt x)^a ≠ 0 := (pow_pos wt_pos _).ne'
  have hv : (wt (x/2))^a ≠ 0 := (pow_pos wt_pos _).ne'
  exact (g.split.mul ((hl.pow h).div (hl.pow a) hu)).add
    ((g.split.const_sub 1).mul ((hr.pow h).div (hr.pow a) hv))

theorem shift_uniform (a h : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k, Bracket n k →
      |F (n-h+a)/F n - shiftMix a h (phaseX n k) (share n k)| < ε := by
  by_contra hh
  rw [eventually_atTop] at hh
  push Not at hh
  choose n hn k hk he using hh
  have ht : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have hb : ∀ᶠ i in atTop, Bracket (n i) (k i) := Eventually.of_forall hk
  obtain ⟨t,p,w,_,g⟩ := extract_choices ht (top_bracket ht hb) hb
  have hu := ((g.shift a h).sub (g.mixture a h)).abs
  rw [shiftMix,sub_self,abs_zero] at hu
  obtain ⟨i,hi⟩ := (hu.eventually (gt_mem_nhds hε)).exists
  exact (not_lt.mpr (he (w i))) hi

end RunAppend

end ShiftRatio

noncomputable section PeakMax

/-! The sharp constant for the frequency of fives, determined by a
tangent to the normal distribution function. -/
open Real Filter Topology Set
open scoped goldenRatio
namespace RunAppend

def pivot (y : ℝ) := y*(τ-Φ y)-density y
def bump (y : ℝ) := gaussian y/shape y
def scaledBump (y : ℝ) := √c*bump y

theorem pivot_diff (y : ℝ) : HasDerivAt pivot (τ-Φ y) y := by
  convert ((hasDerivAt_id' y).mul ((Φ_deriv y).const_sub τ)).sub (density_deriv y) using 1
  · rfl
  · ring

theorem pivot_strict : StrictMono pivot := by
  apply strictMono_of_deriv_pos
  intro y
  rw [(pivot_diff y).deriv]
  linarith [(Φ_bounds y).2,tau_bounds.1]

theorem pivot_root : ∃ y ∈ Ioo (0:ℝ) 1, pivot y = 0 := by
  have h : Continuous pivot := continuous_iff_continuousAt.mpr fun y => (pivot_diff y).continuousAt
  exact intermediate_value_Ioo zero_le_one h.continuousOn
    ⟨by rw [pivot,zero_mul]; linarith [density_pos 0],
      by rw [pivot,one_mul]; linarith [(Φ_bounds 1).2,density_bound 1,tau_bounds.1]⟩

def yStar := Classical.choose pivot_root
def sharp := √(5*φ*c)/2 * yStar

theorem yStar_pos : 0 < yStar := (Classical.choose_spec pivot_root).1.1
theorem yStar_eq : yStar*(τ-Φ yStar) = density yStar :=
  sub_eq_zero.mp (Classical.choose_spec pivot_root).2
theorem yStar_unique {y : ℝ} (h : y*(τ-Φ y) = density y) : y = yStar :=
  pivot_strict.injective (show pivot y = pivot yStar by rw [pivot,pivot,h,yStar_eq,sub_self,sub_self])

theorem sharp_pos : 0 < sharp := by
  have := c_pos
  have := goldenRatio_pos
  have := yStar_pos
  unfold sharp; positivity

theorem bump_pos (x : ℝ) : 0 < bump x :=
  div_pos (gaussian_pos x) (zero_lt_one.trans_le (shape_bounds x).1)

theorem bump_cont : Continuous bump := gaussian_cont.div shape_cont
  (fun x => (zero_lt_one.trans_le (shape_bounds x).1).ne')
theorem scaledBump_cont : Continuous scaledBump := continuous_const.mul bump_cont

theorem scaledBump_form (y : ℝ) :
    scaledBump y = √(5*φ*c)/2*(density y/(τ-Φ y)) := by
  rw [scaledBump,bump,gaussian,shape,sqrt_mul (mul_pos (by norm_num) goldenRatio_pos).le,
    sqrt_mul (by norm_num : (0:ℝ) ≤ 5)]
  have h : 0 < τ-Φ y := by linarith [tau_bounds.1,(Φ_bounds y).2]
  field_simp

theorem scaledBump_star : scaledBump yStar = sharp := by
  have h : 0 < τ-Φ yStar := by linarith [tau_bounds.1,(Φ_bounds yStar).2]
  rw [scaledBump_form,←yStar_eq,mul_div_cancel_right₀ _ h.ne',sharp]

theorem tangent_strict (a : ℝ) {x : ℝ} (h : x ≠ a) :
    density x + a*Φ x < density a + a*Φ a := by
  let f (t : ℝ) := density t + a*Φ t
  have hc : Continuous f := density_cont.add (continuous_const.mul Φ_cont)
  rcases lt_or_gt_of_ne h with hl|hr
  · have hm : StrictMonoOn f (Iic a) := by
      apply strictMonoOn_of_deriv_pos (convex_Iic _) hc.continuousOn
      intro t ht
      rw [interior_Iic,mem_Iio] at ht
      exact (mills_function a t).deriv.symm ▸ mul_pos (sub_pos.mpr ht) (density_pos t)
    exact hm (mem_Iic.mpr hl.le) (mem_Iic.mpr le_rfl) hl
  · have hm : StrictAntiOn f (Ici a) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _) hc.continuousOn
      intro t ht
      rw [interior_Ici,mem_Ioi] at ht
      rw [show deriv f t = _ from (mills_function a t).deriv]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr ht) (density_pos t)
    exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr.le) hr

theorem scaledBump_lt {x : ℝ} (hx : x ≠ yStar) : scaledBump x < sharp := by
  have h := c_pos
  have hp := goldenRatio_pos
  have he : 0 < τ-Φ x := by linarith [tau_bounds.1,(Φ_bounds x).2]
  rw [scaledBump_form,sharp]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  rw [div_lt_iff₀ he]
  linarith [tangent_strict yStar hx,yStar_eq]

theorem scaledBump_range (x : ℝ) : scaledBump x ∈ Icc (0:ℝ) sharp := by
  refine ⟨mul_nonneg (sqrt_nonneg _) (bump_pos x).le,?_⟩
  rcases eq_or_ne x yStar with he|he
  · rw [he,scaledBump_star]
  · exact (scaledBump_lt he).le

theorem bump_small {f : ℕ → ℝ} (h : Tendsto (fun i => |f i|) atTop atTop) :
    Tendsto (fun i => bump (f i)) atTop (𝓝 0) := by
  have he := (density_zero_of_abs h).const_mul (√φ)
  rw [mul_zero] at he
  exact squeeze_zero (fun i => (bump_pos _).le)
    (fun i => div_le_self (gaussian_pos _).le (shape_bounds _).1) he

theorem scaledBump_top : Tendsto scaledBump atTop (𝓝 0) := by
  have he := (density_top.const_mul (√φ)).const_mul (√c)
  rw [mul_zero,mul_zero] at he
  exact squeeze_zero (fun i => (scaledBump_range i).1)
    (fun i => mul_le_mul_of_nonneg_left (div_le_self (gaussian_pos _).le (shape_bounds _).1)
      (sqrt_nonneg _)) he

theorem response_rho : response ρ = 1/(φ*√5) := by
  have hp := goldenRatio_pos
  have hr := rho_pos
  have he : √5 = 2*φ-1 := by unfold goldenRatio; ring
  rw [response,div_eq_div_iff (by positivity) (by positivity),he,rho_expr]
  have hh : φ^2*φ=(φ+1)*φ := by rw [goldenRatio_sq]
  linarith [goldenRatio_sq]

end RunAppend

end PeakMax

noncomputable section AtPeak

/-! Near the peak, the positions become uniform. Away from every
bounded peak window the scaled height tends to zero. -/
open Real Filter Topology Set
open scoped goldenRatio
namespace RunAppend

variable {n k N : ℕ → ℕ} {x y t : ℝ}

def rootM (k : ℕ) := √((2:ℝ)^k)
def heightF (n k : ℕ) := rootM k * F n/lengthR n

theorem heightF_eq (n k : ℕ) :
    heightF n k = √((2:ℝ)^k)*scaledF n k/scaledL n k := by
  have hr := rho_pos
  have hp := goldenRatio_pos
  rw [heightF,rootM,scaledF,scaledL,←mul_assoc (φ^k),←mul_assoc (φ^k),
    mul_left_comm, mul_div_mul_left _ _ (mul_pos (pow_pos hp _) (pow_pos hr _)).ne']

theorem Aligned.central (h : Aligned n k)
    (hy : Tendsto (fun i => peak (n i) (k i)) atTop (𝓝 y)) :
    Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 c) := by
  have he := (((hy.div_atTop (root_top.comp h.top)).const_mul σ).add
    ((shift_dyadic 3).comp h.top)).add_const c
  rw [mul_zero,zero_add,zero_add] at he
  refine he.congr' ?_
  filter_upwards [h.active] with i hi
  have hp := sigma_pos
  simp only [Function.comp_apply,peak_formula hi,phaseX]
  field_simp
  rw [sq_sqrt (by positivity)]
  ring

theorem Aligned.peak_height (h : Aligned n k)
    (hy : Tendsto (fun i => peak (n i) (k i)) atTop (𝓝 y)) :
    Tendsto (fun i => heightF (n i) (k i)) atTop (𝓝 (bump y)) := by
  have he := h.fives (gaussian_cont.continuousAt.tendsto.comp hy)
  have hl := h.length (Φ_cont.continuousAt.tendsto.comp hy)
  exact (he.div hl (zero_lt_one.trans_le (shape_bounds y).1).ne').congr fun i =>
    (heightF_eq _ _).symm

theorem Aligned.off_height (h : Aligned n k)
    (hy : Tendsto (fun i => |peak (n i) (k i)|) atTop atTop) :
    Tendsto (fun i => heightF (n i) (k i)) atTop (𝓝 0) := by
  have he := (density_zero_of_abs hy).const_mul (√φ)
  rw [mul_zero] at he
  have hh := (h.fives he).div_const (1/2)
  rw [zero_div] at hh
  refine approach_zero ?_ hh
  filter_upwards [h.active,h.top.eventually ample] with i hi hu
  have hl : 1/2 ≤ scaledL (n i) (k i) := by
    linarith [abs_le.mp (length_profile hi),(shape_bounds (peak (n i) (k i))).1,hu.1]
  have hr := rho_pos
  have hp := goldenRatio_pos
  have hf : 0 ≤ scaledF (n i) (k i) := by unfold scaledF; have := F_nn (n i); positivity
  rw [heightF_eq,abs_of_nonneg (div_nonneg (by positivity) (by linarith))]
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hl

theorem Aligned.peak_positions (h : Aligned n k)
    (hy : Tendsto (fun i => peak (n i) (k i)) atTop (𝓝 y))
    (hc : ∀ᶠ i in atTop, N i ≤ L (n i)) (hxx : x ∈ Icc (0:ℝ) 1)
    (hx : Tendsto (fun i => part (N i) (n i)) atTop (𝓝 x)) :
    Tendsto (fun i => Fstar (N i)/F (n i)) atTop (𝓝 x) ∧
    Tendsto (fun i => deficit (N i)/F (n i)) atTop (𝓝 ((1+response ρ)*x)) ∧
    Tendsto (fun i => excess (N i)/F (n i)) atTop (𝓝 (response ρ*x)) := by
  have hg := regime_left h.gen h.top le_rfl crossing_window.1 (h.central hy)
  have hh := hg.positions hc hx
  simp only [threeLaw,fiveLaw,oneLaw,sub_self,zero_mul,one_mul,add_zero,wt_center,law_center hxx] at hh
  rw [add_mul,one_mul]
  exact hh

theorem phase_part : ∀ᶠ N in atTop, part N (loc N) ∈ Icc (1/2:ℝ) 1 := by
  filter_upwards [loc_top.eventually (eventually_gt_atTop 1)] with N hn
  have hl : L (loc N) ≤ 2*N := by
    have hh := L_double (loc N-1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hh
    have he := loc_lower (N:=N) (by omega)
    omega
  have hp := L_pos (n:=loc N) (by omega)
  rw [part,mem_Icc,le_div_iff₀ hp,div_le_one hp]
  exact ⟨by have : lengthR (loc N) ≤ 2*(N:ℝ) := by unfold lengthR; exact_mod_cast hl
            linarith,
    Nat.cast_le.mpr (loc_upper _)⟩

theorem peak_subseq (s : ℕ → ℝ) :
    (∃ y : ℝ, ∃ w : ℕ → ℕ, Tendsto w atTop atTop ∧ Tendsto (s ∘ w) atTop (𝓝 y)) ∨
    Tendsto (fun i => |s i|) atTop atTop := by
  by_cases h : Tendsto (fun i => |s i|) atTop atTop
  · exact .inr h
  rw [tendsto_atTop] at h
  push Not at h
  obtain ⟨b,hb⟩ := h
  have hh : ∃ᶠ i in atTop, s i ∈ Icc (-b) b := by
    exact hb.mono (fun i hi => abs_le.mp hi.le)
  obtain ⟨y,_,w,hw,he⟩ := isCompact_Icc.tendsto_subseq' hh
  exact .inl ⟨_,_,hw.tendsto_atTop,he⟩

end RunAppend

end AtPeak
