module

public import Paper.Positions

@[expose] public section

/-! Uniformity over all prefix positions and explicit contrasting phases. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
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
