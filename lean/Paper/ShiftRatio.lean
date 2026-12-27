module

public import Paper.Uniform

@[expose] public section

/-! The generation shift estimate in its uniform form. A fixed signed
increment is written as a forward shift a and a backward shift h. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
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
