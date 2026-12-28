module

public import Paper.Threshold

@[expose] public section

/-! The necessity in the growing-window criterion really uses monotonicity.
Allow the critical width only at generations of phase four. -/

open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
namespace RunAppend

def offPrefix (k : ℕ) := L (4*2^k)

theorem offPrefix_top : Tendsto offPrefix atTop atTop := by
  apply length_top.comp (f:=fun k : ℕ => 4*2^k)
  refine tendsto_atTop_mono (f:=fun k : ℕ => 2^k) (fun k => by omega) ?_
  exact tendsto_pow_atTop_atTop_of_one_lt (by decide)

theorem critical_away :
    Tendsto (fun k => TV (offPrefix k) (criticalSize 1 (offPrefix k))) atTop (𝓝 0) := by
  have hx : Tendsto (fun k => phaseX (loc (offPrefix k)) (id k)) atTop (𝓝 4) := by
    refine tendsto_const_nhds.congr fun k => ?_
    simp [offPrefix,loc_full,phaseX]
  have ha := Aligned.of_phase (n:=loc ∘ offPrefix) (k:=id) tendsto_id
    (show (4:ℝ) ∈ Ioo (2.7:ℝ) 5.5 by constructor <;> norm_num) hx
  have hw := ((criticalSize_scale zero_le_one).comp offPrefix_top).mul
    (width_factor offPrefix_top hx)
  refine TV_off (s:=criticalSize 1 ∘ offPrefix) (z:=1*√4) ha offPrefix_top
    (.of_forall fun _ => criticalSize_pos zero_le_one _) ?_ hx
    (show (4:ℝ) ≠ c by linarith [c_bounds.2])
  exact hw.congr' (((time_top.comp offPrefix_top).eventually (eventually_gt_atTop 0)).mono
    fun i h => width_factor_mul h _ _)

open Classical in
def sporadicSize (N : ℕ) :=
  if N ∈ range offPrefix then criticalSize 1 N else 1

theorem sporadic_windows :
    (∀ᶠ N in atTop, 0 < sporadicSize N ∧ sporadicSize N ≤ N) ∧
    Tendsto (fun N => TV N (sporadicSize N)) atTop (𝓝 0) ∧
    ¬ Tendsto (fun N => logWidth N (sporadicSize N)) atTop (𝓝 0) := by
  refine ⟨?_,?_,?_⟩
  · filter_upwards [criticalSize_valid zero_le_one, eventually_ge_atTop 1] with N hv hN
    unfold sporadicSize
    split
    · exact hv
    · exact ⟨by decide,hN⟩
  · have hs : Tendsto (fun N => TV N 1) atTop (𝓝 0) :=
      growing_windows_sharp (s:=fun _ => 1)
        ((eventually_ge_atTop 1).mono fun N hN => ⟨by decide,hN⟩)
        (by simp [logWidth,timeN])
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp critical_away ε hε)
    filter_upwards [Metric.tendsto_nhds.mp hs ε hε, eventually_ge_atTop (offPrefix k)] with N hN h
    unfold sporadicSize
    split
    next hmem =>
      obtain ⟨i,rfl⟩ := hmem
      apply hk
      by_contra! hi
      exact h.not_gt (L_strict (Nat.mul_lt_mul_of_pos_left
        (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) hi) (by decide)))
    next => exact hN
  · intro h
    have he := h.comp offPrefix_top
    have ht : Tendsto (fun k => logWidth (offPrefix k) (sporadicSize (offPrefix k)))
        atTop (𝓝 1) := by
      refine ((criticalSize_scale zero_le_one).comp offPrefix_top).congr fun k => ?_
      simp [sporadicSize]
    exact zero_ne_one (tendsto_nhds_unique he ht)

end RunAppend
