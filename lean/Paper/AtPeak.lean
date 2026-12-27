module

public import Paper.PeakMax
public import Paper.Extrema

@[expose] public section

/-! Near the peak, the positions become uniform. Away from every
bounded peak window the scaled height tends to zero. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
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
