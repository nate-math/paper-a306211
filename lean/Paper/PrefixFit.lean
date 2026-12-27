module

public import Paper.WholeFit

@[expose] public section

/-! Descend through one incomplete child. All completed children have
the same profile. The remaining error can be made arbitrarily small. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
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
