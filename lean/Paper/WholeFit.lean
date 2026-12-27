module

public import Paper.BlockMass

@[expose] public section

/-! A complete descendant block has the same transition profile as
its parent, for each fixed number of steps down the tree. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
namespace RunAppend

variable {n k s : ℕ → ℕ} {z : ℝ}

theorem Aligned.target (g : Aligned n k) {h j : ℕ} (hj : j ≤ h) (hz : 0 ≤ z) :
    Tendsto (fun i => discount (k i) (n i-h) j *
      sizeR (block (n i) h j)*retainedMass (peak (n i) (k i)) z -
      passMass (peak (n i) (k i)) z) atTop (𝓝 0) := by
  have he := (g.block_mass hj).abs
  rw [abs_zero] at he
  refine approach_zero (Eventually.of_forall fun i => ?_) he
  have hm := retained_mem (peak (n i) (k i)) hz
  rw [←shape_retained,mul_comm (retainedMass _ _) _,←sub_mul,abs_mul,abs_of_nonneg hm.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hm.2

namespace WindowSeq
variable (g : WindowSeq n k s z) {h j : ℕ}
include g

theorem upper (hj : j ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ A : Set Word, |deviate (s i) A (block (n i) h j)| ≤
      mismatch (peak (n i) (k i)) z * sizeR (block (n i) h j) + ε*lengthR (n i) := by
  have he := ((g.target hj g.nn).sub (g.passage_limit h j
    (cut_shift g.top (highD_limit g.top g.positive g.norm) 2))).add (g.high_toll h j)
  rw [sub_zero,add_zero] at he
  filter_upwards [g.high h j,g.positive,g.base_lower h j,
    he.eventually (ge_mem_nhds (half_pos hε))] with i hi hs hl hu
  intro A
  have hh := event_passage hi hs A
  apply le_of_mul_le_mul_left _ (discount_pos (k i) (n i-h) j)
  unfold mismatch block at *
  linarith only [mul_le_mul_of_nonneg_left hl hε.le,hh,hu]

theorem lower (hj : j ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, deviate (s i) avoid (block (n i) h j) ≤
      -mismatch (peak (n i) (k i)) z * sizeR (block (n i) h j) + ε*lengthR (n i) := by
  rcases g.nn.eq_or_lt with hz|hz
  · subst z
    filter_upwards [g.gen.eventually (eventually_gt_atTop 0)] with i hi
    rw [mismatch_zero,neg_zero,zero_mul,zero_add]
    exact (avoid_nonpos _ _).trans (mul_nonneg hε.le (L_pos hi).le)
  obtain ⟨hd,ht⟩ := lowD_limit g.top g.positive g.norm hz
  have hh := g.strip h j (hd.mono fun _ hi => by omega) ht
  have htoll : Tendsto (fun i => toll (k i) (lowD (k i) (s i)) 1 (n i-h) j) atTop (𝓝 0) := by
    apply g.toll_limit
    filter_upwards [hd] with i hi
    rw [Nat.cast_one,one_mul]
    exact pow_le_pow_of_le_one rho_pos.le rho_lt.le (by omega)
  have he := (((g.passage_limit h j ht).sub (g.target hj hz.le)).add htoll).add (g.small_pad h j)
  rw [sub_zero,add_zero,add_zero] at he
  filter_upwards [g.positive,hh,cut_small g.top ht,hd,g.base_lower h j,
    he.eventually (ge_mem_nhds (half_pos hε))] with i hs hi hu hd hl he
  have ha := far_passage hi hu (lowD_radius hs (by omega))
  have hp := discount_pos (k i) (n i-h) j
  have hb := mul_le_mul_of_nonneg_left (padded_avoid (s:=s i) (d:=s i/3) (by omega)
    (block (n i) h j)) hp.le
  apply le_of_mul_le_mul_left _ hp
  rw [deviate,five_absent,mul_one,mismatch]
  unfold block at *
  linarith only [mul_le_mul_of_nonneg_left hl hε.le,ha,hb,he]

theorem whole (hj : j ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, WindowFit (s i) (mismatch (peak (n i) (k i)) z)
      (block (n i) h j) (ε*lengthR (n i)) := by
  filter_upwards [g.upper hj hε,g.lower hj hε] with i hu hl
  exact ⟨hu,hl⟩

end WindowSeq
end RunAppend
