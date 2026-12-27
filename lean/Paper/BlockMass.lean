module

public import Paper.WindowFit

@[expose] public section

/-! Scaling the length of a fixed descendant by its natural weight. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
namespace RunAppend

theorem discount_span {n h j : ℕ} (hl : h+j ≤ n) (hj : j ≤ h) (k : ℕ) :
    discount k (n-h) j * span h j = discount k n 0 := by
  rw [discount,discount,Nat.sub_zero,span,branch,show 1-ρ=q by linarith [rho_q],q,
    ←pow_mul,←pow_add,mul_assoc,←pow_add,show n-h-j+(h-j+2*j)=n by omega]

theorem discount_length (n k : ℕ) : discount k n 0 * lengthR n = scaledL n k := by
  rw [discount,Nat.sub_zero,scaledL,mul_assoc]

variable {n k : ℕ → ℕ}

theorem Aligned.bounded (g : Aligned n k) :
    ∀ᶠ i in atTop, scaledL (n i) (k i) ∈ Icc (1/2:ℝ) 4 := by
  filter_upwards [g.active,g.top.eventually ample] with i hi hu
  constructor <;> linarith [abs_le.mp (length_profile hi),shape_bounds (peak (n i) (k i)),hu.1]

theorem Aligned.base_lower (g : Aligned n k) (h j : ℕ) :
    ∀ᶠ i in atTop, 1/2 ≤ discount (k i) (n i-h) j * lengthR (n i) := by
  filter_upwards [g.bounded,g.gen.eventually (eventually_gt_atTop 0)] with i hi hn
  refine hi.1.trans ?_
  rw [←discount_length]
  apply mul_le_mul_of_nonneg_right _ (L_pos hn).le
  rw [discount,discount,Nat.sub_zero]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one rho_pos.le rho_lt.le (by omega)) (pow_pos goldenRatio_pos _).le

theorem discount_block {n h j : ℕ} (hn : 0 < n) (hl : h+j ≤ n) (hj : j ≤ h) (k : ℕ) :
    discount k (n-h) j * sizeR (block n h j) =
      scaledL n k * (sizeR (block n h j)/lengthR n / span h j) := by
  rw [←discount_length,←discount_span hl hj k]
  have := span_pos h j
  have := L_pos hn
  field_simp

theorem Aligned.block_mass (g : Aligned n k) {h j : ℕ} (hj : j ≤ h) :
    Tendsto (fun i => discount (k i) (n i-h) j * sizeR (block (n i) h j) -
      shape (peak (n i) (k i))) atTop (𝓝 0) := by
  have hb := ((block_size g.gen hj).div_const (span h j)).sub_const 1
  rw [div_self (span_pos _ _).ne',sub_self] at hb
  have he := (hb.abs.const_mul 4).add ((rootM_top.comp g.top).const_div_atTop profileLConst)
  rw [abs_zero,mul_zero,zero_add] at he
  refine approach_zero ?_ he
  filter_upwards [g.active,g.bounded,g.gen.eventually (eventually_gt_atTop (h+j))] with i hi hu hn
  rw [discount_block (by omega) (by omega) hj]
  refine (abs_sub_le _ (scaledL (n i) (k i)) _).trans
    (add_le_add ?_ (length_profile hi))
  rw [←mul_sub_one,abs_mul,abs_of_nonneg (by linarith [hu.1] : 0 ≤ scaledL (n i) (k i))]
  exact mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _)

structure WindowSeq (n k s : ℕ → ℕ) (z : ℝ) : Prop extends Centered n k where
  positive : ∀ᶠ i in atTop, 0 < s i
  norm : Tendsto (fun i => width (k i) (s i)) atTop (𝓝 z)

namespace WindowSeq
variable {s : ℕ → ℕ} {z : ℝ} (g : WindowSeq n k s z)
include g

theorem nn : 0 ≤ z := ge_of_tendsto g.norm (g.positive.mono fun _ hi => width_nn _ hi)

theorem high (h j : ℕ) :
    ∀ᶠ i in atTop, Strip (k i) (highD (k i) (s i)) (n i-h) j :=
  g.strip h j (.of_forall fun _ => by unfold highD; omega)
    (highD_limit g.top g.positive g.norm)

theorem high_toll (h j : ℕ) :
    Tendsto (fun i => toll (k i) (highD (k i) (s i)) (s i) (n i-h) j) atTop (𝓝 0) :=
  g.toll_limit h j (g.positive.mono fun _ hi => highD_cost _ hi)

theorem small_pad (h j : ℕ) :
    Tendsto (fun i => discount (k i) (n i-h) j * (s i:ℝ)) atTop (𝓝 0) := by
  refine approach_zero ?_ (g.high_toll h j)
  filter_upwards [g.high h j] with i hi
  have hp := discount_pos (k i) (n i-h) j
  rw [abs_of_nonneg (by positivity)]
  refine le_trans ?_ (hi.cost _)
  have he : (1:ℝ) ≤ 2000*((↑(n i-h:ℕ):ℝ)+1) := by
    linarith [Nat.cast_nonneg (α:=ℝ) (n i-h)]
  linarith [mul_le_mul_of_nonneg_right he (by positivity :
    0 ≤ discount (k i) (n i-h) j * (s i:ℝ))]

theorem spare {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, (s i:ℝ) ≤ ε * lengthR (n i) := by
  filter_upwards [(g.small_pad 0 0).eventually (ge_mem_nhds (half_pos hε)),
    g.base_lower 0 0] with i hi hl
  apply le_of_mul_le_mul_left _ (discount_pos (k i) (n i-0) 0)
  linarith [mul_le_mul_of_nonneg_left hl hε.le]

end WindowSeq
end RunAppend
