module

public import Paper.Occurrence

@[expose] public section

/-! Inverting the four-count with bounded error in the logarithmic
position. The logarithmic correction becomes a power in A306222. -/
open Real Filter Topology
open scoped goldenRatio
noncomputable section
namespace RunAppend

def v4 (j : ℕ) := (48*(j:ℝ))^((1:ℝ)/4)
def inv4 (N : ℕ) := timeN N-2*logTime N
def invError := 8*(48*(clockE+8)+1)
def model4 (j : ℕ) := φ^(v4 j) * v4 j^(2*α)

theorem v4_pow (j : ℕ) : v4 j^4 = 48*(j:ℝ) := by
  rw [v4,←rpow_mul_natCast (by positivity)]
  norm_num

theorem v4_pos {j : ℕ} (hj : 0 < j) : 0 < v4 j := by unfold v4; positivity

theorem invError_pos : 0 < invError := by unfold invError; linarith [clockE_nn]

theorem inv4_bounds :
    ∀ᶠ N in atTop, 0 < timeN N ∧ timeN N/2 ≤ inv4 N ∧ inv4 N ≤ timeN N := by
  filter_upwards [time_top.eventually ((logb_small 2).eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))),time_top.eventually (eventually_gt_atTop 0),
    logTime_top.eventually (eventually_gt_atTop 0)] with N he hp hh
  change logTime N/timeN N ≤ 1/4 at he
  rw [div_le_iff₀ hp] at he
  unfold inv4
  exact ⟨hp,by linarith,by linarith⟩

theorem inv4_expansion :
    ∀ᶠ N in atTop, |inv4 N^4 - 48*main4 (timeN N)| ≤ 24*rem2 (timeN N) := by
  filter_upwards [inv4_bounds] with N hn
  obtain ⟨hp,h₁,h₂⟩ := hn
  have hi : 0 ≤ inv4 N := by linarith
  have hh : inv4 N^2+2*inv4 N*timeN N+3*timeN N^2 ≤ 6*timeN N^2 := by nlinarith
  have he : inv4 N^4 - 48*main4 (timeN N) =
      (2*logTime N)^2*(inv4 N^2+2*inv4 N*timeN N+3*timeN N^2) := by
    unfold inv4 logTime main4; ring
  rw [he,abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by unfold rem2 logTime; ring)

theorem inv4_approx :
    ∀ᶠ N in atTop, |inv4 N^4 - 48*counts 4 N| ≤ (48*(clockE+8)+1)*timeN N^3 := by
  filter_upwards [inv4_expansion,prefix_four,rem2_small] with N he hp hs
  rw [abs_le]
  constructor <;> linarith [abs_le.mp he,abs_le.mp hp,show 0 ≤ rem2 (timeN N) by
    unfold rem2; positivity]

theorem inv4_root {x v t : ℝ} (ht : 0 < t) (hv : 0 ≤ v) (hx : t/2 ≤ x)
    (he : |x^4-v^4| ≤ (48*(clockE+8)+1)*t^3) :
    |x-v| ≤ invError := by
  have hp : 0 < x := by linarith
  have hh : (t/2)^3 ≤ x^3+x^2*v+x*v^2+v^3 :=
    (pow_le_pow_left₀ (by positivity) hx 3).trans
      (by linarith [mul_nonneg (sq_nonneg x) hv,mul_nonneg hp.le (sq_nonneg v),pow_nonneg hv 3])
  rw [show x^4-v^4=(x-v)*(x^3+x^2*v+x*v^2+v^3) by ring,abs_mul,abs_of_pos (by positivity :
    0 < x^3+x^2*v+x*v^2+v^3)] at he
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (t/2)^3)
  exact ((mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans he).trans_eq
    (by unfold invError; ring)

theorem fourPosition_root :
    ∀ᶠ j in atTop, |inv4 (fourPosition j)-v4 j| ≤ invError := by
  filter_upwards [fourPosition_top.eventually inv4_bounds,fourPosition_top.eventually inv4_approx,
    eventually_gt_atTop 0] with j hn he hj
  apply inv4_root hn.1 (v4_pos hj).le hn.2.1
  rw [v4_pow]
  rw [counts,(fourPosition_spec hj).2.1] at he
  exact he

theorem fourPosition_log :
    ∀ᶠ j in atTop, |timeN (fourPosition j) - (v4 j+2*logb 2 (v4 j))| ≤ invError+4 := by
  filter_upwards [fourPosition_root,fourPosition_top.eventually inv4_bounds,
    (time_top.comp fourPosition_top).eventually (eventually_gt_atTop (4*invError)),
    eventually_gt_atTop 0] with j he hn hp hj
  have hp' : 4*invError < timeN (fourPosition j) := hp
  rw [abs_le] at he
  have hv := v4_pos hj
  have h₁ := dyadic_le hn.1 hv (by linarith [hn.2])
  have h₂ := dyadic_le hv (show 0 < timeN (fourPosition j)/2 by linarith [hn.1])
    (by linarith [hn.2])
  rw [logb_div hn.1.ne' (by norm_num),logb_self_eq_one (by norm_num)] at h₂
  unfold inv4 logTime at he
  rw [abs_le]
  constructor <;> linarith

theorem model4_pos {j : ℕ} (hj : 0 < j) : 0 < model4 j :=
  mul_pos (rpow_pos_of_pos goldenRatio_pos _) (rpow_pos_of_pos (v4_pos hj) _)

theorem model4_eq {j : ℕ} (hj : 0 < j) :
    φ^(v4 j+2*logb 2 (v4 j)) = model4 j := by
  rw [model4,rpow_add goldenRatio_pos]
  congr 1
  rw [rpow_def_of_pos goldenRatio_pos,rpow_def_of_pos (v4_pos hj)]
  unfold α logb
  congr 1
  ring

theorem fourPosition_order :
    ∀ᶠ j in atTop, φ^(-(invError+4))*model4 j ≤ (fourPosition j:ℝ) ∧
      (fourPosition j:ℝ) ≤ φ^(invError+4)*model4 j := by
  filter_upwards [fourPosition_log,eventually_gt_atTop 0] with j he hj
  have hp : 0 < (fourPosition j:ℝ) := Nat.cast_pos.mpr (hj.trans_le (fourPosition_ge j))
  have ht : φ^(timeN (fourPosition j)) = (fourPosition j:ℝ) :=
    rpow_logb goldenRatio_pos one_lt_goldenRatio.ne' hp
  rw [abs_le] at he
  rw [←ht,←model4_eq hj,←rpow_add goldenRatio_pos,←rpow_add goldenRatio_pos]
  constructor <;> apply rpow_le_rpow_of_exponent_le one_lt_goldenRatio.le <;> linarith

end RunAppend
