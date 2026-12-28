module

public import Paper.EvenPrefix

@[expose] public section

noncomputable section FourPosition

/-! Inverting the four-count with bounded error in the logarithmic
position. The logarithmic correction becomes a power in A306222. -/
open Real Filter Topology
open scoped goldenRatio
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

end FourPosition

noncomputable section EvenLaw

/-! Two different limit distributions emerge on the log-position scale. -/
open Real Filter Topology Set
open scoped goldenRatio
namespace RunAppend

theorem log_ratio_pos {f g : ℕ → ℝ} {x : ℝ} (b : ℝ)
    (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop)
    (hx : 0 < x) (h : Tendsto (fun i => f i / g i) atTop (𝓝 x)) :
    Tendsto (fun i => logb b (f i)-logb b (g i)) atTop (𝓝 (logb b x)) := by
  refine ((h.log hx.ne').div_const (log b)).congr' ?_
  filter_upwards [hf.eventually (eventually_gt_atTop 0),hg.eventually (eventually_gt_atTop 0)]
    with i hi hj
  exact logb_div hi.ne' hj.ne'

theorem relative_count {A Y : ℕ → ℝ} {a x : ℝ} {f : ℕ → ℕ}
    (hf : Tendsto f atTop atTop) (ha : a ≠ 0)
    (hy : ∀ᶠ N in atTop, 0 < Y N)
    (he : Tendsto (fun N => A N/Y N) atTop (𝓝 a))
    (hm : Tendsto (fun N => Y (f N)/Y N) atTop (𝓝 x)) :
    Tendsto (fun N => A (f N)/A N) atTop (𝓝 x) := by
  have h := ((he.comp hf).div he ha).mul hm
  rw [div_self ha,one_mul] at h
  refine h.congr' ?_
  filter_upwards [hy,hf.eventually hy] with N hl hu
  change A (f N)/Y (f N)/(A N/Y N) * (Y (f N)/Y N) = _
  by_cases hN : A N = 0
  · simp [hN]
  field_simp

theorem even_ratios {f : ℕ → ℕ} {x : ℝ}
    (hf : Tendsto f atTop atTop) (hx : 0 < x)
    (h : Tendsto (fun N => timeN (f N)/timeN N) atTop (𝓝 x)) :
    Tendsto (fun N => counts 2 (f N)/counts 2 N) atTop (𝓝 (x^3)) ∧
    Tendsto (fun N => counts 4 (f N)/counts 4 N) atTop (𝓝 (x^4)) := by
  have hl : Tendsto (fun N => logTime (f N)/logTime N) atTop (𝓝 1) := by
    have he := ((log_ratio_pos 2 (time_top.comp hf) time_top hx h).div_atTop logTime_top).add_const 1
    rw [zero_add] at he
    refine he.congr' ?_
    filter_upwards [logTime_top.eventually (eventually_gt_atTop 0)] with N hn
    change (logTime (f N)-logTime N)/logTime N+1 = _
    rw [sub_div,div_self hn.ne',sub_add_cancel]
  have hp := time_top.eventually (eventually_gt_atTop 0)
  constructor
  · refine relative_count (Y:=fun N => timeN N^3*logTime N) hf (by norm_num) ?_ two_equiv ?_
    · filter_upwards [hp,logTime_top.eventually (eventually_gt_atTop 0)] with N ht hN
      exact mul_pos (pow_pos ht _) hN
    · simpa only [mul_one,div_pow,div_mul_div_comm] using (h.pow 3).mul hl
  · refine relative_count (Y:=fun N => timeN N^4) hf (by norm_num) ?_ four_equiv ?_
    · exact hp.mono fun N hn => pow_pos hn _
    · simpa only [div_pow] using h.pow 4

theorem floor_time {f : ℕ → ℝ} {x : ℝ} (hf : Tendsto f atTop atTop)
    (h : Tendsto (fun N => logb φ (f N)/timeN N) atTop (𝓝 x)) :
    Tendsto (fun N => timeN ⌊f N⌋₊/timeN N) atTop (𝓝 x) := by
  have h₁ : Tendsto (fun N => (⌊f N⌋₊:ℝ)/f N) atTop (𝓝 1) := by
    refine const_approach ?_ (hf.const_div_atTop 1)
    filter_upwards [hf.eventually (eventually_gt_atTop 0)] with N hn
    rw [div_sub' hn.ne',abs_div,abs_of_pos hn]
    apply div_le_div_of_nonneg_right _ hn.le
    rw [abs_le]
    constructor <;> linarith [Nat.floor_le hn.le,Nat.lt_floor_add_one (f N)]
  have h₂ := (log_ratio_one φ (tendsto_natCast_atTop_atTop.comp
    (tendsto_nat_floor_atTop.comp hf)) hf h₁).div_atTop time_top
  have h₃ := h₂.add h
  rw [zero_add] at h₃
  refine h₃.congr fun N => ?_
  simp only [Function.comp_apply,timeN,sub_div,sub_add_cancel]

def logChance (i N : ℕ) (x : ℝ) :=
  chance i N (fun j => log (j:ℝ)/log N ≤ x)
def linearChance (i N : ℕ) (x : ℝ) :=
  chance i N (fun j => (j:ℝ)/N ≤ x)

theorem logChance_eq (i : ℕ) {N : ℕ} (hn : 1 < N) {x : ℝ} (hx : x ≤ 1) :
    logChance i N x = counts i ⌊(N:ℝ)^x⌋₊/counts i N := by
  have h₀ : (1:ℝ) < N := by exact_mod_cast hn
  have hp := zero_lt_one.trans h₀
  apply chance_cut i N _ (Nat.floor_le_of_le
    ((rpow_le_rpow_of_exponent_le h₀.le hx).trans_eq (rpow_one _)))
  intro j hj
  rw [Nat.le_floor_iff (by positivity),div_le_iff₀ (log_pos h₀),log_le_iff_le_exp (by positivity),
    rpow_def_of_pos hp,mul_comm x]

theorem linearChance_eq (i : ℕ) {N : ℕ} (hn : 0 < N) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    linearChance i N x = counts i ⌊x*N⌋₊/counts i N := by
  apply chance_cut i N _ (Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) hx.2))
  intro j _
  rw [Nat.le_floor_iff (mul_nonneg hx.1 (by positivity)),div_le_iff₀ (by positivity)]

theorem logarithmic_law {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    Tendsto (fun N => logChance 2 N x) atTop (𝓝 (x^3)) ∧
    Tendsto (fun N => logChance 4 N x) atTop (𝓝 (x^4)) := by
  rcases hx.1.eq_or_lt with rfl|hp
  · have he (i : ℕ) (hi : i ≠ 1) : Tendsto (fun N => logChance i N 0) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 1] with N hn
      rw [logChance_eq i hn hx.2,rpow_zero,Nat.floor_one]
      have h : counts i 1 = 0 := by simp [counts,hist,initial,W,Ne.symm hi]
      rw [h,zero_div]
    simpa using And.intro (he 2 (by decide)) (he 4 (by decide))
  have hf : Tendsto (fun N : ℕ => (N:ℝ)^x) atTop atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun N : ℕ => logb φ ((N:ℝ)^x)/timeN N) atTop (𝓝 x) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [time_top.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop 0] with N hn hp'
    rw [logb_rpow_eq_mul_logb_of_pos (by positivity)]
    exact (mul_div_cancel_right₀ x hn.ne').symm
  obtain ⟨h₁,h₂⟩ := even_ratios (tendsto_nat_floor_atTop.comp hf) hp (floor_time hf hh)
  exact ⟨h₁.congr' ((eventually_gt_atTop 1).mono fun _ hn => (logChance_eq _ hn hx.2).symm),
    h₂.congr' ((eventually_gt_atTop 1).mono fun _ hn => (logChance_eq _ hn hx.2).symm)⟩

theorem linear_law {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun N => linearChance 2 N x) atTop (𝓝 1) ∧
    Tendsto (fun N => linearChance 4 N x) atTop (𝓝 1) := by
  have hf : Tendsto (fun N : ℕ => x*N) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hx.1
  have hh : Tendsto (fun N : ℕ => logb φ (x*N)/timeN N) atTop (𝓝 1) := by
    have he := (time_top.const_div_atTop (logb φ x)).add_const 1
    rw [zero_add] at he
    refine he.congr' ?_
    filter_upwards [time_top.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop 0] with N hn hp
    rw [logb_mul hx.1.ne' (by positivity),add_div,←timeN,div_self hn.ne']
  obtain ⟨h₁,h₂⟩ := even_ratios (tendsto_nat_floor_atTop.comp hf) zero_lt_one (floor_time hf hh)
  rw [one_pow] at h₁ h₂
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  exact ⟨h₁.congr' ((eventually_gt_atTop 0).mono fun _ hn => (linearChance_eq _ hn hx').symm),
    h₂.congr' ((eventually_gt_atTop 0).mono fun _ hn => (linearChance_eq _ hn hx').symm)⟩

end RunAppend

end EvenLaw
