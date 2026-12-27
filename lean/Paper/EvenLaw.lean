module

public import Paper.Occurrence

@[expose] public section

/-! Two different limit distributions emerge on the log-position scale. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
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
