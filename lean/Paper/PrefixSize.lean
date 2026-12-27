module

public import Paper.Growth
public import Paper.Prefix

@[expose] public section

/-! Locating arbitrary prefixes on the logarithmic scale. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
namespace RunAppend

def counts (i N : ℕ) : ℝ := hist i N
def Fstar := counts 5
def timeN (N : ℕ) := logb φ N
def shiftN (N : ℕ) := (loc N:ℝ) - timeN N - logb 2 (timeN N)
def clockE := |logb φ (1/2)| + |logb φ (6^α*4)|

theorem clockE_nn : 0 ≤ clockE := by unfold clockE; positivity
theorem counts_mono (i : ℕ) : Monotone (counts i) :=
  fun _ _ h => Nat.cast_le.mpr (hist_mono i h)
theorem counts_nn (i N : ℕ) : 0 ≤ counts i N := Nat.cast_nonneg _
theorem counts_le (i N : ℕ) : counts i N ≤ N := Nat.cast_le.mpr (hist_le _ _)

theorem counts_full (i n : ℕ) : counts i (L n) = (countAt i n : ℝ) := by
  rw [counts, ←hist_full,Int.cast_natCast]
theorem Fstar_full (n : ℕ) : Fstar (L n) = F n := counts_full _ _

theorem loc_top : Tendsto loc atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_gt_atTop (L b)] with N hn
  exact (lt_of_not_ge (mt loc_iff.mp (not_le.mpr hn))).le

theorem locR_top : Tendsto (fun N => (loc N:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp loc_top

theorem time_top : Tendsto timeN atTop atTop :=
  (tendsto_logb_atTop one_lt_goldenRatio).comp tendsto_natCast_atTop_atTop

theorem time_mono {M N : ℕ} (hm : 0 < M) (h : M ≤ N) : timeN M ≤ timeN N :=
  logb_le_logb_of_le one_lt_goldenRatio (by positivity) (Nat.cast_le.mpr h)

theorem norm_log {n : ℕ} (hn : 0 < n) :
    logb φ (normL n) = logb 2 n - n + timeN (L n) := by
  have hp := L_pos hn
  have hr := rho_pos
  have hα : α * logb φ n = logb 2 n := by
    unfold α logb
    field_simp [(log_pos one_lt_goldenRatio).ne']
  rw [normL,logb_mul (by positivity) (by positivity),
    logb_mul (by positivity) hp.ne',
    logb_rpow_eq_mul_logb_of_pos (by positivity),hα,logb_pow,ρ,logb_inv,
    logb_self_eq_one one_lt_goldenRatio]
  unfold timeN lengthR; ring

theorem length_log_error :
    ∀ᶠ n : ℕ in atTop, |(n:ℝ)-timeN (L n)-logb 2 n| ≤ clockE := by
  filter_upwards [growth_bounds,eventually_gt_atTop 0] with n h hn
  have h₁ := logb_le_logb_of_le one_lt_goldenRatio (by norm_num) h.1
  have h₂ := logb_le_logb_of_le one_lt_goldenRatio (lt_of_lt_of_le (by norm_num) h.1) h.2
  rw [norm_log hn] at h₁ h₂
  rw [clockE,abs_le]
  constructor <;> linarith [neg_le_abs (logb φ (1/2)), le_abs_self (logb φ (6^α*4)),
    abs_nonneg (logb φ (1/2)), abs_nonneg (logb φ (6^α*4))]

theorem prefix_log_error :
    ∀ᶠ N : ℕ in atTop, |(loc N:ℝ)-timeN N-logb 2 (loc N)| ≤ clockE+1 := by
  have hs : Tendsto (fun N => loc N-1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [loc_top.eventually (eventually_ge_atTop (b+1))] with N h
    omega
  filter_upwards [loc_top.eventually length_log_error,hs.eventually length_log_error,
    loc_top.eventually (eventually_ge_atTop 2),eventually_gt_atTop 0] with N hu hl hn hp
  have ha := time_mono hp (loc_upper N)
  have hb := time_mono (lt_of_lt_of_le (show 0 < loc N-1 by omega) (generation_length _))
    (loc_lower (N:=N) (by omega)).le
  change timeN (L (loc N-1)) ≤ timeN N at hb
  have hc : logb 2 (loc N-1:ℕ) ≤ logb 2 (loc N) :=
    logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < loc N-1))
      (Nat.cast_le.mpr (by omega))
  have he : (↑(loc N-1:ℕ):ℝ) = (loc N:ℝ)-1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_one]
  rw [abs_le] at hu hl ⊢
  constructor <;> linarith

theorem logb_small (b : ℝ) :
    Tendsto (fun x : ℝ => logb b x/x) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero).div_const
    (log b)
  simpa only [Real.rpow_one, zero_div,logb,div_right_comm (log _) (log b)] using h

theorem time_relative {a b : ℕ → ℕ} {E : ℝ}
    (ha : Tendsto a atTop atTop)
    (h : ∀ᶠ i in atTop, |(a i:ℝ)-timeN (b i)-logb 2 (a i)| ≤ E) :
    Tendsto (fun i => timeN (b i)/(a i:ℝ)) atTop (𝓝 1) := by
  have h₁ : Tendsto (fun i => (a i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ha
  have h₂ := (logb_small 2).comp h₁
  have h₃ : Tendsto (fun i => ((a i:ℝ)-timeN (b i)-logb 2 (a i))/(a i:ℝ)) atTop (𝓝 0) := by
    refine approach_zero ?_ (h₁.const_div_atTop E)
    filter_upwards [h] with i hi
    rw [abs_div,abs_of_nonneg (show 0 ≤ (a i:ℝ) from Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right hi (by positivity)
  have he := (h₂.const_sub 1).sub h₃
  rw [sub_zero,sub_zero] at he
  refine he.congr' ?_
  filter_upwards [ha.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply,sub_div,div_self (by positivity : (a i:ℝ) ≠ 0)]
  ring

theorem time_loc : Tendsto (fun N => timeN N/(loc N:ℝ)) atTop (𝓝 1) :=
  time_relative (b:=id) loc_top prefix_log_error

theorem time_length : Tendsto (fun n => timeN (L n)/(n:ℝ)) atTop (𝓝 1) :=
  time_relative (a:=id) (b:=L) tendsto_id length_log_error

theorem log_ratio_one {f g : ℕ → ℝ} (b : ℝ)
    (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop)
    (h : Tendsto (fun i => f i/g i) atTop (𝓝 1)) :
    Tendsto (fun i => logb b (f i)-logb b (g i)) atTop (𝓝 0) := by
  have hu := (h.log (by norm_num)).div_const (log b)
  rw [log_one,zero_div] at hu
  refine hu.congr' ?_
  filter_upwards [hf.eventually (eventually_gt_atTop 0),hg.eventually (eventually_gt_atTop 0)]
    with i hi hj
  exact logb_div hi.ne' hj.ne'

theorem clock_shift :
    ∀ᶠ N : ℕ in atTop, |shiftN N| ≤ clockE+2 := by
  have hz := log_ratio_one 2 time_top locR_top time_loc
  filter_upwards [prefix_log_error,
    hz.eventually (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)] with N hn h
  rw [shiftN,abs_le]
  rw [abs_le] at hn
  constructor <;> linarith [h.1,h.2]

end RunAppend
