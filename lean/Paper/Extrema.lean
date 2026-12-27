module

public import Paper.Exponent
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

/-! The extrema of the logarithmic spectra and a rigorous lower bound
for the number of fives in every sufficiently long prefix. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
namespace RunAppend

theorem interval_extremes {f : ℕ → ℝ} {a b l u : ℝ} (hab : a ≤ b)
    (bounded : ∀ᶠ n in atTop, f n ∈ Icc l u)
    (spectrum : ∀ v, MapClusterPt v atTop f ↔ v ∈ Icc a b) :
    liminf f atTop = a ∧ limsup f atTop = b := by
  have hl : IsBoundedUnder (· ≥ ·) atTop f :=
    isBoundedUnder_of_eventually_ge (bounded.mono fun _ h => h.1)
  have hu : IsBoundedUnder (· ≤ ·) atTop f :=
    isBoundedUnder_of_eventually_le (bounded.mono fun _ h => h.2)
  have ha := (spectrum a).mpr ⟨le_rfl,hab⟩
  have hb := (spectrum b).mpr ⟨hab,le_rfl⟩
  exact ⟨le_antisymm (ha.liminf_le hl)
      ((spectrum _).mp (MapClusterPt.liminf hu.isCoboundedUnder_ge hl)).1,
    le_antisymm ((spectrum _).mp (MapClusterPt.limsup hl.isCoboundedUnder_le hu)).2
      (hb.le_limsup hu)⟩

theorem length_extremes :
    liminf normL atTop = endpoint ∧ limsup normL atTop = φ*endpoint :=
  interval_extremes endpoints_lt.le growth_bounds length_spectrum

theorem scan_length_bound (a k : ℕ) (x : Word) : (scan a k x).length ≤ x.length+1 := by
  induction x generalizing a k with
  | nil => simp [scan]
  | cons b x ih =>
    rw [scan]; split
    · simp only [List.length_cons]; exact le_trans (ih _ _) (by omega)
    · simp only [List.length_cons]; exact Nat.succ_le_succ (ih _ _)

theorem R_length_bound (x : Word) : (R x).length ≤ x.length := by
  cases x with
  | nil => exact le_rfl
  | cons a x => exact scan_length_bound _ _ _

theorem L_double (n : ℕ) (hn : 0 < n) : L (n+1) ≤ 2*L n := by
  rw [L,W_pos_step hn,List.length_append,L]
  have := R_length_bound (W n)
  omega

theorem L_power (n : ℕ) : L n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases h : 0 < n
    · exact (L_double n h).trans (by rw [pow_succ]; omega)
    · rw [show n=0 by omega]; decide

theorem F_le_L (n : ℕ) : F n ≤ lengthR n := by
  rw [←Fstar_full]; exact counts_le 5 _

theorem rootF_bounds : ∀ᶠ n in atTop, rootF n ∈ Icc (0:ℝ) 2 := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : F n ≤ 2^n := (F_le_L n).trans (by unfold lengthR; exact_mod_cast L_power n)
  refine ⟨rpow_nonneg (F_nn n) _,(rpow_le_rpow (F_nn n) he (by positivity :
    0 ≤ 1/(n:ℝ))).trans_eq ?_⟩
  rw [←rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_one_div_cancel (by positivity),rpow_one]

theorem fives_extremes :
    liminf rootF atTop = exp floorG ∧ limsup rootF atTop = φ :=
  interval_extremes ((exp_le_exp.mpr floorG_high.le).trans_eq (exp_log goldenRatio_pos))
    rootF_bounds fives_spectrum

theorem prefix_rate_bounds : ∀ᶠ N in atTop, prefixRate N ∈ Icc (0:ℝ) 1 := by
  filter_upwards [Fstar_top.eventually (eventually_ge_atTop 1),eventually_gt_atTop 1] with N hf hn
  have hp := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  exact ⟨div_nonneg (log_nonneg hf) hp.le, (div_le_one hp).mpr
    (log_le_log (zero_lt_one.trans_le hf) (counts_le 5 N))⟩

theorem prefix_rate_extremes :
    liminf prefixRate atTop = floorG/log φ ∧ limsup prefixRate atTop = 1 :=
  interval_extremes ((div_le_one (log_pos one_lt_goldenRatio)).mpr floorG_high.le)
    prefix_rate_bounds prefix_rate_spectrum

theorem crossing_lower : (27:ℝ)/5 < crossing := by
  have h : log ((5:ℝ)^5 * 34^17) < log (22^22) := log_lt_log (by norm_num) (by norm_num)
  rw [log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at h
  push_cast at h
  have hl : G ((27/5)/2) < G (27/5) := by
    rw [G_low (by norm_num : ((27:ℝ)/5)/2 ≤ 3),G_high (by norm_num : (3:ℝ) ≤ 27/5),
      Ecurve,entropy,show (27:ℝ)/5-1=22/5 by norm_num,
      show (22:ℝ)/5-1=17/5 by norm_num, log_div (by norm_num : (22:ℝ) ≠ 0) (by norm_num),
      log_div (by norm_num : (17:ℝ) ≠ 0) (by norm_num)]
    rw [show (34:ℝ)=2*17 by norm_num,log_mul (by norm_num) (by norm_num)] at h
    linarith
  rcases lt_trichotomy (27/5:ℝ) crossing with he|he|he
  · exact he
  · rw [he,←crossing_eq] at hl; exact (lt_irrefl _ hl).elim
  · exact (hl.asymm (crossing_right he (by linarith [c_bounds.1]))).elim

theorem floorG_lower : 0.9 < floorG/log φ := by
  have h : log (φ^23) < log (2^16) := by
    apply log_lt_log (pow_pos goldenRatio_pos _)
    exact (pow_lt_pow_left₀ phi_bounds.2 goldenRatio_pos.le (by decide : (23:ℕ) ≠ 0)).trans
      (by norm_num)
  rw [Real.log_pow,Real.log_pow] at h
  push_cast at h
  have hu := G_low_lt (by norm_num : (0:ℝ) < 27/5/2)
      (show 27/5/2 < crossing/2 by linarith [crossing_lower])
      (by linarith [crossing_bounds.2])
  rw [G_low (by norm_num : (27:ℝ)/5/2 ≤ 3),←crossing_eq] at hu
  rw [lt_div_iff₀ (log_pos one_lt_goldenRatio),floorG]
  linarith [log_pos (by norm_num : (1:ℝ) < 2)]

theorem prefix_growth_lower :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^(0.9:ℝ) < Fstar N := by
  have hh := floorG_lower
  rw [←prefix_rate_extremes.1] at hh
  have hl : IsBoundedUnder (· ≥ ·) atTop prefixRate :=
    isBoundedUnder_of_eventually_ge (prefix_rate_bounds.mono fun _ h => h.1)
  filter_upwards [eventually_lt_of_lt_liminf hh hl,eventually_gt_atTop 1,
    Fstar_top.eventually (eventually_gt_atTop 0)] with N h hn hp
  have hz : (1:ℝ) < N := by exact_mod_cast hn
  rw [prefixRate,lt_div_iff₀ (log_pos hz)] at h
  rw [rpow_def_of_pos (by linarith : 0 < (N:ℝ)),←lt_log_iff_exp_lt hp,mul_comm]
  exact h

end RunAppend
