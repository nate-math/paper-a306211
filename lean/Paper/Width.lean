module

public import Paper.WindowBounds
public import Paper.Inserted

@[expose] public section

/-! Logarithmic window widths. The two cuts differ by O(k), which
is negligible on the square-root scale but absorbs all polynomial losses. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
namespace RunAppend

def width (k s : ℕ) := timeN s / rootM k
def highD (k s : ℕ) := ⌊timeN s⌋₊ + (2*k+32)
def lowD (k s : ℕ) := ⌊timeN s⌋₊ - (2*k+32)

theorem rootM_pos (k : ℕ) : 0 < rootM k := by unfold rootM; positivity
theorem rootM_sq (k : ℕ) : (rootM k)^2 = 2^k := sq_sqrt (by positivity)
theorem rootM_top : Tendsto rootM atTop atTop := root_top

theorem shift_root (a b : ℝ) :
    Tendsto (fun k : ℕ => (a*(k:ℝ)+b)/rootM k) atTop (𝓝 0) := by
  have hm : 1 < √(2:ℝ) := by nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),sqrt_nonneg 2]
  have he := ((tendsto_pow_const_div_const_pow_of_one_lt 1 hm).const_mul a).add
    (rootM_top.const_div_atTop b)
  rw [mul_zero,zero_add] at he
  refine he.congr fun k => ?_
  have hr : √(2:ℝ)^k = rootM k := by
    apply (sq_eq_sq₀ (by positivity) (rootM_pos _).le).mp
    rw [rootM_sq,←pow_mul,mul_comm,pow_mul,Real.sq_sqrt (by positivity)]
  rw [pow_one,hr,add_div,mul_div_assoc]

theorem width_nn (k : ℕ) {s : ℕ} (hs : 0 < s) : 0 ≤ width k s :=
  div_nonneg (time_nonneg hs) (rootM_pos k).le

theorem time_power {s : ℕ} (hs : 0 < s) : φ ^ timeN s = (s:ℝ) :=
  rpow_logb goldenRatio_pos one_lt_goldenRatio.ne' (by positivity)

theorem highD_cost (k : ℕ) {s : ℕ} (hs : 0 < s) :
    (s:ℝ)*ρ^highD k s ≤ ρ^(2*k) := by
  have hu : (s:ℝ) ≤ φ^(⌊timeN s⌋₊+32) := by
    rw [←time_power hs,←rpow_natCast]
    apply rpow_le_rpow_of_exponent_le one_lt_goldenRatio.le
    push_cast; linarith [Nat.lt_floor_add_one (timeN s)]
  have hp := rho_pos
  rw [highD,show ⌊timeN s⌋₊+(2*k+32) = ⌊timeN s⌋₊+32+2*k by omega,
    pow_add,←mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (by
    simpa only [←mul_pow,phi_rho,one_pow] using
      mul_le_mul_of_nonneg_right hu (pow_pos hp (⌊timeN s⌋₊+32)).le)

theorem lowD_radius {k s : ℕ} (hs : 0 < s) (ht : 8 ≤ lowD k s) :
    1000*φ^(k+lowD k s+1) ≤ ((s/3:ℕ):ℝ) := by
  have hm : 6000 ≤ φ^31 := by
    exact le_trans (b:=(1.6:ℝ)^31) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (by linarith [phi_bounds.1]) _)
  have he : 31+(k+lowD k s+1) ≤ ⌊timeN s⌋₊ := by unfold lowD at *; omega
  have hh : 6000*φ^(k+lowD k s+1) ≤ (s:ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right hm (pow_pos goldenRatio_pos _).le) ?_
    rw [←pow_add,←time_power hs,←rpow_natCast]
    apply rpow_le_rpow_of_exponent_le one_lt_goldenRatio.le
    exact (Nat.cast_le.mpr he).trans (Nat.floor_le (time_nonneg hs))
  have hd : (s:ℝ) ≤ 3*((s/3:ℕ):ℝ)+2 := by exact_mod_cast (by omega : s ≤ 3*(s/3)+2)
  linarith [one_le_pow₀ (n:=k+lowD k s+1) one_lt_goldenRatio.le]

variable {k s t : ℕ → ℕ} {z : ℝ}

theorem cut_limit (hk : Tendsto k atTop atTop)
    (hs : ∀ᶠ i in atTop, 0 < s i)
    (hw : Tendsto (fun i => width (k i) (s i)) atTop (𝓝 z))
    (hd : ∀ᶠ i in atTop, |(t i:ℝ) - timeN (s i)| ≤ 2*k i+35) :
    Tendsto (fun i => (t i:ℝ)/rootM (k i)) atTop (𝓝 z) := by
  refine approach ?_ ((shift_root 2 35).comp hk) hw
  filter_upwards [hd,hs] with i hi _
  rw [width,←sub_div,abs_div,abs_of_pos (rootM_pos _)]
  exact div_le_div_of_nonneg_right hi (rootM_pos _).le

theorem highD_limit (hk : Tendsto k atTop atTop)
    (hs : ∀ᶠ i in atTop, 0 < s i)
    (hw : Tendsto (fun i => width (k i) (s i)) atTop (𝓝 z)) :
    Tendsto (fun i => (highD (k i) (s i):ℝ)/rootM (k i)) atTop (𝓝 z) := by
  apply cut_limit hk hs hw
  filter_upwards [hs] with i hi
  unfold highD
  push_cast
  rw [abs_le]
  constructor <;> linarith [Nat.lt_floor_add_one (timeN (s i)), Nat.floor_le (time_nonneg hi),
    Nat.cast_nonneg (α:=ℝ) (k i)]

theorem cut_shift (hk : Tendsto k atTop atTop)
    (ht : Tendsto (fun i => (t i:ℝ)/rootM (k i)) atTop (𝓝 z)) (a : ℕ) :
    Tendsto (fun i => ((t i+a:ℕ):ℝ)/rootM (k i)) atTop (𝓝 z) := by
  have he := ht.add ((rootM_top.comp hk).const_div_atTop a)
  rw [add_zero] at he
  exact he.congr fun i => by rw [Nat.cast_add,add_div]; rfl

theorem lowD_limit (hk : Tendsto k atTop atTop)
    (hs : ∀ᶠ i in atTop, 0 < s i)
    (hw : Tendsto (fun i => width (k i) (s i)) atTop (𝓝 z)) (hz : 0 < z) :
    (∀ᶠ i in atTop, 2*k i+8 ≤ lowD (k i) (s i)) ∧
    Tendsto (fun i => (lowD (k i) (s i):ℝ)/rootM (k i)) atTop (𝓝 z) := by
  have hl : ∀ᶠ i in atTop, 4*k i+40 ≤ ⌊timeN (s i)⌋₊ := by
    filter_upwards [((shift_root 4 40).comp hk).eventually_lt hw hz]
      with i hi
    have he : 4*(k i:ℝ)+40 < timeN (s i) :=
      (div_lt_div_iff_of_pos_right (rootM_pos (k i))).mp hi
    exact Nat.le_floor (by push_cast; exact he.le)
  refine ⟨hl.mono fun i hi => by unfold lowD; omega,cut_limit hk hs hw ?_⟩
  filter_upwards [hs,hl] with i hi hu
  rw [lowD,Nat.cast_sub (by omega)]
  push_cast
  rw [abs_le]
  constructor <;> linarith [Nat.lt_floor_add_one (timeN (s i)), Nat.floor_le (time_nonneg hi),
    Nat.cast_nonneg (α:=ℝ) (k i)]

theorem cut_small (hk : Tendsto k atTop atTop)
    (ht : Tendsto (fun i => (t i:ℝ)/rootM (k i)) atTop (𝓝 z)) :
    ∀ᶠ i in atTop, t i ≤ 2^(k i)/2 := by
  filter_upwards [(ht.div_atTop (rootM_top.comp hk)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with i hi
  change (t i:ℝ)/rootM (k i)/rootM (k i) < 1/2 at hi
  rw [div_div,←sq,rootM_sq,div_lt_iff₀ (by positivity)] at hi
  have hu : 2*t i ≤ 2^(k i) := by
    exact_mod_cast (by linarith : 2*(t i:ℝ) ≤ (2:ℝ)^(k i))
  omega

end RunAppend
