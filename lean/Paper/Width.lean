module

public import Paper.EvenPrefix
public import Paper.WindowBounds

@[expose] public section

noncomputable section Width

/-! Logarithmic window widths. The two cuts differ by O(k), which
is negligible on the square-root scale but absorbs all polynomial losses. -/
open Real Filter Topology Set
open scoped goldenRatio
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

end Width

noncomputable section Zone

/-! At the central aspect ratio the irrelevant exits are exponentially rare. -/
open Real Filter Topology Set
open scoped goldenRatio
namespace RunAppend

structure Centered (n k : ℕ → ℕ) : Prop extends Aligned n k where
  aspect : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 c)

structure InZone (k a j : ℕ) : Prop where
  scale : 8 ≤ k
  lo : 34*2^k ≤ 10*a
  hi : 10*a ≤ 38*2^k
  row : 10*j ≤ 2^k

theorem Centered.zone {n k : ℕ → ℕ} (g : Centered n k) (h j : ℕ) :
    ∀ᶠ i in atTop, InZone (k i) (n i-h) j := by
  have hx := phase_rewind g.gen g.top g.aspect h
  filter_upwards [g.top.eventually (eventually_ge_atTop (10*j+8)),hx.eventually
    (Ioo_mem_nhds (show 3.4 < c by linarith [c_bounds.1])
      (show c < 3.8 by linarith [c_bounds.2]))] with i hi ht
  rw [phaseX,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)] at ht
  have hu := small_k (show 8 ≤ k i by omega)
  refine ⟨by omega,?_,?_,by omega⟩
  · exact_mod_cast (by linarith : 34*(2:ℝ)^(k i) ≤ 10*((n i-h:ℕ):ℝ))
  · exact_mod_cast (by linarith : 10*((n i-h:ℕ):ℝ) ≤ 38*(2:ℝ)^(k i))

namespace InZone
variable {k a j t : ℕ} (g : InZone k a j)
include g

theorem strip (ht : 8 ≤ t) (hu : t ≤ 2^k/2) : Strip k t a j := by
  obtain ⟨hk,hl,hh,hj⟩ := g
  have := small_k hk
  exact ⟨hk,ht,by unfold birth; omega,by omega,by unfold rim; omega,by omega⟩

theorem outer :
    outerPath k a j ≤ 2*(0.97:ℝ)^(2^(k-1):ℕ) := by
  obtain ⟨hk,hl,hh,hj⟩ := g
  have := small_k hk
  have h₂ : 2^(k-1)*2 = (2:ℕ)^k := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  have h₃ : 2^(k+1) = (2:ℕ)^k*2 := pow_succ _ _
  unfold outerPath west south belowCut rim fringe birth
  rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left (by omega),two_mul]
  apply add_le_add
  · refine (lower_early (by omega)).trans ?_
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · refine (upper_late (by omega)).trans ?_
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem toll_bound {s : ℕ} (ht : (s:ℝ)*ρ^t ≤ ρ^(2*k)) :
    toll k t s a j ≤ 10000*(2*q)^k +
    4000*((2^(k-1):ℕ):ℝ) * 0.97^(2^(k-1):ℕ) := by
  have he : (a:ℝ)+1 ≤ 5*(2:ℝ)^k := by
    have hh := g.hi
    have := small_k g.scale
    exact_mod_cast (by omega : a+1 ≤ 5*2^k)
  have hp : φ^k ≤ 2*((2^(k-1):ℕ):ℝ) := by
    push_cast
    rw [←pow_succ',Nat.sub_add_cancel (by have := g.scale; omega)]
    exact pow_le_pow_left₀ goldenRatio_pos.le (by linarith [phi_bounds.2]) _
  apply add_le_add
  · have hm := mul_le_mul he ht (mul_nonneg (Nat.cast_nonneg _) (pow_pos rho_pos _).le)
      (by positivity)
    rw [pow_mul] at hm
    rw [mul_pow,q]
    linarith
  · have hh := mul_le_mul hp g.outer (outerPath_nn _ _ _) (by positivity)
    linarith

end InZone

variable {n k t s : ℕ → ℕ}

theorem Centered.toll_limit (g : Centered n k) (h j : ℕ)
    (he : ∀ᶠ i in atTop, (s i:ℝ)*ρ^(t i) ≤ ρ^(2*k i)) :
    Tendsto (fun i => toll (k i) (t i) (s i) (n i-h) j) atTop (𝓝 0) := by
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ 2*q by linarith [q_bounds.1]) (by linarith [q_bounds.2])).comp g.top
  have hu := (tendsto_pow_const_mul_const_pow_of_lt_one 1
    (show (0:ℝ) ≤ 0.97 by norm_num) (by norm_num)).comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)).comp (top_rewind g.top 1))
  have hh := (hl.const_mul 10000).add (hu.const_mul 4000)
  simp only [Function.comp_apply,pow_one,mul_zero,zero_add] at hh
  refine approach_zero ?_ hh
  filter_upwards [g.zone h j,he] with i hi ht
  rw [abs_of_nonneg (toll_nn _ _ _ _ _)]
  simpa only [mul_assoc] using hi.toll_bound ht

theorem Centered.strip (g : Centered n k) (h j : ℕ) {z : ℝ}
    (hl : ∀ᶠ i in atTop, 8 ≤ t i)
    (ht : Tendsto (fun i => (t i:ℝ)/rootM (k i)) atTop (𝓝 z)) :
    ∀ᶠ i in atTop, Strip (k i) (t i) (n i-h) j := by
  filter_upwards [g.zone h j,hl,cut_small g.top ht] with i hi hu he
  exact hi.strip hu he

end RunAppend

end Zone

noncomputable section ShiftCDF

/-! Moving both arguments of a binomial CDF. The centering coordinate
may go to either infinity, provided the aspect tends to the central one. -/
open Real Filter Topology Set
open scoped goldenRatio
namespace RunAppend

theorem coord_change (k n b m : ℕ) (hm : 0 < m) :
    let u := √(m:ℝ)/rootM k
    let D := ((2:ℝ)^k-(m:ℝ))/rootM k
    let B := ((b:ℝ)-((n-birth k:ℕ):ℝ))/rootM k
    Y b m - peak n k =
      ((B+τ*D)/σ + (D/(1+u))*(peak n k/rootM k))/u := by
  let r := rootM k
  let w := √(m:ℝ)
  have hr : 0 < r := rootM_pos _
  have hw : 0 < w := by unfold w; positivity
  have hs := sigma_pos
  have hD : (((2:ℝ)^k-(m:ℝ))/r)/(1+w/r) = r-w := by
    rw [div_eq_iff (by positivity),←rootM_sq,←sq_sqrt (show (0:ℝ) ≤ m by positivity)]
    change (r^2-w^2)/r = (r-w)*(1+w/r)
    field_simp; ring
  dsimp only
  rw [hD,peak,Y,Y]
  push_cast
  change ((b:ℝ)-τ*m)/(σ*w)-(((n-birth k:ℕ):ℝ)-τ*2^k)/(σ*r) =
    ((((b:ℝ)-((n-birth k:ℕ):ℝ))/r + τ*((2^k-(m:ℝ))/r))/σ +
      (r-w)*((((n-birth k:ℕ):ℝ)-τ*2^k)/(σ*r)/r))/(w/r)
  field_simp; ring

variable {n k b m : ℕ → ℕ} {x y : ℝ}

theorem root_ratio_limit (hk : Tendsto k atTop atTop)
    (hm : Tendsto (fun i => ((2:ℝ)^(k i)-(m i:ℝ))/rootM (k i)) atTop (𝓝 y)) :
    Tendsto (fun i => √(m i:ℝ)/rootM (k i)) atTop (𝓝 1) := by
  have hh := ((hm.div_atTop (rootM_top.comp hk)).const_sub 1).sqrt
  rw [sub_zero,sqrt_one] at hh
  refine hh.congr fun i => ?_
  change √(1-((2:ℝ)^(k i)-(m i:ℝ))/rootM (k i)/rootM (k i)) = _
  rw [div_div,←sq,rootM_sq,one_sub_div (by positivity : (2:ℝ)^(k i) ≠ 0),sub_sub_cancel]
  rw [sqrt_div (by positivity)]; rfl

theorem Centered.Y_shift (g : Centered n k)
    (hb : Tendsto (fun i => ((b i:ℝ)-((n i-birth (k i):ℕ):ℝ))/rootM (k i)) atTop (𝓝 x))
    (hm : Tendsto (fun i => ((2:ℝ)^(k i)-(m i:ℝ))/rootM (k i)) atTop (𝓝 y)) :
    Tendsto (fun i => Y (b i) (m i) - peak (n i) (k i)) atTop (𝓝 ((x+τ*y)/σ)) := by
  have hr := root_ratio_limit g.top hm
  have hp := g.displacement g.aspect
  rw [sub_self,zero_div] at hp
  have he := (((hb.add (hm.const_mul τ)).div_const σ).add
    ((hm.div (hr.const_add 1) (by norm_num)).mul hp)).div hr one_ne_zero
  rw [mul_zero,add_zero,div_one] at he
  refine he.congr' ?_
  filter_upwards [hr.eventually (lt_mem_nhds zero_lt_one)] with i hi
  have hl : 0 < m i := by
    by_contra! hu; simp [Nat.eq_zero_of_le_zero hu] at hi
  exact (coord_change _ _ _ _ hl).symm

theorem Centered.cdf_shift (g : Centered n k)
    (hb : Tendsto (fun i => ((b i:ℝ)-((n i-birth (k i):ℕ):ℝ))/rootM (k i)) atTop (𝓝 x))
    (hm : Tendsto (fun i => ((2:ℝ)^(k i)-(m i:ℝ))/rootM (k i)) atTop (𝓝 y))
    (hu : ∀ᶠ i in atTop, b i ≤ 6*m i) :
    Tendsto (fun i => lower (b i) (m i) - (1-Φ (peak (n i) (k i)+(x+τ*y)/σ)))
      atTop (𝓝 0) := by
  have hr := root_ratio_limit g.top hm
  have ht : Tendsto (fun i => √(m i:ℝ)) atTop atTop :=
    (hr.pos_mul_atTop zero_lt_one (rootM_top.comp g.top)).congr fun i =>
      div_mul_cancel₀ _ (rootM_pos _).ne'
  have he := (ht.const_div_atTop cdfC).add ((g.Y_shift hb hm).sub_const ((x+τ*y)/σ)).abs
  rw [sub_self,abs_zero,zero_add] at he
  refine approach_zero ?_ he
  filter_upwards [hu,ht.eventually (eventually_gt_atTop 0)] with i hi hl
  have hp : 0 < m i := by
    by_contra! hx; simp [Nat.eq_zero_of_le_zero hx] at hl
  refine (abs_sub_le _ (1-Φ (Y (b i) (m i))) _).trans (add_le_add (cdf_approx hp hi) ?_)
  rw [sub_sub_sub_cancel_left,abs_sub_comm,sub_sub]
  exact Φ_lipschitz _ _

end RunAppend

end ShiftCDF

noncomputable section ExitLimit

/-! Asymptotic contribution of each of the two exits, at a prescribed
normalized logarithmic width z. -/
open Real Filter Topology Set
open scoped goldenRatio
namespace RunAppend

def passMass (y z : ℝ) := 2/√5 *
  (τ*(1-Φ (y+τ*z/σ)) + φ*Φ (y-z/σ))
def retainedMass (y z : ℝ) := passMass y z / shape y
def mismatch (y z : ℝ) := 1 - retainedMass y z

theorem passMass_zero (y : ℝ) : passMass y 0 = shape y := by
  simp only [passMass,shape,mul_zero,zero_div,add_zero,sub_zero,tau_eq]; ring

theorem retained_zero (y : ℝ) : retainedMass y 0 = 1 := by
  rw [retainedMass,passMass_zero,div_self (zero_lt_one.trans_le (shape_bounds y).1).ne']

theorem mismatch_zero (y : ℝ) : mismatch y 0 = 0 := by
  rw [mismatch,retained_zero,sub_self]

variable {n k t : ℕ → ℕ} {z : ℝ}

theorem Centered.west_limit (g : Centered n k) (h j : ℕ)
    (ht : Tendsto (fun i => (t i:ℝ)/rootM (k i)) atTop (𝓝 z)) :
    Tendsto (fun i => west (birth (k i)) (edgeCut (k i) (t i)) (n i-h) j -
      (1-Φ (peak (n i) (k i)+τ*z/σ))) atTop (𝓝 0) := by
  let b (i : ℕ) := n i-h-birth (k i)
  let m (i : ℕ) := edgeCut (k i) (t i)-(j+1)
  have hz := g.zone h j
  have hb : Tendsto (fun i => ((b i:ℝ)-((n i-birth (k i):ℕ):ℝ))/rootM (k i)) atTop (𝓝 0) := by
    refine ((rootM_top.comp g.top).const_div_atTop (-(h:ℝ))).congr' ?_
    filter_upwards [hz] with i hi
    obtain ⟨hs,hl,_,_⟩ := hi
    have := small_k hs
    have hu : h ≤ n i-birth (k i) := by unfold birth; omega
    unfold b
    rw [Nat.sub_right_comm,Nat.cast_sub hu]
    simp only [sub_right_comm _ (h:ℝ),sub_self,zero_sub,Function.comp_apply]
  have hd := cut_small g.top ht
  have hm : Tendsto (fun i => ((2:ℝ)^(k i)-(m i:ℝ))/rootM (k i)) atTop (𝓝 z) := by
    have he := ht.add ((rootM_top.comp g.top).const_div_atTop ((j:ℝ)-3))
    rw [add_zero] at he
    refine he.congr' ?_
    filter_upwards [hz,hd] with i hi hu
    have := hi.row
    simp only [m,edgeCut,Function.comp_apply]
    rw [←add_div,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast; ring
  have hu : ∀ᶠ i in atTop, b i ≤ 6*m i := by
    filter_upwards [hz,
      (ht.div_atTop (rootM_top.comp g.top)).eventually
        (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with i hi he
    change (t i:ℝ)/rootM (k i)/rootM (k i) < 1/4 at he
    rw [div_div,←sq,rootM_sq,div_lt_iff₀ (by positivity)] at he
    have hd : 4*t i ≤ 2^(k i) := by
      exact_mod_cast (by linarith : 4*(t i:ℝ) ≤ (2:ℝ)^(k i))
    obtain ⟨_,_,hh,hj⟩ := hi
    unfold b m birth edgeCut; omega
  have he := g.cdf_shift hb hm hu
  simp only [zero_add] at he
  refine he.congr' ?_
  filter_upwards [hz,hd] with i hi hu
  have := hi.row
  rw [west,belowCut,ite_eq_left (by unfold edgeCut; omega)]

theorem Centered.south_limit (g : Centered n k) (h j : ℕ)
    (ht : Tendsto (fun i => (t i:ℝ)/rootM (k i)) atTop (𝓝 z)) :
    Tendsto (fun i => south (rim (k i)) (rim (k i)+k i+t i) (n i-h) j -
      Φ (peak (n i) (k i)-z/σ)) atTop (𝓝 0) := by
  let b (i : ℕ) := n i-h-(rim (k i)+k i+t i)
  let m (i : ℕ) := rim (k i)-(j+1)
  have hz := g.zone h j
  have hd := cut_small g.top ht
  have hb : Tendsto (fun i => ((b i:ℝ)-((n i-birth (k i):ℕ):ℝ))/rootM (k i)) atTop (𝓝 (-z)) := by
    have he := ((rootM_top.comp g.top).const_div_atTop (2-(h:ℝ))).sub ht
    rw [zero_sub] at he
    refine he.congr' ?_
    filter_upwards [hz,hd] with i hi hu
    obtain ⟨hs,hl,_,_⟩ := hi
    have := small_k hs
    simp only [b,rim,birth,Function.comp_apply]
    rw [←sub_div,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast; ring
  have hm : Tendsto (fun i => ((2:ℝ)^(k i)-(m i:ℝ))/rootM (k i)) atTop (𝓝 0) := by
    refine ((rootM_top.comp g.top).const_div_atTop (j:ℝ)).congr' ?_
    filter_upwards [hz] with i hi
    have := hi.row
    simp only [m,rim,Function.comp_apply]
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hu : ∀ᶠ i in atTop, b i ≤ 6*m i := by
    filter_upwards [hz] with i hi
    obtain ⟨_,_,hh,hj⟩ := hi
    unfold b m rim; omega
  have he := (g.cdf_shift hb hm hu).neg
  simp only [mul_zero,add_zero,neg_zero,neg_div,←sub_eq_add_neg] at he
  refine he.congr' ?_
  filter_upwards [hz,hd] with i hi hu
  obtain ⟨hs,hl,_,hj⟩ := hi
  have := small_k hs
  rw [south,ite_eq_left (by unfold rim; omega),belowCut,ite_eq_left (by unfold rim; omega)]
  unfold b m; ring

theorem Centered.passage_limit (g : Centered n k) (h j : ℕ)
    (ht : Tendsto (fun i => (t i:ℝ)/rootM (k i)) atTop (𝓝 z)) :
    Tendsto (fun i => passage (k i) (t i) (n i-h) j -
      passMass (peak (n i) (k i)) z) atTop (𝓝 0) := by
  have he := (((g.west_limit h j ht).const_mul τ).add
    ((g.south_limit h j ht).const_mul φ)).const_mul (2/√5)
  simp only [mul_zero,zero_add] at he
  exact he.congr fun i => by unfold passage passMass; ring

end RunAppend

end ExitLimit
