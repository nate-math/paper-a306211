module

public import Paper.Growth

@[expose] public section

noncomputable section Wave

/-! Real form of the cubic dyadic oscillation for twos. In particular
the transfer to arbitrary prefix lengths is uniform at powers of two. -/
open Real Filter Topology
namespace RunAppend

def arc (t : ℝ) :=
  let z := (2:ℝ)^(-t)
  (-1-t-6*z+4*z^2-8/7*z^3)

def wave (t : ℝ) := arc (Int.fract t)
def cubicCoeff (x : ℝ) := logb 2 x + wave (logb 2 x)
def cum (i n : ℕ) : ℝ := countAt i n
def jump (i n : ℕ) := cum i (n+1) - cum i n

theorem wave_periodic : Function.Periodic wave 1 := by
  intro t
  rw [wave,wave,Int.fract_add_one]

theorem arc_ends : arc 0 = arc 1 := by
  simp only [arc,neg_zero,rpow_zero,rpow_neg_one]
  norm_num

theorem log_two_bounds : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at h
  constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem negpow_step {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    0 ≤ (2:ℝ)^(-x) - (2:ℝ)^(-y) ∧ (2:ℝ)^(-x) - (2:ℝ)^(-y) ≤ y-x := by
  have h₀ : (2:ℝ)^(-x) ≤ 1 :=
    (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (neg_nonpos.mpr hx)).trans_eq (rpow_zero _)
  refine ⟨sub_nonneg.mpr (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)),?_⟩
  have h₁ : 1-(2:ℝ)^(x-y) ≤ y-x := by
    rw [rpow_def_of_pos (by norm_num)]
    linarith [add_one_le_exp (log 2*(x-y)),
      mul_le_mul_of_nonneg_right log_two_bounds.2 (sub_nonneg.mpr h)]
  rw [show -y = -x+(x-y) by ring,rpow_add (by norm_num),←mul_one_sub]
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans
    (mul_le_of_le_one_left (sub_nonneg.mpr h) h₀)

theorem arc_change {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    |arc x-arc y| ≤ 20*(y-x) := by
  let a := (2:ℝ)^(-x)
  let b := (2:ℝ)^(-y)
  have ha : a ≤ 1 := (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (neg_nonpos.mpr hx)).trans_eq (rpow_zero _)
  have hb : 0 ≤ b := by unfold b; positivity
  obtain ⟨h₀,h₁⟩ : 0 ≤ a-b ∧ a-b ≤ y-x := negpow_step hx h
  have h₂ : b ≤ a := by linarith
  have h₃ : a^2-b^2 ≤ 2*(y-x) := by
    rw [sq_sub_sq]
    nlinarith
  have h₄ : a^3-b^3 ≤ 3*(y-x) := by
    rw [show a^3-b^3=(a^2+a*b+b^2)*(a-b) by ring]
    have he : a^2+a*b+b^2 ≤ 3 := by nlinarith
    exact mul_le_mul he h₁ h₀ (by norm_num)
  have h₅ : b^2 ≤ a^2 := by gcongr
  have h₆ : b^3 ≤ a^3 := by gcongr
  unfold arc
  rw [abs_le]
  constructor <;> linarith

theorem wave_change {x y : ℝ} (h : x ≤ y) :
    |wave x-wave y| ≤ 20*(y-x) := by
  have hx := Int.fract_add_floor x
  have hy := Int.fract_add_floor y
  rcases (Int.floor_mono h).eq_or_lt with he|he
  · rw [he] at hx
    exact (arc_change (Int.fract_nonneg x)
      (show Int.fract x ≤ Int.fract y by linarith)).trans (by linarith)
  have hd : (⌊x⌋:ℝ)+1 ≤ ⌊y⌋ := by exact_mod_cast Int.add_one_le_iff.mpr he
  have h₁ := arc_change (Int.fract_nonneg x) (Int.fract_lt_one x).le
  have h₂ := arc_change le_rfl (Int.fract_nonneg y)
  rw [arc_ends] at h₂
  exact (abs_sub_le (wave x) (arc 1) (wave y)).trans ((add_le_add h₁ h₂).trans (by linarith))

theorem wave_lipschitz : LipschitzWith 20 wave := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq]
  norm_num
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact wave_change h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm (wave x)]
    exact wave_change h

theorem wave_bound (t : ℝ) : |wave t| ≤ 25 := by
  have he : arc 0 = -29/7 := by simp only [arc,neg_zero,rpow_zero]; norm_num
  have h := arc_change le_rfl (Int.fract_nonneg t)
  rw [he] at h
  unfold wave
  rw [abs_le] at h ⊢
  constructor <;> linarith [Int.fract_lt_one t]

theorem log_nat_le {n : ℕ} (hn : 1 ≤ n) : (Nat.log 2 n:ℝ) ≤ logb 2 n := by
  have he := Real.natFloor_logb_natCast 2 n
  norm_num at he
  rw [←he]
  exact Nat.floor_le (logb_nonneg (by norm_num) (by exact_mod_cast hn))

theorem wave_nat {n : ℕ} (hn : 1 ≤ n) :
    (oscillation n (Nat.log 2 n):ℝ) = 7*(n:ℝ)^3*cubicCoeff n := by
  have hp : (0:ℝ) < n := by positivity
  have hf : ⌊logb 2 (n:ℝ)⌋ = (Nat.log 2 n:ℤ) := by
    rw [←Int.natCast_floor_eq_floor (logb_nonneg (by norm_num) (by exact_mod_cast hn))]
    have he := Real.natFloor_logb_natCast 2 n
    norm_num at he
    rw [he]
  have he : (2:ℝ)^(-Int.fract (logb 2 (n:ℝ))) = 2^(Nat.log 2 n)/(n:ℝ) := by
    rw [Int.fract,neg_sub,hf,Int.cast_natCast,rpow_sub (by norm_num),rpow_natCast,
      rpow_logb (by norm_num) (by norm_num) hp]
  unfold cubicCoeff wave arc oscillation
  rw [he,Int.fract,hf]
  push_cast
  field_simp
  ring

theorem two_oscillation {n : ℕ} (hn : 12 ≤ n) :
    |6*cum 2 n - (n:ℝ)^3*cubicCoeff n| ≤ 80*(logb 2 n+1)^2*(n:ℝ)^2 := by
  have h : |42*cum 2 n - (oscillation n (Nat.log 2 n):ℝ)| ≤
      500*((Nat.log 2 n:ℝ)+1)^2*(n:ℝ)^2 := by
    unfold cum; exact_mod_cast dyadic_approx hn
  rw [wave_nat (by omega),abs_le] at h
  have he : 500*((Nat.log 2 n:ℝ)+1)^2*(n:ℝ)^2 ≤ 560*(logb 2 n+1)^2*(n:ℝ)^2 := by
    gcongr
    · norm_num
    · exact log_nat_le (by omega)
  rw [abs_le]
  constructor <;> linarith

theorem cubicCoeff_bound {x : ℝ} (hx : 1 ≤ logb 2 x) :
    |cubicCoeff x| ≤ 26*logb 2 x := by
  rw [cubicCoeff,abs_le]
  constructor <;> linarith [abs_le.mp (wave_bound (logb 2 x))]

theorem dyadic_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : y ≤ 2*x) :
    logb 2 y ≤ logb 2 x + 1 := by
  have he : logb 2 (2*x) = logb 2 x+1 := by
    rw [logb_mul (by norm_num) hx.ne',logb_self_eq_one (by norm_num),add_comm]
  exact (logb_le_logb_of_le (by norm_num) hy h).trans_eq he

theorem log_increase {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    x*(logb 2 y-logb 2 x) ≤ 2*(y-x) := by
  have hy := hx.trans_le h
  have hp := log_pos (show (1:ℝ) < 2 by norm_num)
  have h₁ := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne',le_sub_iff_add_le,le_div_iff₀ hx] at h₁
  rw [logb,logb,←sub_div,←mul_div_assoc,div_le_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_left log_two_bounds.1 (sub_nonneg.mpr h)]

theorem cubicCoeff_change {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    x*|cubicCoeff y-cubicCoeff x| ≤ 42*(y-x) := by
  have h₁ := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hx h
  have h₂ : |cubicCoeff y-cubicCoeff x| ≤ 21*(logb 2 y-logb 2 x) := by
    rw [cubicCoeff,cubicCoeff,abs_le]
    constructor <;> linarith [abs_le.mp (wave_change h₁)]
  linarith [mul_le_mul_of_nonneg_left h₂ hx.le,log_increase hx h]

theorem jump_cast (i n : ℕ) : (diff (countAt i) n:ℝ) = jump i n := by
  simp [diff,jump,cum]

theorem jump_two {n : ℕ} (hn : 12 ≤ n) :
    |jump 2 n| ≤ (n:ℝ)^2*(10+logb 2 n) := by
  rw [←jump_cast]
  refine le_trans (b:=(n:ℝ)^2*(10+(Nat.log 2 n:ℝ))) ?_ ?_
  · exact_mod_cast two_difference hn
  · gcongr; exact log_nat_le (by omega)

theorem jump_four {n : ℕ} (hn : 12 ≤ n) :
    |12*jump 4 n - (n:ℝ)^3| ≤ (n:ℝ)^2*(3000+50*logb 2 n) := by
  rw [←jump_cast]
  refine le_trans (b:=(n:ℝ)^2*(3000+50*(Nat.log 2 n:ℝ))) ?_ ?_
  · exact_mod_cast four_increment hn
  · gcongr; exact log_nat_le (by omega)

theorem coupled_real {n : ℕ} (hn : 12 ≤ n) :
    |48*cum 4 n + 72*cum 2 n - (n:ℝ)^4 + 24*(n:ℝ)^3| ≤
      (n:ℝ)^2*(10000+84*logb 2 n) := by
  unfold cum
  refine le_trans (b:=(n:ℝ)^2*(10000+84*(Nat.log 2 n:ℝ))) ?_ ?_
  · exact_mod_cast coupled_estimate hn
  · gcongr; exact log_nat_le (by omega)

end RunAppend

end Wave

noncomputable section ClockNear

/-! Replacing generation time by the logarithm of prefix length.
All estimates below hold on the same explicit neighborhood. -/
open Real Filter Topology
namespace RunAppend

structure ClockNear (x : ℝ) (a : ℕ) : Prop where
  large : 12 ≤ a
  pos : 0 < x
  log : 1 ≤ logb 2 x
  lower : x ≤ a
  upper : (a:ℝ) ≤ 2*x
  err : (a:ℝ)-x ≤ 2*logb 2 x

def previous (N : ℕ) := loc N-1
def logTime (N : ℕ) := logb 2 (timeN N)
def rem2 (x : ℝ) := x^2*(logb 2 x)^2

theorem logTime_top : Tendsto logTime atTop atTop :=
  (tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp time_top

theorem previous_cast {N : ℕ} (hn : 0 < loc N) : (previous N:ℝ) = (loc N:ℝ)-1 := by
  rw [previous,Nat.cast_sub hn,Nat.cast_one]

theorem near_loc : ∀ᶠ N in atTop, ∀ a : ℕ, previous N ≤ a → a ≤ loc N+2 →
    ClockNear (timeN N) a := by
  filter_upwards [clock_shift,loc_top.eventually (eventually_ge_atTop 13),
    time_top.eventually (eventually_gt_atTop 0),
    logTime_top.eventually (eventually_ge_atTop (clockE+4)),
    time_top.eventually ((logb_small 2).eventually (ge_mem_nhds
      (by norm_num : (0:ℝ) < 1/2)))] with N he hn hp hh h
  intro a ha hb
  have h₁ : (loc N:ℝ)-1 ≤ a := (previous_cast (by omega : 0 < loc N)).symm.le.trans
    (Nat.cast_le.mpr ha)
  have h₂ : (a:ℝ) ≤ loc N+2 := by exact_mod_cast hb
  have h₃ := (div_le_iff₀ hp).mp h
  rw [shiftN,abs_le] at he
  unfold logTime at hh
  unfold previous at ha
  exact ⟨by omega,hp,by linarith [clockE_nn],by linarith,by linarith,by linarith⟩

theorem near_previous : ∀ᶠ N in atTop, ClockNear (timeN N) (previous N) :=
  near_loc.mono fun N h => h _ le_rfl (by unfold previous; omega)

namespace ClockNear

variable {x : ℝ} {a : ℕ} (h : ClockNear x a)
include h

theorem log_upper : logb 2 a ≤ 2*logb 2 x := by
  linarith [dyadic_le h.pos (h.pos.trans_le h.lower) h.upper,h.log]

theorem log_lower : 1 ≤ logb 2 a :=
  h.log.trans (logb_le_logb_of_le (by norm_num) h.pos h.lower)

theorem sq_le : (a:ℝ)^2 ≤ 4*x^2 := by
  have he : (a:ℝ)^2 ≤ (2*x)^2 := by gcongr; exact h.upper
  linarith

theorem cube : |(a:ℝ)^3-x^3| ≤ 14*x^2*logb 2 x := by
  have hp := h.pos
  have hu := h.upper
  have h₁ : (a:ℝ)^2+a*x+x^2 ≤ 7*x^2 := by nlinarith [h.sq_le]
  rw [abs_of_nonneg (sub_nonneg.mpr (by gcongr; exact h.lower)),
    show (a:ℝ)^3-x^3=((a:ℝ)^2+a*x+x^2)*(a-x) by ring]
  exact (mul_le_mul h₁ h.err (sub_nonneg.mpr h.lower) (by positivity)).trans_eq (by ring)

theorem quartic : |(a:ℝ)^4-x^4-4*x^3*(a-x)| ≤ 44*rem2 x := by
  have hp := h.pos
  have h₁ : (a:ℝ)^2+2*a*x+3*x^2 ≤ 11*x^2 := by nlinarith [h.sq_le,h.upper]
  have h₂ : ((a:ℝ)-x)^2 ≤ (2*logb 2 x)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr h.lower) h.err 2
  rw [show (a:ℝ)^4-x^4-4*x^3*(a-x)=((a:ℝ)^2+2*a*x+3*x^2)*(a-x)^2 by ring,
    abs_of_nonneg (by positivity)]
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by unfold rem2; ring)

theorem scale : x^2*logb 2 x ≤ rem2 x :=
  mul_le_mul_of_nonneg_left (le_self_pow₀ h.log (by decide)) (sq_nonneg _)

theorem two : |6*cum 2 a - x^3*cubicCoeff x| ≤ 4000*rem2 x := by
  have hl := h.log
  have hp := h.pos
  have hp' := h.log_lower
  have hs : 80*(logb 2 a+1)^2*(a:ℝ)^2 ≤ 80*(3*logb 2 x)^2*(4*x^2) := by
    have he : 0 ≤ logb 2 a + 1 := by linarith
    have he' : 0 ≤ logb 2 x := by linarith
    gcongr
    · linarith [h.log_upper]
    · exact h.sq_le
  have h₁ := (two_oscillation h.large).trans hs
  have h₂ : |((a:ℝ)^3-x^3)*cubicCoeff a| ≤ (14*x^2*logb 2 x)*(52*logb 2 x) := by
    rw [abs_mul]
    exact mul_le_mul h.cube ((cubicCoeff_bound hp').trans (by linarith [h.log_upper]))
      (abs_nonneg _) (by have : 0 ≤ logb 2 x := by linarith
                         positivity)
  have h₃ := mul_le_mul_of_nonneg_left (cubicCoeff_change hp h.lower) (sq_nonneg x)
  have h₄ : |x^3*(cubicCoeff a-cubicCoeff x)| ≤ 84*x^2*logb 2 x := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < x^3)]
    linarith [mul_le_mul_of_nonneg_left h.err (sq_nonneg x)]
  have h₅ := h.scale
  rw [abs_le] at h₁ h₂ h₄ ⊢
  unfold rem2 at *
  constructor <;> linarith [mul_nonneg (sq_nonneg x) (sq_nonneg (logb 2 x))]

theorem coupled : |48*cum 4 a + 72*cum 2 a - (a:ℝ)^4 + 24*(a:ℝ)^3| ≤
    42000*x^2*logb 2 x := by
  have hl := h.log
  have hl' := h.log_lower
  refine (coupled_real h.large).trans ?_
  have he : 10000+84*logb 2 a ≤ 10500*logb 2 x := by linarith [h.log_upper]
  exact (mul_le_mul h.sq_le he (by linarith) (by positivity)).trans_eq (by ring)

theorem step_two : |jump 2 a| ≤ 48*x^2*logb 2 x := by
  have hl := h.log
  have hl' := h.log_lower
  refine (jump_two h.large).trans ?_
  have he : 10+logb 2 a ≤ 12*logb 2 x := by linarith [h.log_upper]
  exact (mul_le_mul h.sq_le he (by linarith) (by positivity)).trans_eq (by ring)

theorem step_four : |12*jump 4 a - x^3| ≤ 13000*x^2*logb 2 x := by
  have hl := h.log
  have hl' := h.log_lower
  have he : 3000+50*logb 2 a ≤ 3100*logb 2 x := by linarith [h.log_upper]
  have h₁ := (jump_four h.large).trans (mul_le_mul h.sq_le he (by linarith) (by positivity))
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h₁,abs_le.mp h.cube,
    mul_nonneg (sq_nonneg x) (show 0 ≤ logb 2 x by linarith)]

theorem four :
    |48*cum 4 a - (x^4+4*x^3*(a-x)-24*x^3-12*x^3*cubicCoeff x)| ≤
      91000*rem2 x := by
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h.coupled,abs_le.mp h.quartic,abs_le.mp h.two,
    abs_le.mp h.cube,h.scale,show 0 ≤ rem2 x by unfold rem2; positivity]

end ClockNear
end RunAppend

end ClockNear
