module

public import Paper.Wave

@[expose] public section

/-! Replacing generation time by the logarithm of prefix length.
All estimates below hold on the same explicit neighborhood. -/
open Real Filter Topology
noncomputable section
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
