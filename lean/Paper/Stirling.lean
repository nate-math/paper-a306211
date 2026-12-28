module

public import Paper.Gold
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Stirling

@[expose] public section

noncomputable section Stirling

/-! Stirling's formula with a uniform logarithmic error. We keep the
dependence on the aspect ratio explicit. -/

open Real Stirling Filter Topology
open scoped goldenRatio
namespace RunAppend

def remFact (n : ℕ) := log (stirlingSeq n) - log (√π)

theorem tail_log_stirling {k n : ℕ} (hk : 0 < k) (h : k ≤ n) :
    log (stirlingSeq k) - log (stirlingSeq n) ≤ 1/(12*k) - 1/(12*n) := by
  induction h with
  | refl => simp
  | @step n hn ih =>
    change k ≤ n at hn
    have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hx := log_stirlingSeq_sdiff_le n
    have he : 1 / (12 * (n:ℝ) * (n + 1)) = 1/(12*n) - 1/(12*(n+1)) := by
      field_simp
      ring
    rw [he] at hx
    rw [Nat.cast_succ]
    linarith

theorem remFact_bound {k : ℕ} (hk : 0 < k) : 0 ≤ remFact k ∧ remFact k ≤ 1/(12*k) := by
  constructor
  · exact sub_nonneg.mpr (log_le_log (by positivity) (sqrt_pi_le_stirlingSeq hk.ne'))
  · have h := tendsto_stirlingSeq_sqrt_pi.log (by positivity)
    apply le_of_tendsto ((tendsto_const_nhds (x:=log (stirlingSeq k))).sub h)
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (tail_log_stirling hk hn).trans (sub_le_self _ (by positivity))

theorem factorial_log {n : ℕ} (hn : 0 < n) :
    log (n.factorial : ℝ) = n * log n - n + log n / 2 + log (2*π) / 2 + remFact n := by
  rw [remFact,log_stirlingSeq_formula,log_sqrt pi_pos.le,log_div (by positivity) (by positivity),
      log_exp,log_mul (by positivity : (2:ℝ) ≠ 0) pi_pos.ne',
      log_mul (by positivity : (2:ℝ) ≠ 0) (by positivity)]
  ring

def remBin (b m : ℕ) := remFact b - remFact m - remFact (b-m)

theorem remBin_bound {b m : ℕ} (hm : 0 < m) (hb : 3*m ≤ 2*b) :
    |remBin b m| ≤ 1/(m:ℝ) := by
  have h₁ := remFact_bound (k:=b) (by omega)
  have h₂ := remFact_bound hm
  have h₃ := remFact_bound (k:=b-m) (by omega)
  have h₄ : 1/(12*(b:ℝ)) ≤ 1/(m:ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (by omega : m ≤ 12*b)
  have h₅ : 1/(12*((b-m:ℕ):ℝ)) ≤ 1/(6*(m:ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (by omega : 6*m ≤ 12*(b-m))
  have hz : 1/(12*(m:ℝ)) + 1/(6*(m:ℝ)) ≤ 1/(m:ℝ) := by
    field_simp; norm_num
  unfold remBin
  rw [abs_le]
  constructor <;> linarith [show (0:ℝ) ≤ 1/(m:ℝ) by positivity]

def entropy (t : ℝ) := t*log t - (t-1)*log (t-1)
def prefactor (t : ℝ) := (log t - log (t-1) - log (2*π))/2
def rate (t : ℝ) := (t+1)*log φ - entropy t

theorem choose_log {b m : ℕ} (hm : 0 < m) (hb : m < b) :
    log (b.choose m : ℝ) =
      (m:ℝ)*entropy (b/m:ℝ) - log m/2 + prefactor (b/m:ℝ) + remBin b m := by
  have hp : 0 < b-m := by omega
  have hb' : 0 < b := by omega
  have hc : 0 < (b.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hb.le
  have he : (b.choose m : ℝ) * m.factorial * (b-m).factorial = b.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hb.le
  have he' := congrArg Real.log he
  rw [log_mul (by positivity) (by positivity),log_mul hc.ne' (by positivity),
    factorial_log hb', factorial_log hm, factorial_log hp] at he'
  have ht : (b:ℝ)/m-1 = ((b-m:ℕ):ℝ)/m := by
    rw [Nat.cast_sub hb.le]; field_simp
  rw [entropy,prefactor,ht,log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity),remBin]
  have hq : (m:ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub hb.le] at he' ⊢
  rw [mul_sub (m:ℝ), ←mul_assoc (m:ℝ), ←mul_assoc (m:ℝ) ((b-m:ℝ)/m),
      mul_div_cancel₀ _ hq,mul_div_cancel₀ _ hq]
  linarith

theorem mass_pos {b m : ℕ} (hb : m ≤ b) : 0 < mass b m :=
  mul_pos (pow_pos rho_pos _) (by exact_mod_cast Nat.choose_pos hb)

theorem mass_log {b m : ℕ} (hm : 0 < m) (hb : m < b) :
    log (√(m:ℝ) * mass b m) =
      prefactor (b/m:ℝ) + remBin b m - (m:ℝ)*rate (b/m:ℝ) := by
  have hp : (0:ℝ) < m := by positivity
  rw [log_mul (by positivity) (mass_pos hb.le).ne',log_sqrt hp.le,mass,
    log_mul (pow_pos rho_pos _).ne' (by exact_mod_cast (Nat.choose_pos hb.le).ne'),
    Real.log_pow,ρ,log_inv,choose_log hm hb,rate,Nat.cast_add]
  have h : (m:ℝ)*((b:ℝ)/m) = b := mul_div_cancel₀ _ hp.ne'
  linear_combination log φ * h

end RunAppend

end Stirling

noncomputable section Rate

/-! The binomial rate has its unique zero at τ = φ² and curvature σ⁻².
These estimates are uniform on a compact interval about τ. -/

open Real Set
open scoped goldenRatio
namespace RunAppend

def Zone := Icc (1.5:ℝ) 6
theorem tau_zone : τ ∈ Zone := by
  constructor <;> linarith [tau_bounds.1,tau_bounds.2]

theorem tau_log : log τ = 2 * log φ := by rw [τ,Real.log_pow]; norm_num
theorem tau_sub : τ - 1 = φ := by rw [tau_eq]; ring

theorem rate_center : rate τ = 0 := by
  rw [rate,entropy,tau_log,tau_sub,tau_eq]
  ring

theorem rate_rel {x : ℝ} (hx : 1 < x) :
    rate x = -log (q*x) - (x-1)*log (ρ*x/(x-1)) := by
  have hp : 0 < x := by linarith
  rw [rate,entropy,log_mul q_pos.ne' hp.ne',log_div (mul_pos rho_pos hp).ne'
    (by linarith),log_mul rho_pos.ne' hp.ne', q,Real.log_pow,ρ,log_inv]
  push_cast
  ring

theorem rate_lower {x : ℝ} (hx : x ∈ Zone) : (x-τ)^2 ≤ 81 * rate x := by
  obtain ⟨hl,hu⟩ := hx
  have hp : 0 < x := by linarith
  have hm : 0 < x-1 := by linarith
  have hq := mul_pos q_pos hp
  have h₁ : (x-1)*log (ρ*x/(x-1)) ≤ 1-q*x := by
    refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (div_pos (mul_pos rho_pos hp) hm)) hm.le).trans_eq ?_
    rw [mul_sub,mul_div_cancel₀ _ hm.ne']
    linear_combination x * q_rho
  have h₂ : (√(q*x)-1)^2 ≤ rate x := by
    have hz := log_le_sub_one_of_pos (sqrt_pos.mpr hq)
    rw [log_sqrt hq.le] at hz
    rw [rate_rel (by linarith : 1 < x)]
    nlinarith [sq_sqrt hq.le]
  have h₃ : (√(q*x)+1)^2 ≤ 9 := by
    have : q*x ≤ 4 := by nlinarith [q_bounds.2]
    nlinarith [sq_sqrt hq.le,sqrt_nonneg (q*x)]
  have he : q*(x-τ) = (√(q*x)-1)*(√(q*x)+1) := by
    nlinarith [sq_sqrt hq.le,tau_q]
  have h₄ : 1 ≤ 9*q^2 := by nlinarith [q_bounds.1]
  calc
    _ ≤ 9*(q*(x-τ))^2 := by nlinarith [mul_le_mul_of_nonneg_right h₄ (sq_nonneg (x-τ))]
    _ = 9*((√(q*x)-1)^2*(√(q*x)+1)^2) := by rw [he,mul_pow]
    _ ≤ 9*(rate x*9) := by gcongr; exact (sq_nonneg _).trans h₂
    _ = _ := by ring

theorem log_span {x y : ℝ} (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) :
    |log x - log y| ≤ 2*|x-y| := by
  have h (a b : ℝ) (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) : log a - log b ≤ 2*|a-b| := by
    have ha' : 0 < a := by linarith
    have hb' : 0 < b := by linarith
    rw [←log_div ha'.ne' hb'.ne']
    refine (log_le_sub_one_of_pos (div_pos ha' hb')).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hb']
    nlinarith [le_abs_self (a-b),mul_le_mul_of_nonneg_right hb (abs_nonneg (a-b))]
  rw [abs_le]
  have hyx := h y x hy hx
  rw [abs_sub_comm y] at hyx
  exact ⟨by linarith, h x y hx hy⟩

theorem prefactor_span {x : ℝ} (hx : x ∈ Zone) :
    |prefactor x - prefactor τ| ≤ 2*|x-τ| := by
  have hx' := hx.1
  have h₁ := log_span (x:=x) (y:=τ) (by linarith) (by linarith [tau_bounds.1])
  have h₂ := log_span (x:=x-1) (y:=τ-1) (by linarith) (by linarith [tau_bounds.1])
  rw [sub_sub_sub_cancel_right] at h₂
  unfold prefactor
  rw [abs_le] at *
  constructor <;> linarith

theorem arc_bound {f f' : ℝ → ℝ} {s : Set ℝ} {x y C : ℝ}
    (hs : Convex ℝ s) (hx : x ∈ s) (hy : y ∈ s)
    (hd : ∀ t ∈ s, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ s, |t-x| ≤ |y-x| → |f' t| ≤ C) :
    |f y - f x| ≤ C*|y-x| := by
  have hu : uIcc x y ⊆ s := hs.ordConnected.uIcc_subset hx hy
  have he := (convex_Icc (min x y) (max x y)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f':=f') (fun t ht => (hd t (hu ht)).hasDerivWithinAt) (C:=C) (by
      intro t ht
      rw [Real.norm_eq_abs]
      apply hb t (hu ht)
      rw [abs_le]
      have hw := mem_uIcc.mp ht
      rcases hw with h|h <;> constructor <;> linarith [le_abs_self (y-x), neg_le_abs (y-x)])
    (left_mem_uIcc (a:=x) (b:=y)) (right_mem_uIcc (a:=x) (b:=y))
  simpa only [Real.norm_eq_abs] using he

def slope (t : ℝ) := log φ - log t + log (t-1)

theorem rate_deriv {t : ℝ} (ht : 1 < t) : HasDerivAt rate (slope t) t := by
  have ht' : t ≠ 0 := by linarith
  have ha : t-1 ≠ 0 := by linarith
  have d := hasDerivAt_id' t
  have e := d.sub_const 1
  have h := ((d.add_const 1).mul_const (log φ)).sub
    ((d.mul (d.log ht')).sub (e.mul (e.log ha)))
  convert h using 1 <;> try rfl
  simp only [slope]
  field_simp
  ring

theorem slope_deriv {t : ℝ} (ht : 1 < t) :
    HasDerivAt slope (1/(t*(t-1))) t := by
  have ht' : t ≠ 0 := by linarith
  have ha : t-1 ≠ 0 := by linarith
  have d := hasDerivAt_id' t
  have h := ((d.log ht').const_sub (log φ)).add ((d.sub_const 1).log ha)
  convert h using 1 <;> try rfl
  field_simp
  ring

theorem sigma_tau : σ^2 = τ*(τ-1) := by rw [sigma_sq, tau_sub,τ,pow_succ]

theorem curvature_span {x : ℝ} (hx : x ∈ Zone) :
    |1/(x*(x-1)) - 1/σ^2| ≤ 10*|x-τ| := by
  have ht := sigma_bounds.1
  have hu := tau_bounds.2
  obtain ⟨hl,hx⟩ := hx
  have hx1 : 0 < x-1 := by linarith
  have hx0 : 0 < x := by linarith
  have hp : 0 < x*(x-1) := by nlinarith
  have hs := sigma_pos
  have he : 1/(x*(x-1)) - 1/σ^2 = (τ-x)*(τ+x-1)/(x*(x-1)*σ^2) := by
    field_simp
    rw [sigma_tau]
    ring
  have hh : 1 ≤ x*(x-1)*σ^2 := by
    have : (0.5:ℝ)*4 ≤ x*(x-1)*σ^2 := by
      apply mul_le_mul <;> nlinarith
    linarith
  rw [he,abs_div,abs_of_pos (by positivity : 0 < x*(x-1)*σ^2),abs_mul,abs_sub_comm τ]
  refine (div_le_self (by positivity) hh).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by rw [abs_le]; constructor <;> linarith [tau_bounds.1])
    (abs_nonneg _)

theorem slope_center : slope τ = 0 := by
  rw [slope,tau_log,tau_sub]; ring

theorem slope_taylor {x : ℝ} (hx : x ∈ Zone) :
    |slope x - (x-τ)/σ^2| ≤ 10*|x-τ|^2 := by
  have hd (t : ℝ) (ht : t ∈ Zone) :
      HasDerivAt (fun y => slope y - (y-τ)/σ^2) (1/(t*(t-1)) - 1/σ^2) t :=
    (slope_deriv (by linarith [ht.1] : 1 < t)).sub
      (((hasDerivAt_id' t).sub_const τ).div_const _)
  have h := arc_bound (convex_Icc _ _) tau_zone hx hd (C:=10*|x-τ|) (by
    intro t ht h; exact (curvature_span ht).trans (by gcongr))
  rw [slope_center,sub_self,zero_div,sub_zero,sub_zero] at h
  simpa only [sq,mul_assoc] using h

theorem rate_taylor {x : ℝ} (hx : x ∈ Zone) :
    |rate x - (x-τ)^2/(2*σ^2)| ≤ 10*|x-τ|^3 := by
  have hd (t : ℝ) (ht : t ∈ Zone) :
      HasDerivAt (fun y => rate y - (y-τ)^2/(2*σ^2)) (slope t - (t-τ)/σ^2) t := by
    have hv := (rate_deriv (by linarith [ht.1] : 1 < t)).sub
      ((((hasDerivAt_id' t).sub_const τ).pow 2).div_const (2*σ^2))
    convert hv using 1
    ring
  have h := arc_bound (convex_Icc _ _) tau_zone hx hd (C:=10*|x-τ|^2) (by
    intro t ht h; exact (slope_taylor ht).trans (by gcongr))
  rw [rate_center,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,sub_zero,sub_zero] at h
  simpa only [show (3:ℕ)=2+1 by rfl,pow_succ,mul_assoc] using h

end RunAppend

end Rate
