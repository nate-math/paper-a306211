module

public import Paper.FibSum
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The golden-ratio tilt of a truncated Pascal row. -/

open Finset Real
open scoped goldenRatio
noncomputable section
namespace RunAppend

def ρ : ℝ := φ⁻¹
def q : ℝ := ρ^2
def τ : ℝ := φ^2
def c : ℝ := 1 + τ
def σ : ℝ := √(φ^3)

theorem phi_bounds : 1.618 < φ ∧ φ < 1.619 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have h' := Real.sqrt_nonneg 5
  unfold goldenRatio
  constructor <;> nlinarith

theorem rho_expr : ρ = φ - 1 := by rw [ρ,inv_goldenRatio]; linarith [goldenRatio_add_goldenConj]

theorem rho_bounds : 0.618 < ρ ∧ ρ < 0.619 := by
  rw [rho_expr]
  constructor <;> linarith [phi_bounds.1,phi_bounds.2]

theorem rho_pos : 0 < ρ := by linarith [rho_bounds.1]
theorem rho_lt : ρ < 1 := by linarith [rho_bounds.2]
theorem rho_phi : ρ * φ = 1 := inv_mul_cancel₀ goldenRatio_ne_zero
theorem phi_rho : φ * ρ = 1 := mul_inv_cancel₀ goldenRatio_ne_zero
theorem q_rho : q + ρ = 1 := by rw [q,rho_expr]; linarith [goldenRatio_sq]
theorem rho_q : ρ + q = 1 := add_comm ρ q ▸ q_rho
theorem q_bounds : 0.381 < q ∧ q < 0.382 := by
  constructor <;> linarith [rho_bounds.1,rho_bounds.2,q_rho]
theorem q_pos : 0 < q := by linarith [q_bounds.1]
theorem q_lt : q < 1 := by linarith [q_bounds.2]
theorem tau_q : τ * q = 1 := by rw [τ,q,← mul_pow,phi_rho,one_pow]
theorem tau_eq : τ = φ+1 := goldenRatio_sq
theorem tau_bounds : 2.618 < τ ∧ τ < 2.619 := by
  rw [tau_eq]; constructor <;> linarith [phi_bounds.1,phi_bounds.2]
theorem c_bounds : 3.618 < c ∧ c < 3.619 := by
  rw [c]; constructor <;> linarith [tau_bounds.1,tau_bounds.2]
theorem sigma_pos : 0 < σ := Real.sqrt_pos.mpr (pow_pos goldenRatio_pos 3)
theorem sigma_sq : σ^2 = φ^3 := Real.sq_sqrt (pow_nonneg goldenRatio_pos.le 3)
theorem sigma_bounds : 2 < σ ∧ σ < 2.1 := by
  have he : σ^2 = 2*φ+1 := by rw [sigma_sq,pow_succ,goldenRatio_sq]; nlinarith [goldenRatio_sq]
  constructor <;> nlinarith [sigma_pos,phi_bounds.1,phi_bounds.2]

theorem cancel_rho (i : ℕ) : ρ^i * φ^i = 1 := by rw [←mul_pow,rho_phi,one_pow]

theorem fib_approx (i : ℕ) : |(Nat.fib i : ℝ) - φ^i / √5| ≤ 1 := by
  rw [Real.coe_fib_eq,sub_div,sub_right_comm,sub_self,zero_sub,abs_neg,abs_div,abs_pow,
    abs_of_neg goldenConj_neg,abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
  have he : (-ψ)^i ≤ 1 := pow_le_one₀ (neg_nonneg.mpr goldenConj_neg.le) (by linarith [neg_one_lt_goldenConj])
  apply (div_le_one (by positivity : 0 < Real.sqrt 5)).mpr
  exact he.trans (by norm_num [Real.le_sqrt])

/-- A binomial probability with success probability q, zero also for u > b. -/
def mass (b u : ℕ) : ℝ := ρ^(b+u) * (b.choose u : ℝ)

def lower (b m : ℕ) : ℝ := ∑ u ∈ range (m+1), mass b u

/-- Contribution of one scale to the normalized count, with the scale
factor ρ^k omitted. -/
def tip (b m : ℕ) : ℝ := ρ^(b+m+3) * (parts b (m+2) : ℝ)

theorem mass_nn (b u : ℕ) : 0 ≤ mass b u :=
  mul_nonneg (pow_nonneg rho_pos.le _) (Nat.cast_nonneg _)

theorem mass_bin (b u : ℕ) :
    mass b u = q^u * ρ^(b-u) * (b.choose u : ℝ) := by
  unfold mass q
  by_cases hu : u ≤ b
  · rw [←pow_mul,←pow_add,show 2*u+(b-u)=b+u by omega]
  · simp [Nat.choose_eq_zero_of_lt (by omega : b < u)]

theorem mass_base (b : ℕ) : mass b 0 = ρ^b := by simp [mass]

theorem mass_step (b u : ℕ) :
    mass (b+1) (u+1) = ρ * mass b (u+1) + q * mass b u := by
  unfold mass q
  rw [Nat.choose_succ_succ,Nat.cast_add,
    show b+1+(u+1)=b+u+2 by omega,show b+(u+1)=b+u+1 by omega,pow_add,pow_succ]
  ring

theorem lower_step (b m : ℕ) : lower (b+1) m = lower b m - q * mass b m := by
  induction m with
  | zero =>
    simp only [lower, Nat.zero_add,sum_range_one,mass_base,pow_succ]
    linear_combination ρ^b * q_rho
  | succ m ih =>
    unfold lower at *
    rw [sum_range_succ,ih,sum_range_succ (n:=m+1),mass_step]
    linear_combination mass b (m+1) * q_rho

theorem lower_full (b : ℕ) : lower b b = 1 := by
  simp only [lower,mass_bin,←add_pow,q_rho,one_pow]

theorem lower_nn (b m : ℕ) : 0 ≤ lower b m := sum_nonneg fun _ _ => mass_nn _ _

theorem lower_mono (b : ℕ) : Monotone (lower b) := by
  intro i j h
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega : i+1 ≤ j+1))
    fun _ _ _ => mass_nn _ _

theorem lower_antitone (m : ℕ) : Antitone (fun b => lower b m) := by
  apply antitone_nat_of_succ_le
  intro b
  rw [lower_step]
  exact sub_le_self _ (mul_nonneg q_pos.le (mass_nn _ _))

theorem lower_le (b m : ℕ) : lower b m ≤ 1 := by
  rcases le_total b m with h|h
  · rw [←lower_full b]
    apply le_of_eq
    symm
    exact sum_subset (range_mono (by omega : b+1 ≤ m+1)) fun u _ h => by
      have hu : b < u := by simp at h; omega
      simp [mass,Nat.choose_eq_zero_of_lt hu]
  · exact (lower_mono b h).trans_eq (lower_full _)

theorem mass_le (b m : ℕ) : mass b m ≤ 1 := by
  refine le_trans ?_ (lower_le b m)
  exact single_le_sum (f:=mass b) (fun _ _ => mass_nn _ _) (mem_range.mpr (by omega))

theorem tip_nn (b m : ℕ) : 0 ≤ tip b m :=
  mul_nonneg (pow_nonneg rho_pos.le _) (Nat.cast_nonneg _)

theorem tip_expand (b m : ℕ) :
    tip b m = ∑ u ∈ range (m+2), ρ^(m+3-u) * mass b u := by
  rw [tip,parts,Nat.cast_sum,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  have := mem_range.mp hu
  rw [mass,←mul_assoc,←pow_add,show m+3-u+(b+u)=b+m+3 by omega]

theorem chunk_tilt {n k : ℕ} (hk : birth k ≤ n) :
    ρ^n * (chunk n 0 k : ℝ) = ρ^k * tip (n-birth k) (2^k) := by
  unfold chunk tip
  rw [Nat.sub_zero,←mul_assoc,←pow_add,show k+(n-birth k+2^k+3)=n by unfold birth at *; omega]

end RunAppend
