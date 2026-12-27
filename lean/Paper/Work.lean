module

public import Paper.FibLaw

@[expose] public section

/-! Weighted counts along a column of the corrected array. -/
open Real Filter Topology Finset
noncomputable section
namespace RunAppend

def workload (s n j h : ℕ) := ∑ i ∈ range (n+1), fade s (h+i)*(J n (j+i):ℝ)

theorem work_nn (s n j h : ℕ) : 0 ≤ workload s n j h :=
  sum_nonneg fun _ _ => mul_nonneg (fade_pos _ _).le (Nat.cast_nonneg _)

theorem work_deeper {n : ℕ} (hn : 12 ≤ n) (s j h : ℕ) :
    workload s n j h = fade s h * J n j + workload s n (j+1) (h+1) := by
  unfold workload
  rw [sum_range_succ',sum_range_succ (n:=n) (f:=fun i => fade s (h+1+i)*(J n (j+1+i):ℝ))]
  rw [cutoff_zero hn (by omega : n ≤ j+1+n),Nat.cast_zero,mul_zero]
  simp only [add_zero]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show h+(i+1)=h+1+i by omega,show j+(i+1)=j+1+i by omega]

theorem work_top {n : ℕ} (hn : 12 ≤ n) (s j : ℕ) : (J n j:ℝ) ≤ workload s n j 0 := by
  rw [work_deeper hn,fade,Nat.zero_sub,pow_zero,one_mul]
  exact le_add_of_nonneg_right (work_nn _ _ _ _)

theorem work_step {n : ℕ} (hn : 12 ≤ n) (s j h : ℕ) :
    workload s n j h + workload s n (j+1) h ≤ workload s (n+1) j h := by
  unfold workload
  rw [sum_range_succ (n:=n+1),←sum_add_distrib]
  refine (sum_le_sum ?_).trans (le_add_of_nonneg_right
    (mul_nonneg (fade_pos _ _).le (Nat.cast_nonneg _)))
  intro i _
  rw [←mul_add,←Nat.cast_add]
  apply mul_le_mul_of_nonneg_left _ (fade_pos _ _).le
  rw [J_step hn,show j+1+i=j+i+1 by omega]
  exact Nat.cast_le.mpr (Nat.le_add_right _ _)

def reservoir (s h : ℕ) := ((baseIndex s+1-h:ℕ):ℝ) + 3*fade s h

theorem reservoir_nn (s h : ℕ) : 0 ≤ reservoir s h :=
  add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (fade_pos _ _).le)

theorem reserve_step (s h : ℕ) :
    fade s h + reservoir s (h+1) ≤ reservoir s h := by
  by_cases he : h < baseIndex s+1
  · rw [reservoir,reservoir,fade,fade,Nat.sub_eq_zero_of_le he.le,
      Nat.sub_eq_zero_of_le (by omega : h+1 ≤ baseIndex s+1),show baseIndex s+1-h=baseIndex s+1-(h+1)+1 by omega,
      Nat.cast_succ]
    simp; linarith
  · have hf : fade s (h+1) = fade s h*ρ := by
      rw [fade,fade,show h+1-(baseIndex s+1)=h-(baseIndex s+1)+1 by omega,pow_succ]
    rw [reservoir,reservoir,Nat.sub_eq_zero_of_le (by omega : baseIndex s+1 ≤ h+1),
      Nat.sub_eq_zero_of_le (by omega : baseIndex s+1 ≤ h),hf]
    push_cast
    nlinarith [fade_pos s h,rho_bounds.2]

theorem fade_sum (s m h : ℕ) : ∑ i ∈ range m, fade s (h+i) ≤ reservoir s h := by
  induction m generalizing h with
  | zero => simpa using reservoir_nn s h
  | succ m ih =>
    rw [sum_range_succ',Nat.add_zero,add_comm]
    refine le_trans ?_ (reserve_step s h)
    apply add_le_add_right
    simpa only [Nat.add_assoc,Nat.add_comm 1] using ih (h+1)

theorem work_relative (s n j : ℕ) :
    workload s n j 0 ≤ (baseIndex s+4:ℝ) * J n j := by
  calc
    _ ≤ ∑ i ∈ range (n+1), fade s (0+i)*(J n j:ℝ) := by
      apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (J_mono n (Nat.le_add_right _ i)))
        (fade_pos _ _).le
    _ ≤ _ := by
      rw [←sum_mul]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      refine (fade_sum _ _ _).trans_eq ?_
      rw [reservoir,fade,Nat.zero_sub,Nat.sub_zero,pow_zero,Nat.cast_succ]; ring

def allowance (s n j : ℕ) :=
  1000*(((n+8).choose (7-j):ℝ) + workload s n j 0) - 100

theorem allowance_min (s n j : ℕ) : 900 ≤ allowance s n j := by
  have hp : (1:ℝ) ≤ (n+8).choose (7-j) := by
    exact_mod_cast (Nat.choose_pos (by omega : 7-j ≤ n+8))
  unfold allowance
  linarith [work_nn s n j 0]

theorem allowance_step {n j : ℕ} (hn : 12 ≤ n) (hj : j < 6) (s : ℕ) :
    allowance s n j + allowance s n (j+1) + 31 ≤ allowance s (n+1) j := by
  have hh : (n+1+8).choose (7-j) = (n+8).choose (7-(j+1))+(n+8).choose (7-j) := by
    have he := Nat.choose_succ_succ (n+8) (7-(j+1))
    rwa [show (n+8).succ=n+1+8 by omega,show (7-(j+1)).succ=7-j by omega] at he
  unfold allowance
  rw [hh,Nat.cast_add]
  linarith [work_step hn s j 0]

theorem allowance_six (s n : ℕ) : allowance s n 6 =
    1000*((n:ℝ)+8 + workload s n 6 0) - 100 := by
  rw [allowance,show 7-6=1 by rfl,Nat.choose_one_right]
  push_cast; rfl

theorem allowance_upper (s n : ℕ) :
    allowance s n 0 ≤ 1000*((8:ℝ)^7*((n:ℝ)+1)^7 + workload s n 0 0) := by
  rw [allowance,Nat.sub_zero]
  refine (sub_le_self _ (by norm_num : (0:ℝ) ≤ 100)).trans ?_
  gcongr
  rw [←mul_pow]
  have he : ((n+8).choose 7:ℝ) ≤ ((n:ℝ)+8)^7 := by
    exact_mod_cast Nat.choose_le_pow (n+8) 7
  exact he.trans (by gcongr; linarith [Nat.cast_nonneg (α:=ℝ) n])

end RunAppend
