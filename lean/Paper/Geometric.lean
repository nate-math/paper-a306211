module

public import Paper.Transport

@[expose] public section

/-! An elementary way of summing the five-counts across all rows.
The coefficient 20 on six steps exceeds the length growth φ^6. -/
open Real Filter Topology Finset
open scoped goldenRatio
noncomputable section
namespace RunAppend

theorem J_add_le {n : ℕ} (hn : 12 ≤ n) (j : ℕ) :
    J n j + J n (j+1) ≤ J (n+1) j := by rw [J_step hn]; omega

theorem J_three {n : ℕ} (hn : 12 ≤ n) (j : ℕ) :
    J n j+3*J n (j+1)+3*J n (j+2)+J n (j+3) ≤ J (n+3) j := by
  have ha := J_add_le hn j
  have hb := J_add_le hn (j+1)
  have hc := J_add_le hn (j+2)
  have hd := J_add_le (n:=n+1) (by omega) j
  have he := J_add_le (n:=n+1) (by omega) (j+1)
  have hf := J_add_le (n:=n+2) (by omega) j
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  omega

theorem J_six {n : ℕ} (hn : 12 ≤ n) (j : ℕ) :
    20*J n (j+3) ≤ J (n+6) j := by
  have ha := J_three hn j
  have hb := J_three hn (j+1)
  have hc := J_three hn (j+2)
  have hd := J_three hn (j+3)
  have he := J_three (n:=n+3) (by omega) j
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  omega

theorem J_eventually : ∀ᶠ n in atTop, (J n 0:ℝ) ≤ 2*F n := by
  filter_upwards [eventually_ge_atTop 14,poly_F 1700 5] with n hn h
  have hh : 1700*(n:ℝ)^5 ≤ F n := le_trans (by gcongr; linarith) h
  linarith [abs_le.mp (five_abs hn)]

theorem length_six : ∀ᶠ n : ℕ in atTop, lengthR (n+6) ≤ 19*lengthR n := by
  have h (j : ℕ) : ∀ᶠ n : ℕ in atTop, lengthR (n+j) ≤ 1.63^j*lengthR n := by
    induction j with
    | zero => simp
    | succ j ih =>
      filter_upwards [ih,eventually_gt_atTop 0,
        (tendsto_add_atTop_nat j).eventually
          (length_ratio.eventually (ge_mem_nhds (by linarith [phi_bounds.2] : φ < 1.63)))]
        with n hi hn h
      have he := (div_le_iff₀ (L_pos (by omega : 0 < n+j))).mp h
      rw [←Nat.add_assoc,pow_succ']
      linarith
  filter_upwards [h 6] with n hn
  exact hn.trans (mul_le_mul_of_nonneg_right (by norm_num) (L_nn _))

theorem J_geometric :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
      √(n:ℝ)*(J n j:ℝ) ≤ 40*0.99^j*lengthR n := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp
    (((J_eventually.and length_six).and fives_fraction_cap).and (eventually_ge_atTop 12))
  have hh (j n : ℕ) (hn : b ≤ n) :
      √(n:ℝ)*(J n j:ℝ) ≤ 40*0.99^j*lengthR n := by
    induction j using Nat.strong_induction_on generalizing n with
    | ind j ih =>
      obtain ⟨⟨⟨hu,hl⟩,hf⟩,ha⟩ := hb n hn
      by_cases hj : j < 3
      · have hz := mul_le_mul_of_nonneg_left
          ((Nat.cast_le.mpr (J_mono n (Nat.zero_le j))).trans hu) (sqrt_nonneg (n:ℝ))
        have hx : (36:ℝ) ≤ 40*0.99^j := by interval_cases j <;> norm_num
        linarith [mul_le_mul_of_nonneg_right hx (L_nn n)]
      · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj)
        rw [Nat.add_comm 3]
        have hy := ih d (by omega) (n+6) (by omega)
        have he : (20:ℝ)*J n (d+3) ≤ J (n+6) d := by exact_mod_cast J_six ha d
        have hx := mul_le_mul (show √(n:ℝ) ≤ √(↑(n+6:ℕ):ℝ) by gcongr; omega)
          he (by positivity) (by positivity)
        have hh := mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ 40*0.99^d by positivity)
        rw [pow_add]
        linarith [mul_nonneg (show (0:ℝ) ≤ 0.99^d by positivity) (L_nn n)]
  exact (eventually_ge_atTop b).mono fun n hn j => hh j n hn

theorem work_uniform : ∀ᶠ n : ℕ in atTop, ∀ s : ℕ,
    √(n:ℝ)*workload s n 0 0 ≤ 4000*lengthR n := by
  filter_upwards [J_geometric] with n hn
  intro s
  rw [workload,mul_sum]
  calc
    _ ≤ ∑ j ∈ range (n+1), (40:ℝ)*0.99^j*lengthR n := by
      apply sum_le_sum
      intro j _
      rw [Nat.zero_add,mul_left_comm]
      exact (mul_le_of_le_one_left (by positivity) (fade_le _ _)).trans (hn j)
    _ ≤ _ := by
      rw [←sum_mul,←mul_sum]
      apply mul_le_mul_of_nonneg_right _ (L_nn _)
      rw [geom_sum_eq (by norm_num : (0.99:ℝ) ≠ 1)]
      have he : (0:ℝ) < 0.99^(n+1) := by positivity
      norm_num
      linarith

theorem allowance_relative : ∀ᶠ n in atTop, ∀ s,
    allowance s n 0 ≤ 3000*(baseIndex s+5:ℝ)*F n := by
  filter_upwards [J_eventually,poly_F (8^7) 7] with n hn hp
  intro s
  refine (allowance_upper _ _).trans ?_
  have hh := (work_relative s n 0).trans (mul_le_mul_of_nonneg_left hn (by positivity))
  linarith [F_nn n,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (baseIndex s)) (F_nn n)]

theorem allowance_uniform : ∀ᶠ n : ℕ in atTop, ∀ s,
    √(n:ℝ)*allowance s n 0 ≤ 4100000*lengthR n := by
  filter_upwards [work_uniform,poly_F (8^7) 7,fives_fraction_cap] with n hn hp hf
  intro s
  have h := mul_le_mul_of_nonneg_left (allowance_upper s n) (sqrt_nonneg (n:ℝ))
  linarith [hn s,mul_le_mul_of_nonneg_left hp (sqrt_nonneg (n:ℝ)),L_nn n]

end RunAppend
