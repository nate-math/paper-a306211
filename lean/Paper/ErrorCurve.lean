module

public import Paper.ExitLimit

@[expose] public section

/-! The crossover curve. Its value is the mass omitted by cutting off
the two exits at logarithmic width z. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
namespace RunAppend

theorem Φ_strict : StrictMono Φ := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(Φ_deriv x).deriv]
  exact density_pos _

theorem passMass_pos (y z : ℝ) : 0 < passMass y z := by
  have h₁ : 0 ≤ 1-Φ (y+τ*z/σ) := sub_nonneg.mpr (Φ_bounds _).2
  have h₂ : 0 < Φ (y-z/σ) := (Φ_bounds (y-z/σ-1)).1.trans_lt
    (Φ_strict (by linarith))
  have hp := goldenRatio_pos
  have ht : 0 < τ := by linarith [tau_bounds.1]
  unfold passMass; positivity

theorem retained_pos (y z : ℝ) : 0 < retainedMass y z :=
  div_pos (passMass_pos _ _) (zero_lt_one.trans_le (shape_bounds _).1)

theorem shape_retained (y z : ℝ) : retainedMass y z * shape y = passMass y z :=
  div_mul_cancel₀ _ (zero_lt_one.trans_le (shape_bounds _).1).ne'

theorem retained_anti (y : ℝ) : StrictAnti (retainedMass y) := by
  intro z w h
  have ht : 0 < τ := by linarith [tau_bounds.1]
  have hs := sigma_pos
  have hh : Φ (y+τ*z/σ) < Φ (y+τ*w/σ) := Φ_strict (by gcongr)
  have he : Φ (y-w/σ) < Φ (y-z/σ) := Φ_strict (by gcongr)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (add_lt_add
    (mul_lt_mul_of_pos_left (sub_lt_sub_left hh 1) ht)
    (mul_lt_mul_of_pos_left he goldenRatio_pos)) (by positivity))
    (zero_lt_one.trans_le (shape_bounds _).1)

theorem retained_mem (y : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    retainedMass y z ∈ Icc (0:ℝ) 1 :=
  ⟨(retained_pos _ _).le,((retained_anti y).antitone hz).trans_eq (retained_zero y)⟩

theorem mismatch_strict (y : ℝ) : StrictMono (mismatch y) :=
  fun _ _ hz => sub_lt_sub_left (retained_anti y hz) 1

theorem mismatch_mem (y : ℝ) {z : ℝ} (hz : 0 < z) :
    mismatch y z ∈ Ioo (0:ℝ) 1 :=
  ⟨(mismatch_zero y).symm.trans_lt (mismatch_strict y hz),
   sub_lt_self _ (retained_pos _ _)⟩

theorem mismatch_cont : Continuous (fun p : ℝ × ℝ => mismatch p.1 p.2) := by
  apply continuous_const.sub
  apply Continuous.div _ (shape_cont.comp continuous_fst)
  · intro p; exact (zero_lt_one.trans_le (shape_bounds _).1).ne'
  · unfold passMass
    exact continuous_const.mul ((continuous_const.mul
      (continuous_const.sub (Φ_cont.comp (continuous_fst.add
        ((continuous_const.mul continuous_snd).div_const _))))).add
      (continuous_const.mul (Φ_cont.comp (continuous_fst.sub (continuous_snd.div_const _)))))

theorem mismatch_top (y : ℝ) : Tendsto (mismatch y) atTop (𝓝 1) := by
  have ht : 0 < τ := by linarith [tau_bounds.1]
  have hs := sigma_pos
  have ha : Tendsto (fun z : ℝ => y+τ*z/σ) atTop atTop :=
    tendsto_atTop_add_const_left _ y ((tendsto_id.const_mul_atTop ht).atTop_div_const hs)
  have hb : Tendsto (fun z : ℝ => y-z/σ) atTop atBot := by
    simpa only [sub_eq_add_neg,Function.comp_def,id_eq] using
      tendsto_atBot_add_const_left atTop y (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hs))
  have hh := (((((Φ_top.comp ha).const_sub 1).const_mul τ).add
    ((Φ_bot.comp hb).const_mul φ)).const_mul (2/√5)).div_const (shape y)
  simp only [sub_self,mul_zero,zero_add,zero_div] at hh
  have he := hh.const_sub 1
  rw [sub_zero] at he
  exact he

theorem mismatch_lipschitz (y z w : ℝ) :
    |mismatch y z - mismatch y w| ≤ 6*|z-w| := by
  have hs := sigma_pos
  have ht : 0 < τ := by linarith [tau_bounds.1]
  have he := (shape_bounds y).1
  have hh := abs_nonneg (z-w)
  have ha : |Φ (y+τ*w/σ)-Φ (y+τ*z/σ)| ≤ (3/2)*|z-w| := by
    refine (Φ_lipschitz _ _).trans ?_
    rw [abs_sub_comm,add_sub_add_left_eq_sub,←sub_div,←mul_sub,abs_div,abs_mul,
      abs_of_pos ht,abs_of_pos hs,div_le_iff₀ hs]
    nlinarith [tau_bounds.2,sigma_bounds.1]
  have hb : |Φ (y-z/σ)-Φ (y-w/σ)| ≤ |z-w| := by
    refine (Φ_lipschitz _ _).trans ?_
    rw [sub_sub_sub_cancel_left,←sub_div,abs_div,abs_sub_comm w,abs_of_pos hs,div_le_iff₀ hs]
    nlinarith [sigma_bounds.1]
  rw [mismatch,mismatch,sub_sub_sub_cancel_left,abs_sub_comm,retainedMass,retainedMass,
    ←sub_div,abs_div,abs_of_pos (zero_lt_one.trans_le he)]
  refine (div_le_self (abs_nonneg _) he).trans ?_
  unfold passMass
  rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2/√5)]
  refine (mul_le_of_le_one_left (abs_nonneg _) factor_bounds.2).trans ?_
  rw [add_sub_add_comm,←mul_sub,←mul_sub,sub_sub_sub_cancel_left]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos ht,abs_of_pos goldenRatio_pos]
  have h₁ := mul_le_mul_of_nonneg_left ha ht.le
  have h₂ := mul_le_mul_of_nonneg_left hb goldenRatio_pos.le
  nlinarith [tau_bounds.2,phi_bounds.2]

end RunAppend
