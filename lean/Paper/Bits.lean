module

public import Paper.Counter
public import Paper.Growth

@[expose] public section

/-! Bit length of the generation length, and an example of the exact counter. -/

open Real Filter Topology
open scoped goldenRatio

namespace RunAppend

/-- Number of binary digits of L n, counting one digit for zero. -/
def lengthBits (n : ℕ) := Nat.log 2 (L n) + 1

theorem lengthBits_spec {n : ℕ} (hn : 0 < n) :
    2 ^ (lengthBits n - 1) ≤ L n ∧ L n < 2 ^ lengthBits n := by
  have hp : 0 < L n := lt_of_lt_of_le hn (generation_length _)
  exact ⟨Nat.pow_log_le_self 2 hp.ne', Nat.lt_pow_succ_log_self (by decide : 1 < 2) (L n)⟩

private theorem bits_round (n : ℕ) :
    α * timeN (L n) < (lengthBits n : ℝ) ∧
      (lengthBits n : ℝ) ≤ α * timeN (L n) + 1 := by
  have he : α * timeN (L n) = logb (↑(2:ℕ)) (L n) := by
    norm_num only [α,timeN,logb,Nat.cast_ofNat]
    field_simp [(log_pos one_lt_goldenRatio).ne']
  rw [he,lengthBits,Nat.cast_add,Nat.cast_one]
  refine ⟨?_,add_le_add_left (Real.natLog_le_logb _ _) _⟩
  rw [← Real.natFloor_logb_natCast]
  exact Nat.lt_floor_add_one _

theorem lengthBits_error :
    ∀ᶠ n : ℕ in atTop, |(lengthBits n : ℝ) - α * ((n:ℝ) - logb 2 n)| ≤ 1 + α * clockE := by
  filter_upwards [length_log_error] with n h
  rw [abs_le] at h ⊢
  have hb := bits_round n
  constructor <;> linarith [hb.1,hb.2,mul_le_mul_of_nonneg_left h.1 alpha_pos.le,
    mul_le_mul_of_nonneg_left h.2 alpha_pos.le]

theorem lengthBits_rate : Tendsto (fun n : ℕ => (lengthBits n : ℝ) / n) atTop (𝓝 α) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => ((lengthBits n:ℝ) - α * timeN (L n))/n) atTop (𝓝 0) := by
    refine approach_zero ?_ (ht.const_div_atTop 1)
    filter_upwards with n
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ n),
      abs_of_pos (sub_pos.mpr (bits_round n).1)]
    exact div_le_div_of_nonneg_right (by linarith [(bits_round n).2]) (by positivity)
  have h := he.add (time_length.const_mul α)
  rw [mul_one,zero_add] at h
  exact h.congr (fun n => by ring)

theorem generation_65_fraction : 0.06056 < F 65 / lengthR 65 ∧ F 65 / lengthR 65 < 0.06057 := by
  have hl : (L 65:ℤ) = 10228800161220 := congrArg Prod.fst Streaming.generation_65
  have hf : countAt 5 65 = 619483393941 :=
    congrArg (fun t => t.2.2.2.2.2) Streaming.generation_65
  have hl' : lengthR 65 = 10228800161220 := by
    unfold lengthR
    rw [← Int.cast_natCast,hl]
    norm_num
  rw [hl',F,hf]
  norm_num

end RunAppend
