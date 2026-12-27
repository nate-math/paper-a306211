module

public import Paper.Partial
public import Paper.Limits

@[expose] public section

/-! Comparison of consecutive scales. The wider interval is convenient
when taking a bounded shift in generation time. -/
open Real Filter Topology Set Finset
open scoped goldenRatio
noncomputable section
namespace RunAppend

def Bracket (n k : ℕ) := 8 ≤ k ∧ phaseX n k ∈ Icc c (2*c)
def Wide (n k : ℕ) := 8 ≤ k ∧ phaseX n k ∈ Icc (3.5:ℝ) 7.5

def indexK (n : ℕ) :=
  if c ≤ phaseX n (scale n) then scale n else scale n-1

theorem phase_next (n k : ℕ) : phaseX n (k+1) = phaseX n k / 2 := by
  rw [phaseX,phaseX,pow_succ]
  ring

theorem phase_down (n : ℕ) : Antitone (phaseX n) := by
  intro i j h
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (pow_le_pow_right₀ (by norm_num) h)

theorem index_top : Tendsto indexK atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [scale_top.eventually (eventually_ge_atTop (b+1))] with i hi
  unfold indexK; split <;> omega

theorem selected : ∀ᶠ n in atTop, Bracket n (indexK n) := by
  filter_upwards [index_top.eventually (eventually_ge_atTop 8),eventually_ge_atTop 700,
    scale_top.eventually (eventually_ge_atTop 1)] with n h hn hu
  refine ⟨h,?_⟩
  obtain ⟨a,b⟩ := phase_bounds (select_scale hn).1
  unfold indexK
  split
  · exact ⟨by assumption,by linarith [c_bounds.1]⟩
  · have he := phase_next n (scale n-1)
    rw [Nat.sub_add_cancel hu] at he
    constructor <;> linarith [c_bounds.2]

theorem Bracket.wide {n k : ℕ} (h : Bracket n k) : Wide n k :=
  ⟨h.1,by linarith [h.2.1,c_bounds.1],by linarith [h.2.2,c_bounds.2]⟩

theorem Wide.born {n k : ℕ} (h : Wide n k) : 14 ≤ n ∧ birth (k+1) ≤ n := by
  have hn := h.2.1
  rw [phaseX,le_div_iff₀ (by positivity)] at hn
  have hu : 7*2^k ≤ 2*n := by exact_mod_cast (by linarith : 7*(2:ℝ)^k ≤ 2*n)
  have := small_k h.1
  unfold birth
  rw [pow_succ]
  omega

theorem mem_level {n k : ℕ} (hn : 12 ≤ n) (h : 3 ≤ k) (hb : birth k ≤ n) :
    k ∈ levels n := by
  apply Finset.mem_Icc.mpr
  refine ⟨h,?_⟩
  by_contra! he
  have := (clock hn).2.2
  have := birth_mono (show epoch n+1 ≤ k by omega)
  omega

theorem Wide.pair {n k : ℕ} (h : Wide n k) : k ∈ levels n ∧ k+1 ∈ levels n := by
  obtain ⟨hn,hb⟩ := h.born
  have := h.1
  have := birth_strict (show k < k+1 by omega)
  exact ⟨mem_level (by omega) (by omega) (by omega),mem_level (by omega) (by omega) hb⟩

theorem G_two : 0 < G 2 := by
  rw [G_low (by norm_num : (2:ℝ) ≤ 3)]
  have : 0 < log 2 := log_pos (by norm_num)
  positivity

theorem rate_floor {t : ℝ} (h : t ∈ Icc (3:ℝ) 6) : G 6 ≤ G t := by
  rcases le_total t c with ht|ht
  · exact G_six.2.le.trans (G_up.monotoneOn
      ⟨by norm_num,by linarith [c_bounds.1]⟩ ⟨by linarith [h.1],ht⟩ h.1)
  · exact G_down.antitoneOn (mem_Ici.mpr ht) (mem_Ici.mpr (by linarith [c_bounds.2])) h.2

theorem Wide.floor {n k : ℕ} (h : Wide n k) : G 6 ≤ envelope (phaseX n k) := by
  rcases le_total (phaseX n k) 6 with ht|ht
  · exact le_max_of_le_left (rate_floor ⟨by linarith [h.2.1],ht⟩)
  · exact le_max_of_le_right (rate_floor ⟨by linarith,by linarith [h.2.2]⟩)

def remoteRate := max (G 2) (G 7)
def separation := G 6 - remoteRate
theorem remote_pos : 0 < remoteRate := G_two.trans_le (le_max_left _ _)
theorem separation_pos : 0 < separation := by
  apply sub_pos.mpr
  exact max_lt G_six.1 (G_down (mem_Ici.mpr (by linarith [c_bounds.2]))
    (mem_Ici.mpr (by linarith [c_bounds.2])) (by norm_num))

theorem Wide.remote {n k i : ℕ} (h : Wide n k) (hi : i ∈ levels n)
    (hi₁ : i ≠ k) (hi₂ : i ≠ k+1) : G (phaseX n i) ≤ remoteRate := by
  rcases lt_or_gt_of_ne hi₁ with hl|hl
  · have hp := phase_down n (show i+1 ≤ k by omega)
    rw [phase_next] at hp
    have hu : 7 ≤ phaseX n i := by linarith [h.2.1]
    exact le_max_of_le_right (G_down.antitoneOn
      (mem_Ici.mpr (by linarith [c_bounds.2])) (mem_Ici.mpr (by linarith [c_bounds.2])) hu)
  · have hp := phase_down n (show k+1+1 ≤ i by omega)
    rw [phase_next,phase_next] at hp
    have hu : phaseX n i ≤ 2 := by linarith [h.2.2]
    have hn := h.born.1
    have he := born_le (by omega : 12 ≤ n) hi
    have ht : 1 ≤ phaseX n i := by
      rw [phaseX,le_div_iff₀ (by positivity),one_mul]
      unfold birth at he
      exact_mod_cast (by omega : 2^i ≤ n)
    exact le_max_of_le_left (G_up.monotoneOn ⟨ht,by linarith [c_bounds.1]⟩
      ⟨by norm_num,by linarith [c_bounds.1]⟩ hu)

def pairSum (n k : ℕ) := scaleB n k + scaleB n (k+1)
def model (n k : ℕ) := exp (n * envelope (phaseX n k))

theorem pairSum_pos (n k : ℕ) : 0 < pairSum n k := add_pos (scaleB_pos _ _) (scaleB_pos _ _)
theorem slackB_pos (n : ℕ) : 0 < slackB n := zero_lt_one.trans_le (slackB_ge n)

theorem model_eq (n k : ℕ) : model n k = max (exp (expo n k)) (exp (expo n (k+1))) := by
  have h : (n:ℝ)*max (G (phaseX n k)) (G (phaseX n (k+1))) =
      max (expo n k) (expo n (k+1)) := mul_max_of_nonneg _ _ (Nat.cast_nonneg _)
  rw [model,envelope,←phase_next,h]
  exact exp_monotone.map_max

theorem Wide.cost {n k : ℕ} (h : Wide n k) :
    pairSum n k ≤ 2*slackB n * model n k ∧ model n k ≤ slackB n * pairSum n k := by
  have hn := h.born.1
  obtain ⟨h₁,h₂⟩ := scaleB_cost (born_le (by omega : 12 ≤ n) h.pair.1)
  obtain ⟨h₃,h₄⟩ := scaleB_cost h.born.2
  have ha := slackB_pos n
  rw [model_eq,pairSum]
  constructor
  · have hx := mul_le_mul_of_nonneg_left (le_max_left (exp (expo n k)) (exp (expo n (k+1)))) ha.le
    have hy := mul_le_mul_of_nonneg_left (le_max_right (exp (expo n k)) (exp (expo n (k+1)))) ha.le
    linarith
  · rw [mul_add]
    exact max_le (h₂.trans (le_add_of_nonneg_right (mul_nonneg ha.le (scaleB_pos _ _).le)))
      (h₄.trans (le_add_of_nonneg_left (mul_nonneg ha.le (scaleB_pos _ _).le)))

end RunAppend
