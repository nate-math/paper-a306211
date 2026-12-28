module

public import Paper.Limits
public import Paper.Partial

@[expose] public section

noncomputable section Bracket

/-! Comparison of consecutive scales. The wider interval is convenient
when taking a bounded shift in generation time. -/
open Real Filter Topology Set Finset
open scoped goldenRatio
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

end Bracket

noncomputable section Remote

/-! Polynomial factors in the rate estimate and exponential accuracy
of the sum of two neighboring scales. -/

open Finset Real Filter Topology
open scoped goldenRatio
namespace RunAppend

theorem J_real (n : ℕ) : (J n 0 : ℝ) = ∑ i ∈ levels n, scaleB n i := by
  rw [J_eq,Nat.cast_sum]; rfl

theorem Wide.remote_sum {n k : ℕ} (h : Wide n k) :
    |(J n 0:ℝ)-pairSum n k| ≤ (n:ℝ)*slackB n*exp (n*remoteRate) := by
  obtain ⟨h₁,h₂⟩ := h.pair
  let s := ((levels n).erase k).erase (k+1)
  have he : (J n 0:ℝ)-pairSum n k = ∑ i ∈ s, scaleB n i := by
    unfold s
    rw [J_real,pairSum,sum_erase_eq_sub (mem_erase.mpr ⟨by omega,h₂⟩),sum_erase_eq_sub h₁]
    ring
  rw [he,abs_of_nonneg (sum_nonneg (fun i _ => (scaleB_pos n i).le))]
  calc
    _ ≤ ∑ _i ∈ s, slackB n * exp (n*remoteRate) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hx,hy⟩ := mem_erase.mp hi
      obtain ⟨hz,hi⟩ := mem_erase.mp hy
      have hl := h.born.1
      refine (scaleB_cost (born_le (by omega : 12 ≤ n) hi)).1.trans ?_
      exact mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h.remote hi hz hx) (Nat.cast_nonneg n)))
        (slackB_pos n).le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_assoc]
      have hcard : s.card ≤ n := by
        refine card_erase_le.trans (card_erase_le.trans ?_)
        rw [levels,Nat.card_Icc,epoch]; omega
      have := slackB_pos n
      gcongr

theorem five_abs {n : ℕ} (hn : 14 ≤ n) : |F n - J n 0| ≤ 1700*(n:ℝ)^5 := by
  have he := five_error hn
  unfold main5 at he
  unfold F
  exact_mod_cast he

def errorC := 1700 + 8*binPad
theorem errorC_pos : 0 < errorC := by unfold errorC; linarith [binPad_ge]

theorem Wide.error {n k : ℕ} (h : Wide n k) :
    |F n-pairSum n k| ≤ errorC*((n:ℝ)+1)^5 * exp (n*remoteRate) := by
  refine (abs_sub_le _ (J n 0:ℝ) _).trans ((add_le_add (five_abs h.born.1)
    h.remote_sum).trans ?_)
  have hp : 0 ≤ binPad := zero_le_one.trans binPad_ge
  have hr := remote_pos
  have hx : (n:ℝ)*((n:ℝ)+1)^2 ≤ ((n:ℝ)+1)^5 := by
    calc
      _ ≤ ((n:ℝ)+1)*((n:ℝ)+1)^2 := by gcongr; linarith
      _ = ((n:ℝ)+1)^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by simp) (by decide)
  have he : 1 ≤ exp (n*remoteRate) := Real.one_le_exp_iff.mpr (by positivity)
  unfold errorC slackB
  rw [add_mul,add_mul]
  apply add_le_add
  · exact le_trans (by gcongr; linarith : 1700*(n:ℝ)^5 ≤ 1700*((n:ℝ)+1)^5)
      (le_mul_of_one_le_right (by positivity) he)
  · rw [mul_left_comm (n:ℝ)]
    gcongr

theorem poly_exp_zero (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^d * exp (-r*n)) atTop (𝓝 0) := by
  have hu := tendsto_pow_const_mul_const_pow_of_lt_one d (exp_pos (-r)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos hr))
  have he := ((hu.comp (tendsto_add_atTop_nat 1)).mul_const (exp r))
  rw [zero_mul] at he
  refine he.congr fun n => ?_
  simp only [Function.comp_apply, ←Real.exp_nat_mul, Nat.cast_add,Nat.cast_one]
  rw [mul_assoc,←exp_add,show ((n:ℝ)+1)* -r + r = -r*n by ring]

theorem poly_le_exp (D : ℝ) (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, D*((n:ℝ)+1)^d ≤ exp (n*r) := by
  have h := (poly_exp_zero d hr).const_mul D
  rw [mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one)] with n hn
  rw [neg_mul,mul_comm r,exp_neg,←mul_assoc,←div_eq_mul_inv,
    div_le_one (exp_pos _)] at hn
  exact hn

theorem Wide.model_lower {n k : ℕ} (h : Wide n k) :
    exp (n*G 6) ≤ slackB n * pairSum n k :=
  le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.floor (Nat.cast_nonneg n))) h.cost.2

theorem pair_error_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ k, Wide n k →
      |F n - pairSum n k| ≤ exp (-(separation/2)*n)*pairSum n k := by
  filter_upwards [poly_le_exp (errorC*(8*binPad)) 7 (half_pos separation_pos)] with n hn
  intro k h
  have hh := h.model_lower
  apply le_of_mul_le_mul_left _ (slackB_pos n)
  calc
    _ ≤ slackB n * (errorC*((n:ℝ)+1)^5 * exp (n*remoteRate)) :=
      mul_le_mul_of_nonneg_left h.error (slackB_pos n).le
    _ = errorC*(8*binPad)*((n:ℝ)+1)^7*exp (n*remoteRate) := by unfold slackB; ring
    _ ≤ exp (n*(separation/2))*exp (n*remoteRate) :=
      mul_le_mul_of_nonneg_right hn (exp_pos _).le
    _ = exp (-(separation/2)*n) * exp (n*G 6) := by
      rw [←exp_add,←exp_add]; unfold separation; congr 1; ring
    _ ≤ _ := by rw [mul_left_comm (slackB n)]; exact mul_le_mul_of_nonneg_left hh (exp_pos _).le

theorem decays {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => exp (-r*n)) atTop (𝓝 0) := by
  simpa only [pow_zero,one_mul] using poly_exp_zero 0 hr

theorem pair_comparable :
    ∀ᶠ n : ℕ in atTop, ∀ k, Wide n k →
      pairSum n k ≤ 2*F n ∧ F n ≤ 2*pairSum n k := by
  filter_upwards [pair_error_eventually,(decays (half_pos separation_pos)).eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn hh
  intro k h
  have hu := abs_le.mp ((hn k h).trans (mul_le_mul_of_nonneg_right hh (pairSum_pos n k).le))
  constructor <;> linarith [pairSum_pos n k]

theorem G_six_pos : 0 < G 6 := G_two.trans G_six.1

theorem F_exponential :
    ∀ᶠ n : ℕ in atTop, exp (n*(G 6/2)) ≤ F n := by
  filter_upwards [selected,pair_comparable,poly_le_exp (2*(8*binPad)) 2 (half_pos G_six_pos)]
    with n hs h hp
  have hu : 2 * slackB n ≤ exp (n*(G 6/2)) := by
    rw [slackB,←mul_assoc]; exact hp
  apply le_of_mul_le_mul_left _ (exp_pos (n*(G 6/2)))
  rw [←exp_add,show (n:ℝ)*(G 6/2)+n*(G 6/2)=n*G 6 by ring]
  refine hs.wide.model_lower.trans ?_
  calc
    _ ≤ slackB n*(2*F n) := mul_le_mul_of_nonneg_left (h _ hs.wide).1 (slackB_pos n).le
    _ = 2*slackB n*F n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (F_nn n)

theorem F_positive : ∀ᶠ n : ℕ in atTop, 0 < F n :=
  F_exponential.mono (fun _ h => (exp_pos _).trans_le h)

theorem F_top : Tendsto F atTop atTop := by
  refine tendsto_atTop_mono' _ F_exponential ?_
  exact tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos G_six_pos))

theorem poly_F (D : ℝ) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, D*((n:ℝ)+1)^d ≤ F n :=
  ((poly_le_exp D d (half_pos G_six_pos)).and F_exponential).mono fun _ h => h.1.trans h.2

theorem poly_div_F (d : ℕ) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^d/F n) atTop (𝓝 0) := by
  refine approach_zero ?_ (poly_exp_zero d (half_pos G_six_pos))
  filter_upwards [F_exponential] with n h
  have hp := (exp_pos _).trans_le h
  rw [abs_of_pos (by positivity),neg_mul,mul_comm (G 6/2),exp_neg,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (exp_pos _) h

theorem J_double {n : ℕ} (hn : 12 ≤ n) : (J (n+1) 0:ℝ) ≤ 2*(J n 0:ℝ)+1 := by
  have he := small_J_step hn (j:=0) (by omega)
  rw [Nat.zero_add] at he
  have := J_mono n (by omega : 0 ≤ 1)
  have hl : J (n+1) 0 ≤ 2*J n 0+1 := by unfold hit at he; split at he <;> omega
  exact_mod_cast hl

theorem F_step_bound :
    ∀ᶠ n : ℕ in atTop, F (n+1) ≤ 3*F n := by
  filter_upwards [eventually_ge_atTop 14,poly_F 5200 5] with n hn hf
  have h₁ := abs_le.mp (five_abs hn)
  have h₂ := abs_le.mp (five_abs (n:=n+1) (by omega))
  rw [Nat.cast_add,Nat.cast_one] at h₂
  have hu : (n:ℝ)^5 ≤ ((n:ℝ)+1)^5 := by gcongr; linarith
  have hv : 1 ≤ ((n:ℝ)+1)^5 := one_le_pow₀ (by simp)
  linarith [J_double (n:=n) (by omega)]

theorem pair_approx {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (h : ∀ᶠ i in atTop, Wide (n i) (k i)) :
    Tendsto (fun i => F (n i)/pairSum (n i) (k i)) atTop (𝓝 1) := by
  refine const_approach ?_ ((decays (half_pos separation_pos)).comp hn)
  filter_upwards [hn.eventually pair_error_eventually,h] with i hi hw
  have hp := pairSum_pos (n i) (k i)
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact hi _ hw

end RunAppend

end Remote
