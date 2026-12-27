module

public import Paper.Even
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Quantitative forms of the shared oscillation in counts of 2 and 4.
All estimates here have explicit constants. -/
namespace RunAppend
open Finset

theorem epoch_le_log {n : ℕ} (h : 12 ≤ n) : epoch n ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by decide)
  have := (clock h).2.1
  unfold birth at this
  omega

theorem block_here {n : ℕ} (hn : 12 ≤ n) :
    ∃ k x, 2 ≤ k ∧ k ≤ Nat.log 2 n ∧ x ≤ 2^k ∧ n = birth k + x := by
  obtain ⟨hk, h, h'⟩ := clock hn
  rw [next_birth] at h'
  exact ⟨epoch n,n-birth (epoch n),hk,epoch_le_log hn,by omega,by omega⟩

theorem two_third_le {n : ℕ} (hn : 12 ≤ n) :
    |third (countAt 2) n| ≤ (Nat.log 2 n : ℤ) := by
  obtain ⟨k,x,hk,hK,hx,rfl⟩ := block_here hn
  have hf := (even_block k x hk hx).1
  rw [hf,abs_le]
  split <;> omega

def residual (n : ℕ) : ℤ := 12*coupled n - (n : ℤ)^4 + 24*(n : ℤ)^3

theorem second_residual {n : ℕ} (hn : 12 ≤ n) :
    |second residual n| ≤ 500 + 84*(Nat.log 2 n : ℤ) := by
  obtain ⟨k,x,hk,hK,hx,rfl⟩ := block_here hn
  have he := (even_block k x hk hx).2.2
  have h : ∀ i : ℕ, second residual i =
      12*second coupled i - 12*(i : ℤ)^2 + 120*i + 130 := by
    intro i
    simp only [second,diff,residual]
    push_cast
    ring
  rw [h,he,sq,abs_le]
  omega

theorem accumulate {f : ℕ → ℤ} {a n : ℕ} (ha : a ≤ n) {B : ℤ}
    (h : ∀ i, a ≤ i → i < n → |diff f i| ≤ B) :
    |f n| ≤ |f a| + (↑(n-a) : ℤ)*B := by
  induction ha with
  | refl => simp
  | @step n hn ih =>
    change a ≤ n at hn
    simp only [Nat.succ_eq_add_one]
    have h₁ := ih fun i hi hl => h i hi (by omega)
    have h₂ := h n hn (by omega)
    have he := abs_add_le (f n) (diff f n)
    unfold diff at h₂ he
    rw [add_sub_cancel] at he
    rw [show n+1-a=n-a+1 by omega,Int.natCast_add,Int.natCast_one,add_mul,one_mul]
    omega

theorem accumulate_simple {f : ℕ → ℤ} {n : ℕ} (hn : 12 ≤ n) {B : ℤ}
    (hb : |f 12| ≤ 12*B) (h : ∀ i, 12 ≤ i → i ≤ n → |diff f i| ≤ B) :
    |f n| ≤ (n : ℤ)*B := by
  have he := accumulate hn (f:=f) (B:=B) fun i hi hl => h i hi (by omega)
  rw [Int.natCast_sub hn, sub_mul] at he
  norm_num at he
  omega

set_option maxRecDepth 20000 in
private theorem seed_residual :
    |diff residual 12| ≤ (12:ℤ)*10000 ∧ |residual 12| ≤ (12:ℤ)*10000 := by
  decide +kernel

theorem residual_diff_le {n : ℕ} (hn : 12 ≤ n) :
    |diff residual n| ≤ (n : ℤ)*(10000 + 84*(Nat.log 2 n : ℤ)) := by
  apply accumulate_simple hn
  · have := seed_residual.1; omega
  intro i hi h
  have := second_residual hi
  have := Nat.log_mono_right (b:=2) h
  unfold second at *
  omega

theorem coupled_estimate {n : ℕ} (hn : 12 ≤ n) :
    |48*countAt 4 n + 72*countAt 2 n - (n : ℤ)^4 + 24*(n : ℤ)^3| ≤
      (n : ℤ)^2*(10000 + 84*(Nat.log 2 n : ℤ)) := by
  rw [show 48*countAt 4 n + 72*countAt 2 n - (n : ℤ)^4 + 24*(n : ℤ)^3 =
        residual n by unfold residual coupled; ring, sq,mul_assoc]
  apply accumulate_simple hn
  · refine seed_residual.2.trans ?_
    have : 1 ≤ (n : ℤ) := by omega
    nlinarith [show (0:ℤ) ≤ (n : ℤ)*(Nat.log 2 n : ℤ) by positivity]
  intro i hi h
  refine (residual_diff_le hi).trans ?_
  gcongr

theorem two_difference {n : ℕ} (hn : 12 ≤ n) :
    |diff (countAt 2) n| ≤ (n : ℤ)^2*(10+(Nat.log 2 n : ℤ)) := by
  have base : |diff (countAt 2) 12| ≤ 120 ∧ |second (countAt 2) 12| ≤ 120 := by
    decide +kernel
  rw [sq,mul_assoc]
  apply accumulate_simple hn
  · have := base.1
    nlinarith [show (0:ℤ) ≤ (n : ℤ)*(Nat.log 2 n : ℤ) by positivity]
  intro i hi h
  apply le_trans _ (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h)
    (show (0:ℤ) ≤ 10+(Nat.log 2 n : ℤ) by positivity))
  apply accumulate_simple hi
  · have := base.2
    unfold second at *
    omega
  intro j hj h'
  have h₃ := two_third_le hj
  have := Nat.log_mono_right (b:=2) (le_trans h' h)
  unfold third at h₃
  omega

def oscillation (n k : ℕ) : ℤ :=
  7*((k : ℤ)-1)*n^3 - 42*(n : ℤ)^2*2^k + 28*(n : ℤ)*(2^k)^2 - 8*(2^k : ℤ)^3

theorem oscillation_step (n k : ℕ) :
    oscillation n (k+1) = oscillation n k + 7*((n : ℤ) - 2^(k+1))^3 := by
  unfold oscillation
  push_cast
  rw [pow_succ]
  ring

theorem cubic_sum {K : ℕ} (hK : 1 ≤ K) (n : ℕ) :
    oscillation n K = oscillation n 1 + ∑ k ∈ Icc 2 K, 7*((n : ℤ) - 2^k)^3 := by
  induction hK with
  | refl => simp
  | @step K hK ih =>
    change 1 ≤ K at hK
    have he : Icc 2 (K+1) = insert (K+1) (Icc 2 K) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    rw [oscillation_step,he,sum_insert (by simp),ih]
    omega

theorem cube_estimate {n k : ℕ} (h : 2^k ≤ n) :
    |42 * impulse (birth k) n - 7*((n : ℤ)-2^k)^3| ≤
      21*(k+4 : ℤ)*(n : ℤ)^2 := by
  let m := n+1-birth k
  let x : ℤ := (n : ℤ)-2^k
  have hu : 0 ≤ x ∧ x ≤ (n : ℤ) := by
    have : (0:ℤ) ≤ 2^k := by positivity
    unfold x
    have he : ((2^k : ℕ) : ℤ) = 2^k := by push_cast; rfl
    omega
  have hl : ↑(m-2) ≤ x ∧ x - ↑(m-2) ≤ (k : ℤ)+4 ∧ (m : ℤ) ≤ x := by
    unfold x m birth
    have he : ((2^k : ℕ) : ℤ) = 2^k := by push_cast; rfl
    omega
  have hp : 42 * impulse (birth k) n = 7 * (↑(m-2) : ℤ) * (↑(m-1) : ℤ) * (m : ℤ) := by
    have he := congrArg (fun y : ℕ => (y : ℤ))
      (Nat.descFactorial_eq_factorial_mul_choose m 3)
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero, Nat.sub_zero,
      Nat.mul_one, show Nat.factorial 3 = 6 by rfl] at he
    change 42 * (m.choose 3 : ℤ) = _
    push_cast at he
    linarith
  rw [hp]
  change |7 * (↑(m-2) : ℤ) * (↑(m-1) : ℤ) * (m : ℤ) - 7*x^3| ≤ _
  have hx := hu.1
  have h₁ : 7 * (↑(m-2) : ℤ) * (↑(m-1) : ℤ) * (m : ℤ) ≤ 7*x^3 := by
    rw [show 7*x^3 = 7*x*x*x by ring]
    gcongr <;> omega
  have h₂ : 7 * (↑(m-2) : ℤ)^3 ≤ 7 * (↑(m-2) : ℤ) * (↑(m-1) : ℤ) * (m : ℤ) := by
    rw [show 7 * (↑(m-2) : ℤ)^3 = 7 * (↑(m-2) : ℤ) * ↑(m-2) * ↑(m-2) by ring]
    gcongr <;> omega
  rw [abs_sub_comm,abs_of_nonneg (by omega)]
  let z := (↑(m-2) : ℤ)
  have hz : 0 ≤ z := by unfold z; positivity
  have h₃ : z ≤ n := le_trans hl.1 hu.2
  have h₄ : 0 ≤ x-z := sub_nonneg.mpr hl.1
  calc
    _ ≤ 7*x^3 - 7*z^3 := by unfold z; omega
    _ = 7*(x-z)*(x^2 + x*z + z^2) := by ring
    _ ≤ 7*((k:ℤ)+4)*((n:ℤ)^2+(n:ℤ)*n+(n:ℤ)^2) := by
      have hxn := hu.2
      have hdz : x-z ≤ (k:ℤ)+4 := hl.2.1
      gcongr
    _ = _ := by ring

theorem dyadic_approx {n : ℕ} (hn : 12 ≤ n) :
    |42*countAt 2 n - oscillation n (Nat.log 2 n)| ≤
      500*((Nat.log 2 n : ℤ)+1)^2*(n : ℤ)^2 := by
  let K := Nat.log 2 n
  have hk : 2 ≤ K := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hK : n < birth (K+1) := by
    have hx : n < 2^(K+1) := Nat.lt_pow_succ_log_self (by decide) _
    unfold birth
    omega
  have hb : |42*poly2 n - oscillation n 1| ≤ 300*(n : ℤ)^2 := by
    have hc : ((n-3).choose 2 : ℤ) ≤ (n : ℤ)^2 := by
      exact_mod_cast (Nat.choose_le_pow (n-3) 2).trans
        (Nat.pow_le_pow_left (by omega : n-3 ≤ n) _)
    simp only [poly2,oscillation,Int.natCast_one,abs_le]
    constructor <;> nlinarith [show (0:ℤ) ≤ ((n-3).choose 2 : ℤ) by positivity,
      show (↑(n-3) : ℤ) = (n : ℤ)-3 by omega]
  rw [two_exact (by omega) hK,twos,cubic_sum (show 1 ≤ K by omega),mul_add,Finset.mul_sum,
    add_sub_add_comm,←sum_sub_distrib]
  refine (abs_add_le _ _).trans ((add_le_add hb (abs_sum_le_sum_abs _ _)).trans ?_)
  have hs : ∑ k ∈ Icc 2 K, |42 * impulse (birth k) n - 7*((n : ℤ)-2^k)^3| ≤
      ∑ _k ∈ Icc 2 K, 21*((K:ℤ)+4)*(n : ℤ)^2 := by
    refine sum_le_sum fun k h => (cube_estimate ?_).trans ?_
    · exact (Nat.pow_le_pow_right (by decide : 0 < 2) (mem_Icc.mp h).2).trans
        (Nat.pow_log_le_self _ (by omega))
    · have := (mem_Icc.mp h).2
      gcongr
  refine (add_le_add_right hs _).trans ?_
  rw [sum_const,Nat.card_Icc,nsmul_eq_mul,←mul_assoc,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  change 300 + (↑(K+1-2) : ℤ) * (21*(K+4 : ℤ)) ≤ 500*((K:ℤ)+1)^2
  have : (↑(K+1-2) : ℤ) = (K:ℤ)-1 := by omega
  rw [this]
  nlinarith

/-- An estimate for the increment, used at the join inside an arbitrary prefix. -/
theorem four_increment {n : ℕ} (hn : 12 ≤ n) :
    |12*diff (countAt 4) n - (n : ℤ)^3| ≤
      (n : ℤ)^2*(3000 + 50*(Nat.log 2 n : ℤ)) := by
  have h₁ := residual_diff_le hn
  have h₂ := two_difference hn
  have h : diff residual n =
      4*(12*diff (countAt 4) n - (n : ℤ)^3) + 72*diff (countAt 2) n +
      66*(n : ℤ)^2 + 68*(n : ℤ) + 23 := by
    simp only [diff,residual,coupled]
    push_cast
    ring
  rw [h,abs_le] at h₁
  have hx : (n : ℤ)*(10000 + 84*(Nat.log 2 n : ℤ)) ≤
      (n : ℤ)^2*(10000 + 84*(Nat.log 2 n : ℤ)) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  rw [abs_le] at h₂ ⊢
  have hp : 0 ≤ (n : ℤ)^2*(Nat.log 2 n : ℤ) := by positivity
  constructor <;> nlinarith [h₁.1,h₁.2,h₂.1,h₂.2]

set_option maxRecDepth 15000 in
private theorem small_even : ∀ i ∈ [2,4], |countAt i 12| ≤ 1200 ∧
    |diff (countAt i) 12| ≤ 1200 ∧ |second (countAt i) 12| ≤ 1200 ∧
    |third (countAt i) 12| ≤ 1200 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro i hi
  rcases hi with rfl|rfl <;> decide +kernel

theorem fourth_even_le {n i : ℕ} (hn : 3 ≤ n) (hi : i ∈ [2,4]) :
    |fourth (countAt i) n| ≤ 2 := by
  simp at hi
  rcases hi with rfl|rfl
  · rw [(even_differences n hn).1]
    unfold hit; split <;> decide
  · rw [(even_differences n hn).2]
    unfold hit; split_ifs <;> decide

theorem accumulate_pow {f : ℕ → ℤ} {d : ℕ} (hb : |f 12| ≤ 1200)
    (h : ∀ n, 12 ≤ n → |diff f n| ≤ 100*(n:ℤ)^d)
    (n : ℕ) (hn : 12 ≤ n) : |f n| ≤ 100*(n : ℤ)^(d+1) := by
  rw [pow_succ,←mul_assoc,mul_comm]
  apply accumulate_simple hn
  · refine hb.trans ?_
    have hp : 1 ≤ (n : ℤ)^d := one_le_pow₀ (by omega)
    omega
  intro i hi hl
  refine (h i hi).trans ?_
  gcongr

theorem even_le {i : ℕ} (hi : i ∈ [2,4]) :
    ∀ n, 12 ≤ n → |countAt i n| ≤ 100*(n : ℤ)^4 := by
  obtain ⟨a,b,c,d⟩ := small_even i hi
  refine accumulate_pow a (d:=3) (accumulate_pow b (d:=2)
    (accumulate_pow c (d:=1) (accumulate_pow d (d:=0) ?_)))
  intro n hn
  rw [pow_zero,mul_one]
  exact (fourth_even_le (n:=n) (by omega) hi).trans
    (by decide : (2:ℤ) ≤ 100)

theorem choose_size {n k i d : ℕ} (hn : 1 ≤ n) (hi : i ≤ n) (hk : k ≤ d) :
    (i.choose k : ℤ) ≤ (n : ℤ)^d := by
  exact_mod_cast (Nat.choose_le_pow i k).trans
    ((Nat.pow_le_pow_left hi _).trans (Nat.pow_le_pow_right hn hk))

theorem poly_size {n : ℕ} (hn : 12 ≤ n) :
    |polyL n| ≤ 150*(n : ℤ)^4 ∧ |poly5 n| ≤ 12*(n : ℤ)^5 := by
  have hL : ∀ i, i ≤ 4 → ((n-12).choose i : ℤ) ≤ (n : ℤ)^4 :=
    fun _ h => choose_size (by omega) (by omega) h
  have hF : ∀ i, i ≤ 5 → ((n-8).choose i : ℤ) ≤ (n : ℤ)^5 :=
    fun _ h => choose_size (by omega) (by omega) h
  have h₄ : 1 ≤ (n : ℤ)^4 := one_le_pow₀ (by omega)
  have h₅ : 1 ≤ (n : ℤ)^5 := one_le_pow₀ (by omega)
  constructor
  · have := hL 1 (by decide); have := hL 2 (by decide)
    have := hL 3 (by decide); have := hL 4 (by decide)
    simp only [polyL,abs_le]
    omega
  · have := hF 1 (by decide); have := hF 2 (by decide)
    have := hF 3 (by decide); have := hF 5 (by decide)
    simp only [poly5,abs_le]
    omega

theorem nearby_even {n : ℕ} (hn : 14 ≤ n) {i : ℕ} (hi : i ∈ [2,4])
    (j : ℕ) (h : n-2 ≤ j) (h' : j ≤ n+2) :
    |countAt i j| ≤ 1600*(n : ℤ)^4 := by
  refine (even_le hi j (by omega)).trans ?_
  have he : (j:ℤ) ≤ 2*n := by omega
  rw [show 1600*(n : ℤ)^4 = 100*(2*(n : ℤ))^4 by ring]
  gcongr

theorem length_error {n : ℕ} (hn : 14 ≤ n) :
    |(L n : ℤ) - 2*(tailLength n 0 : ℤ)| ≤ 25000*(n : ℤ)^4 := by
  rw [length_exact _ (by omega),add_sub_cancel_left]
  have h := (poly_size (n:=n) (by omega)).1
  have h₂ := nearby_even hn (i:=2) (by simp)
  have h₄ := nearby_even hn (i:=4) (by simp)
  have := h₂ (n-2) (by omega) (by omega)
  have := h₂ (n-1) (by omega) (by omega)
  have := h₂ n (by omega) (by omega)
  have := h₂ (n+1) (by omega) (by omega)
  have := h₂ (n+2) (by omega) (by omega)
  have := h₄ (n+1) (by omega) (by omega)
  have := h₄ (n-1) (by omega) (by omega)
  unfold errL
  simp only [abs_le] at *
  omega

theorem five_error {n : ℕ} (hn : 14 ≤ n) :
    |countAt 5 n - main5 n| ≤ 1700*(n : ℤ)^5 := by
  rw [five_exact _ (by omega)]
  have h₁ := (poly_size (n:=n) (by omega)).2
  have h₂ := nearby_even hn (i:=4) (by simp) (n+1) (by omega) (by omega)
  have h₃ := two_third_le (n:=n-1) (by omega)
  have := Nat.log_le_self 2 (n-1)
  have : (n : ℤ) ≤ (n : ℤ)^5 := by
    exact le_self_pow₀ (by omega) (by decide)
  have : (n : ℤ)^4 ≤ (n : ℤ)^5 := pow_le_pow_right₀ (by omega) (by decide)
  simp only [abs_le] at *
  omega

end RunAppend
