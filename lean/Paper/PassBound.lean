module

public import Paper.RimSize

@[expose] public section

/-! Comparison for a cut of the backward tree. The two boundary
probabilities propagate exactly. The error only pays once per level,
since r+q=1. -/
open Real
open scoped goldenRatio
noncomputable section
namespace RunAppend

structure Strip (k t n j : ℕ) : Prop where
  scale : 8 ≤ k
  width : 8 ≤ t
  time : birth k ≤ n
  cap : n ≤ 6*2^k
  level : j ≤ rim k
  dist : j+k+t ≤ n

def toll (k t s n j : ℕ) :=
  2000*s*((n:ℝ)+1)*ρ^t + 1000*φ^k*outerPath k n j

theorem toll_nn (k t s n j : ℕ) : 0 ≤ toll k t s n j := by
  have := rho_pos
  have := goldenRatio_pos
  have := outerPath_nn k n j
  unfold toll; positivity

theorem toll_step {k t s n j : ℕ} (hn : birth k ≤ n) (hj : j < rim k) :
    toll k t s (n+1) j = ρ*toll k t s n j + q*toll k t s n (j+1) + 2000*s*ρ^t := by
  unfold toll
  rw [outerPath_step hn hj,Nat.cast_succ]
  linear_combination -2000*(s:ℝ)*((n:ℝ)+1)*ρ^t*rho_q

namespace Strip
variable {k t n j : ℕ} (h : Strip k t n j)
include h

theorem large : 12 ≤ n :=
  (le_trans (by decide : 12 ≤ 14) (birth_le k (by have := h.scale; omega))).trans h.time

theorem retained : j ≤ height n :=
  height_reached h.scale h.time h.cap (by have := h.dist; have := h.width; omega)

theorem cost (s : ℕ) : 2000*s*((n:ℝ)+1)*discount k n j ≤ toll k t s n j := by
  have := outerPath_nn k n j
  have := goldenRatio_pos
  exact (mul_le_mul_of_nonneg_left (discount_cap h.dist) (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))

omit h in
theorem outer (s : ℕ) (ho : 1 ≤ outerPath k n j) : 1000*φ^k ≤ toll k t s n j := by
  have := rho_pos
  have := goldenRatio_pos
  exact (le_mul_of_one_le_right (by positivity) ho).trans (le_add_of_nonneg_left (by positivity))

theorem left {a : ℕ} (ha : n=a+1) (hv : birth k < n) (hd : j+k+t+1 < n) :
    Strip k t a j := by
  obtain ⟨_,_,_,_,_,_⟩ := h
  constructor <;> omega

theorem right {a : ℕ} (ha : n=a+1) (hv : birth k < n) (hu : j < rim k) (hd : j+k+t+1 < n) :
    Strip k t a (j+1) := by
  obtain ⟨_,_,_,_,_,_⟩ := h
  constructor <;> omega

end Strip

def Harmonic (k : ℕ) (G : ℕ → ℕ → ℝ) : Prop :=
  ∀ n j, birth k ≤ n → j < rim k → G (n+1) j = ρ*G n j + q*G n (j+1)

def UpperJoin (s : ℕ) (f : Word → ℝ) : Prop :=
  ∀ x y v, Fuses x y v → f v ≤ f x+f y+2000*s

theorem strip_compare {k t s : ℕ} {G : ℕ → ℕ → ℝ} {f : Word → ℝ}
    (hg : Harmonic k G) (hf : UpperJoin s f)
    (he : ∀ n j, Strip k t n j → (n=birth k ∨ j=rim k) →
      G n j + discount k n j*f (layer n j) ≤ toll k t s n j)
    (hd : ∀ n j, Strip k t n j → birth k < n → j < rim k → n ≤ j+k+t+1 →
      G n j + discount k n j*f (layer n j) ≤ 0)
    {n j : ℕ} (h : Strip k t n j) :
    G n j + discount k n j*f (layer n j) ≤ toll k t s n j := by
  induction n using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    rcases h.time.eq_or_lt with hv|hv
    · exact he _ _ h (.inl hv.symm)
    rcases h.level.eq_or_lt with hu|hu
    · exact he _ _ h (.inr hu)
    rcases le_or_gt n (j+k+t+1) with hl|hl
    · exact (hd _ _ h hv hu hl).trans (toll_nn _ _ _ _ _)
    cases n with
    | zero => omega
    | succ a =>
      have ha := h.left rfl hv hl
      have hb := h.right rfl hv hu hl
      have hj : j < a := by omega
      obtain ⟨h₁,h₂⟩ := discount_step hj k
      have h₃ := mul_le_mul_of_nonneg_left (ih a (by omega) ha) rho_pos.le
      have h₄ := mul_le_mul_of_nonneg_left (ih a (by omega) hb) q_pos.le
      rw [mul_add,←mul_assoc ρ (discount _ _ _),←h₁] at h₃
      rw [mul_add,←mul_assoc q (discount _ _ _),←h₂] at h₄
      have hh := mul_le_mul_of_nonneg_left (hf _ _ _ (layer_fuses ha.large hb.retained))
        (discount_pos k (a+1) j).le
      have hr := mul_le_mul_of_nonneg_left (discount_cap h.dist)
        (show (0:ℝ) ≤ 2000*s by positivity)
      rw [hg a j ha.time hu,toll_step ha.time hu]
      linarith

end RunAppend
