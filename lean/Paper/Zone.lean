module

public import Paper.Width

@[expose] public section

/-! At the central aspect ratio the irrelevant exits are exponentially rare. -/
open Real Filter Topology Set
open scoped goldenRatio
noncomputable section
namespace RunAppend

structure Centered (n k : ℕ → ℕ) : Prop extends Aligned n k where
  aspect : Tendsto (fun i => phaseX (n i) (k i)) atTop (𝓝 c)

structure InZone (k a j : ℕ) : Prop where
  scale : 8 ≤ k
  lo : 34*2^k ≤ 10*a
  hi : 10*a ≤ 38*2^k
  row : 10*j ≤ 2^k

theorem Centered.zone {n k : ℕ → ℕ} (g : Centered n k) (h j : ℕ) :
    ∀ᶠ i in atTop, InZone (k i) (n i-h) j := by
  have hx := phase_rewind g.gen g.top g.aspect h
  filter_upwards [g.top.eventually (eventually_ge_atTop (10*j+8)),hx.eventually
    (Ioo_mem_nhds (show 3.4 < c by linarith [c_bounds.1])
      (show c < 3.8 by linarith [c_bounds.2]))] with i hi ht
  rw [phaseX,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)] at ht
  have hu := small_k (show 8 ≤ k i by omega)
  refine ⟨by omega,?_,?_,by omega⟩
  · exact_mod_cast (by linarith : 34*(2:ℝ)^(k i) ≤ 10*((n i-h:ℕ):ℝ))
  · exact_mod_cast (by linarith : 10*((n i-h:ℕ):ℝ) ≤ 38*(2:ℝ)^(k i))

namespace InZone
variable {k a j t : ℕ} (g : InZone k a j)
include g

theorem strip (ht : 8 ≤ t) (hu : t ≤ 2^k/2) : Strip k t a j := by
  obtain ⟨hk,hl,hh,hj⟩ := g
  have := small_k hk
  exact ⟨hk,ht,by unfold birth; omega,by omega,by unfold rim; omega,by omega⟩

theorem outer :
    outerPath k a j ≤ 2*(0.97:ℝ)^(2^(k-1):ℕ) := by
  obtain ⟨hk,hl,hh,hj⟩ := g
  have := small_k hk
  have h₂ : 2^(k-1)*2 = (2:ℕ)^k := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  have h₃ : 2^(k+1) = (2:ℕ)^k*2 := pow_succ _ _
  unfold outerPath west south belowCut rim fringe birth
  rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left (by omega),two_mul]
  apply add_le_add
  · refine (lower_early (by omega)).trans ?_
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · refine (upper_late (by omega)).trans ?_
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem toll_bound {s : ℕ} (ht : (s:ℝ)*ρ^t ≤ ρ^(2*k)) :
    toll k t s a j ≤ 10000*(2*q)^k +
    4000*((2^(k-1):ℕ):ℝ) * 0.97^(2^(k-1):ℕ) := by
  have he : (a:ℝ)+1 ≤ 5*(2:ℝ)^k := by
    have hh := g.hi
    have := small_k g.scale
    exact_mod_cast (by omega : a+1 ≤ 5*2^k)
  have hp : φ^k ≤ 2*((2^(k-1):ℕ):ℝ) := by
    push_cast
    rw [←pow_succ',Nat.sub_add_cancel (by have := g.scale; omega)]
    exact pow_le_pow_left₀ goldenRatio_pos.le (by linarith [phi_bounds.2]) _
  apply add_le_add
  · have hm := mul_le_mul he ht (mul_nonneg (Nat.cast_nonneg _) (pow_pos rho_pos _).le)
      (by positivity)
    rw [pow_mul] at hm
    rw [mul_pow,q]
    linarith
  · have hh := mul_le_mul hp g.outer (outerPath_nn _ _ _) (by positivity)
    linarith

end InZone

variable {n k t s : ℕ → ℕ}

theorem Centered.toll_limit (g : Centered n k) (h j : ℕ)
    (he : ∀ᶠ i in atTop, (s i:ℝ)*ρ^(t i) ≤ ρ^(2*k i)) :
    Tendsto (fun i => toll (k i) (t i) (s i) (n i-h) j) atTop (𝓝 0) := by
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ 2*q by linarith [q_bounds.1]) (by linarith [q_bounds.2])).comp g.top
  have hu := (tendsto_pow_const_mul_const_pow_of_lt_one 1
    (show (0:ℝ) ≤ 0.97 by norm_num) (by norm_num)).comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)).comp (top_rewind g.top 1))
  have hh := (hl.const_mul 10000).add (hu.const_mul 4000)
  simp only [Function.comp_apply,pow_one,mul_zero,zero_add] at hh
  refine approach_zero ?_ hh
  filter_upwards [g.zone h j,he] with i hi ht
  rw [abs_of_nonneg (toll_nn _ _ _ _ _)]
  simpa only [mul_assoc] using hi.toll_bound ht

theorem Centered.strip (g : Centered n k) (h j : ℕ) {z : ℝ}
    (hl : ∀ᶠ i in atTop, 8 ≤ t i)
    (ht : Tendsto (fun i => (t i:ℝ)/rootM (k i)) atTop (𝓝 z)) :
    ∀ᶠ i in atTop, Strip (k i) (t i) (n i-h) j := by
  filter_upwards [g.zone h j,hl,cut_small g.top ht] with i hi hu he
  exact hi.strip hu he

end RunAppend
