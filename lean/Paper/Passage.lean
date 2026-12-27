module

public import Paper.Gold

@[expose] public section

/-! First passage across two sides of a rectangle in the stack.
A left descent decreases n, a right descent also increases j.
The functions below solve the two boundary problems by Pascal addition. -/
open Real Finset
open scoped goldenRatio
noncomputable section
namespace RunAppend

def belowCut (b u j : ℕ) := if j < u then lower b (u-(j+1)) else 0
def west (v l n j : ℕ) := belowCut (n-v) l j
def south (u w n j : ℕ) := if w ≤ n then 1-belowCut (n-w) u j else 0
def rim (k : ℕ) := 2^k+1
def edgeCut (k t : ℕ) := 2^k+4-t
def fringe (k : ℕ) := 2^k/2+2

def passage (k t n j : ℕ) := 2/√5 *
  (τ * west (birth k) (edgeCut k t) n j +
   φ * south (rim k) (rim k+k+t) n j)
def outerPath (k n j : ℕ) :=
  west (birth k) (fringe k) n j + south (rim k) (birth (k+1)) n j

theorem belowCut_zero (u j : ℕ) : belowCut 0 u j = if j < u then 1 else 0 := by
  unfold belowCut
  split
  · exact le_antisymm (lower_le _ _) ((lower_full 0).symm.le.trans (lower_mono _ (Nat.zero_le _)))
  · rfl

theorem belowCut_step (b u j : ℕ) :
    belowCut (b+1) u j = ρ*belowCut b u j + q*belowCut b u (j+1) := by
  by_cases h : j < u
  · by_cases he : j+1 < u
    · rw [belowCut,belowCut,belowCut,ite_eq_left h,ite_eq_left h,ite_eq_left he,lower_step]
      have hh : lower b (u-(j+1)) = lower b (u-(j+1+1)) + mass b (u-(j+1)) := by
        rw [lower,lower,sum_range_succ,show u-(j+1+1)+1=u-(j+1) by omega]
      linear_combination lower b (u-(j+1)) * rho_q.symm + q*hh
    · rw [belowCut,belowCut,belowCut,ite_eq_left h,ite_eq_left h,ite_eq_right he,
        show u-(j+1)=0 by omega]
      simp [lower,mass_base,pow_succ']
  · simp [belowCut,h,show ¬j+1<u by omega]

theorem west_step {n v : ℕ} (hn : v ≤ n) (l j : ℕ) :
    west v l (n+1) j = ρ*west v l n j + q*west v l n (j+1) := by
  rw [west,show n+1-v=n-v+1 by omega,belowCut_step]; rfl

theorem south_step {j u : ℕ} (hj : j < u) (n w : ℕ) :
    south u w (n+1) j = ρ*south u w n j + q*south u w n (j+1) := by
  rcases lt_trichotomy (n+1) w with h|h|h
  · simp [south,not_le.mpr h,show ¬w ≤ n by omega]
  · simp [south,h,show ¬w ≤ n by omega,belowCut_zero,hj]
  · have he : w ≤ n := by omega
    rw [south,south,south,ite_eq_left h.le,ite_eq_left he,ite_eq_left he,
      show n+1-w=n-w+1 by omega,belowCut_step]
    linarith [rho_q]

theorem west_range (v l n j : ℕ) : 0 ≤ west v l n j ∧ west v l n j ≤ 1 := by
  unfold west belowCut
  split
  · exact ⟨lower_nn _ _,lower_le _ _⟩
  · simp

theorem south_range (u w n j : ℕ) : 0 ≤ south u w n j ∧ south u w n j ≤ 1 := by
  unfold south belowCut
  split_ifs <;> first | exact ⟨sub_nonneg.mpr (lower_le _ _),sub_le_self _ (lower_nn _ _)⟩ | simp

theorem passage_step {n k j : ℕ} (hn : birth k ≤ n) (hj : j < rim k) (t : ℕ) :
    passage k t (n+1) j = ρ*passage k t n j + q*passage k t n (j+1) := by
  unfold passage
  rw [west_step hn,south_step hj]
  ring

theorem outerPath_step {n k j : ℕ} (hn : birth k ≤ n) (hj : j < rim k) :
    outerPath k (n+1) j = ρ*outerPath k n j + q*outerPath k n (j+1) := by
  unfold outerPath
  rw [west_step hn,south_step hj]
  ring

theorem outerPath_nn (k n j : ℕ) : 0 ≤ outerPath k n j :=
  add_nonneg (west_range _ _ _ _).1 (south_range _ _ _ _).1

theorem passage_nn (k t n j : ℕ) : 0 ≤ passage k t n j :=
  mul_nonneg (by positivity) (add_nonneg
    (mul_nonneg (zero_le_one.trans (by linarith [tau_bounds.1])) (west_range _ _ _ _).1)
    (mul_nonneg goldenRatio_pos.le (south_range _ _ _ _).1))

theorem west_edge {k t j : ℕ} (ht : 3 ≤ t) (hl : j+k+t ≤ birth k) :
    passage k t (birth k) j = 2/√5*τ := by
  have hh : j < edgeCut k t := by unfold edgeCut; unfold birth at hl; omega
  have he : ¬rim k+k+t ≤ birth k := by unfold rim birth; omega
  simp [passage,west,belowCut_zero,hh,south,he]

theorem west_bound {k t : ℕ} (ht : 3 ≤ t) (j : ℕ) :
    passage k t (birth k) j ≤ 2/√5*τ := by
  have he : ¬rim k+k+t ≤ birth k := by unfold rim birth; omega
  simp only [passage,south,ite_eq_right he,mul_zero,add_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_of_le_one_right (by unfold τ; positivity) (west_range _ _ _ _).2

theorem south_edge {k t n : ℕ} (ht : 3 ≤ t) (hn : rim k+k+t ≤ n) :
    passage k t n (rim k) = 2/√5*φ := by
  have he : ¬rim k < edgeCut k t := by unfold edgeCut rim; have := Nat.zero_le (2^k); omega
  simp [passage,west,belowCut,he,south,hn]

theorem south_bound {k t : ℕ} (ht : 3 ≤ t) (n : ℕ) :
    passage k t n (rim k) ≤ 2/√5*φ := by
  have hh : west (birth k) (edgeCut k t) n (rim k) = 0 := by
    rw [west,belowCut,ite_eq_right (by unfold rim edgeCut; have := Nat.zero_le (2^k); omega)]
  rw [passage,hh,mul_zero,zero_add]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right goldenRatio_pos.le (south_range _ _ _ _).2) (by positivity)

theorem passage_zero {k t n j : ℕ} (hn : birth k < n) (hj : j < rim k)
    (hd : n ≤ j+k+t+1) : passage k (t+2) n j = 0 := by
  have he : ¬j < edgeCut k (t+2) := by unfold edgeCut; unfold birth at hn; omega
  have hh : ¬rim k+k+(t+2) ≤ n := by omega
  simp [passage,west,belowCut,he,south,hh]

theorem outer_west {j k : ℕ} (hj : j < fringe k) : 1 ≤ outerPath k (birth k) j := by
  rw [outerPath,west,Nat.sub_self,belowCut_zero,ite_eq_left hj]
  exact le_add_of_nonneg_right (south_range _ _ _ _).1

theorem outer_south {n k : ℕ} (hn : birth (k+1) ≤ n) : 1 ≤ outerPath k n (rim k) := by
  simp only [outerPath,south,ite_eq_left hn,belowCut,lt_self_iff_false,ite_false,sub_zero]
  exact le_add_of_nonneg_left (west_range _ _ _ _).1

end RunAppend
