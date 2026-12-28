module

public import Paper.Gold

@[expose] public section

noncomputable section Passage

/-! First passage across two sides of a rectangle in the stack.
A left descent decreases n, a right descent also increases j.
The functions below solve the two boundary problems by Pascal addition. -/
open Real Finset
open scoped goldenRatio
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

end Passage

noncomputable section Rim

/-! The two sides of a birth rectangle have simple Fibonacci lengths.
Fives are compulsory strictly inside, apart from the first few rows. -/
open Real Finset
open scoped goldenRatio
namespace RunAppend

def discount (k n j : ℕ) := φ^k*ρ^(n-j)

theorem discount_pos (k n j : ℕ) : 0 < discount k n j :=
  mul_pos (pow_pos goldenRatio_pos _) (pow_pos rho_pos _)

theorem discount_eq {k n j : ℕ} (hn : j+k ≤ n) :
    discount k n j = ρ^(n-j-k) := by
  rw [discount,show n-j=n-j-k+k by omega,pow_add,mul_left_comm, mul_comm (φ^k),cancel_rho,mul_one,Nat.add_sub_cancel]

theorem discount_cap {k t n j : ℕ} (hn : j+k+t ≤ n) :
    discount k n j ≤ ρ^t := by
  rw [discount_eq (by omega)]
  exact pow_le_pow_of_le_one rho_pos.le rho_lt.le (by omega)

theorem discount_step {j n : ℕ} (hj : j < n) (k : ℕ) :
    discount k (n+1) j = ρ * discount k n j ∧
    discount k (n+1) j = q * discount k n (j+1) := by
  unfold discount q
  rw [show n+1-j=n-j+1 by omega,pow_succ,
    show n-j=n-(j+1)+1 by omega,pow_succ]
  constructor <;> ring

theorem discount_fib {k n j : ℕ} (hn : j+k ≤ n) (d : ℕ) :
    discount k n j*φ^(n-j-k+d)=φ^d := by
  rw [discount_eq hn,pow_add,←mul_assoc,cancel_rho,one_mul]

theorem epoch_between {n k : ℕ} (hk : 3 ≤ k) (hl : birth k ≤ n) (hu : n < birth (k+1)) :
    epoch n = k := by
  have he := clock (n:=n) (by have := birth_le k hk; omega)
  rcases lt_trichotomy (epoch n) k with h|h|h
  · have := birth_mono (show epoch n+1 ≤ k by omega)
    omega
  · exact h
  · have := birth_mono (show k+1 ≤ epoch n by omega)
    omega

theorem epoch_mem {k n : ℕ} (hk : 3 ≤ k) (hn : birth k ≤ n) : k ∈ levels n := by
  have hh := clock (n:=n) (by have := birth_le k hk; omega)
  refine mem_Icc.mpr ⟨hk,?_⟩
  by_contra h
  have := birth_mono (by omega : epoch n+1 ≤ k)
  omega

theorem J_one_scale {n k j : ℕ} (hk : 3 ≤ k) (hl : birth k ≤ n)
    (hu : n < birth (k+1)) (hj : fringe k ≤ j) :
    J n j = parts (n-birth k) (2^k+2-j) := by
  rw [J_eq,sum_eq_single_of_mem k (epoch_mem hk hl)]
  · rfl
  intro i hi hn
  have he := (mem_Icc.mp hi).2
  rw [epoch_between hk hl hu] at he
  have hf : 2*2^i ≤ 2^k := by
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [chunk,Nat.sub_eq_zero_of_le (by unfold fringe at hj; omega : 2^i+2 ≤ j)]
  simp [parts]

theorem J_west {k j : ℕ} (hk : 3 ≤ k) (hj : fringe k ≤ j) :
    J (birth k) j = if j < 2^k+2 then 1 else 0 := by
  rw [J_one_scale hk le_rfl (birth_strict (Nat.lt_succ_self k)) hj,Nat.sub_self,parts_zero]
  split_ifs <;> omega

theorem J_south {n k : ℕ} (hk : 3 ≤ k) (hl : birth k ≤ n)
    (hu : n < birth (k+1)) : J n (rim k) = 1 ∧ J n (rim k+1) = 0 := by
  have hp := Nat.one_le_two_pow (n:=k)
  have he : fringe k ≤ rim k := by unfold fringe rim; omega
  rw [J_one_scale hk hl hu he,J_one_scale hk hl hu (he.trans (Nat.le_succ _)),
    show 2^k+2-rim k=1 by unfold rim; omega,
    show 2^k+2-(rim k+1)=0 by unfold rim; omega]
  simp [parts]

theorem J_interior {n k j : ℕ} (hk : 3 ≤ k) (hn : birth k < n) (hj : j < rim k) :
    2 ≤ J n j := by
  rw [J_eq]
  refine le_trans ?_ (single_le_sum (f:=chunk n j) (fun _ _ => Nat.zero_le _)
    (epoch_mem hk hn.le))
  refine le_trans ?_ (parts_mono _ (by unfold rim at hj; omega : 2 ≤ 2^k+2-j))
  simp [parts,sum_range_succ]
  omega

theorem interior_five {n k j : ℕ} (hk : 3 ≤ k) (hn : birth k < n) (hj : j < rim k)
    (hd : j ≤ height n) (hj' : 6 ≤ j) : 5 ∈ layer n j := by
  have h := (fives_high (by have := birth_le k hk; omega : 12 ≤ n) hj' hd).2
  have := J_interior hk hn hj
  apply List.count_pos_iff.mp; omega

theorem spine_epoch {n k : ℕ} (hn : 12 ≤ n) (he : epoch n = k) :
    spine n = n-k := by
  have := spine_le hn
  unfold epoch at he; omega

theorem west_fib {k j : ℕ} (hk : 3 ≤ k) (hj : fringe k ≤ j) (hu : j ≤ rim k) :
    tailLength (birth k) j + 1 = Nat.fib (birth k-j-k+2) := by
  have hn := birth_le k hk
  have he := epoch_between hk le_rfl (birth_strict (Nat.lt_succ_self k))
  have hw : weight (birth k) j + 1 = Nat.fib (2^k+2-j+1) := by
    have ha : 2^k+2-j ≤ birth k+1 := by unfold birth; have := Nat.zero_le (2^k); omega
    rw [weight,←sum_range_add_sum_Ico _ ha]
    have h₁ : (∑ i ∈ range (2^k+2-j), Nat.fib i*J (birth k) (j+i)) =
        ∑ i ∈ range (2^k+2-j), Nat.fib i := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [J_west hk (by omega),ite_eq_left (by omega),mul_one]
    have h₂ : (∑ i ∈ Ico (2^k+2-j) (birth k+1), Nat.fib i*J (birth k) (j+i)) = 0 := by
      apply sum_eq_zero
      intro i hi
      have := (mem_Ico.mp hi).1
      rw [J_west hk (by omega),ite_eq_right (by omega),mul_zero]
    rw [h₁,h₂,add_zero,←Nat.fib_succ_eq_succ_sum]
  unfold rim at hu
  rw [tailLength,add_assoc,hw,spine_epoch (by omega) he,
    show 2^k+2-j+1=birth k-j-k by unfold birth; omega,
    show birth k-k+1-j=birth k-j-k+1 by unfold birth; omega,Nat.fib_add_two,add_comm]

theorem south_fib {n k : ℕ} (hk : 3 ≤ k) (hl : birth k ≤ n) (hu : n < birth (k+1)) :
    tailLength n (rim k) = Nat.fib (n-rim k-k+1) := by
  have hn := birth_le k hk
  have he := epoch_between hk hl hu
  have hw : weight n (rim k) = 0 := by
    apply sum_eq_zero
    intro i _
    cases i with
    | zero => simp
    | succ i =>
      have h := (J_mono n (by omega : rim k+1 ≤ rim k+(i+1))).trans_eq (J_south hk hl hu).2
      rw [Nat.eq_zero_of_le_zero h,mul_zero]
  have h : rim k+k ≤ n := by unfold rim; unfold birth at hl; omega
  rw [tailLength,hw,add_zero,spine_epoch (by omega) he,
    show n-k+1-rim k=n-rim k-k+1 by omega]

end RunAppend

end Rim
