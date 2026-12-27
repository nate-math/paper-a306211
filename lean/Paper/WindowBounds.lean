module

public import Paper.PassBound

@[expose] public section

/-! Finite upper and lower bounds driven by the same hitting
probabilities. These inequalities involve no limit or choice of sequence. -/
open Real Finset
open scoped goldenRatio
noncomputable section
namespace RunAppend

variable {n j k t s : ℕ}

theorem passage_cap (k t n j : ℕ) : passage k t n j ≤ 5 := by
  have hv := mul_le_of_le_one_right (show 0 ≤ τ by unfold τ; positivity)
    (west_range (birth k) (edgeCut k t) n j).2
  have hu := mul_le_of_le_one_right goldenRatio_pos.le (south_range (rim k) (rim k+k+t) n j).2
  unfold passage
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add hv hu) (by positivity)) ?_
  nlinarith [factor_bounds.2,phi_bounds,tau_bounds]

theorem Strip.edges (h : Strip k t n j) (he : n=birth k ∨ j=rim k) :
    1 ≤ outerPath k n j ∨ (6 ≤ j ∧ J n j ≤ 1 ∧
      |discount k n j * sizeR (layer n j) - passage k t n j| ≤ 8*discount k n j ∧
      passage k (t+2) n j ≤ passage k t n j) := by
  have hp := small_k h.scale
  have ht := h.width
  have hk := h.scale
  rcases he with rfl|rfl
  · rcases lt_or_ge j (fringe k) with he|he
    · exact .inl (outer_west he)
    right
    rw [west_edge (by omega) h.dist]
    refine ⟨by unfold fringe at he; omega,?_,west_accuracy hk he h.retained h.level,
      west_bound (by omega) _⟩
    rw [J_west (by omega) he]; split <;> omega
  · rcases le_or_gt (birth (k+1)) n with he|he
    · exact .inl (outer_south he)
    right
    rw [south_edge (by omega) h.dist]
    exact ⟨by unfold rim; omega,(J_south (by omega) h.time he).1.le,
      south_accuracy hk h.time he h.retained,south_bound (by omega) _⟩

theorem work_sparse (s : ℕ) (hp : J n j ≤ 1) :
    workload s n j 0 ≤ (n:ℝ)+1 := by
  unfold workload
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans_eq (by simp)
  intro i _
  refine (mul_le_of_le_one_left (by positivity) (fade_le _ _)).trans ?_
  exact_mod_cast (J_mono n (Nat.le_add_right j i)).trans hp

theorem sparse_deviation (hs : 0 < s) (A : Set Word) (hn : 12 ≤ n) (hj : 6 ≤ j)
    (hd : j ≤ height n) (hp : J n j ≤ 1) :
    |deviate s A (layer n j)| ≤ 1200*s*((n:ℝ)+1) := by
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hs₀ : (0:ℝ) ≤ s := by positivity
  have hn₀ := mul_nonneg hs₀ (Nat.cast_nonneg (α:=ℝ) n)
  rcases hd.eq_or_lt with rfl|he
  · have hl : sizeR (layer n (height n)) ≤ 26 := by
      unfold sizeR; exact_mod_cast leaf_size hn
    linarith [deviate_le s A (layer n (height n))]
  obtain ⟨v,x,_,h₁,_,h₂⟩ := coded_step hn hj he (List.prefix_refl _)
  have ha := (deviate_cost hs A).edits (h₁.slack (by omega : 30+2*J n j ≤ 32))
  have hb := (render_cost hs A 0).edits h₂
  have hc := rendered_deep hs A hn hj hd 0 (List.prefix_refl _)
  rw [render_zero,render_zero,fade,Nat.zero_sub,pow_zero,mul_one] at hb
  rw [render_zero] at hc
  have hh : ((height n-j:ℕ):ℝ) ≤ n := by
    exact_mod_cast (by have := spine_le hn; have := spine_ge n; omega : height n-j ≤ n)
  push_cast at ha hb
  rw [abs_le] at ha hb hc ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_left hh hs₀,
    mul_le_mul_of_nonneg_left (work_sparse s hp) hs₀]

def fee (s : ℕ) (A : Set Word) (x : Word) := |deviate s A x| - sizeR x

theorem fee_join (hs : 0 < s) (A : Set Word) : UpperJoin s (fee s A) := by
  intro x y v h
  have he := size_stat.patch h.patch
  rw [size_append] at he
  have hh := (deviate_cost hs A).join h.patch.edits
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  unfold fee
  push_cast at hh
  linarith [abs_le.mp he]

theorem event_passage (h : Strip k t n j) (hs : 0 < s) (A : Set Word) :
    passage k (t+2) n j + discount k n j*(|deviate s A (layer n j)|-sizeR (layer n j))
      ≤ toll k t s n j := by
  have hh : Harmonic k (passage k (t+2)) := fun _ _ hn hj => passage_step hn hj _
  apply strip_compare hh (fee_join hs A) _ _ h
  · intro n j h he
    have hd := discount_pos k n j
    rcases h.edges he with ho|⟨hj,hJ,ha,hb⟩
    · have hl := deviate_le s A (layer n j)
      have h₁ : discount k n j*fee s A (layer n j) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr hl)
      linarith [Strip.outer (t:=t) s ho,passage_cap k (t+2) n j,one_le_pow₀ (n:=k)
        one_lt_goldenRatio.le]
    · have h₁ := mul_le_mul_of_nonneg_left (sparse_deviation hs A h.large hj h.retained hJ) hd.le
      have h₂ := mul_le_mul_of_nonneg_left
        (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hs : (1:ℝ) ≤ s)
          (by simp : (1:ℝ) ≤ (n:ℝ)+1)) hd.le
      unfold fee
      linarith [h.cost s,abs_le.mp ha]
  · intro n j _ hv hu hd
    rw [passage_zero hv hu hd,zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (discount_pos _ _ _).le
      (sub_nonpos.mpr (deviate_le _ _ _))

theorem far_passage (h : Strip k t n j) (ht : t ≤ 2^k/2)
    {d : ℕ} (hd : 1000*φ^(k+t+1) ≤ (d:ℝ)) :
    discount k n j*far d (layer n j) ≤ passage k t n j + toll k t 1 n j := by
  have hh : Harmonic k (fun n j => -passage k t n j) := by
    intro n j hn hj
    dsimp only
    rw [passage_step hn hj]; ring
  have hf : UpperJoin 1 (far d) := by
    intro x y v he
    push_cast
    linarith [far_fuses he d]
  suffices -passage k t n j + discount k n j*far d (layer n j) ≤ toll k t 1 n j by linarith
  apply strip_compare hh hf _ _ h
  · intro n j h he
    have h₁ : discount k n j*far d (layer n j) ≤
        discount k n j*sizeR (layer n j) :=
      mul_le_mul_of_nonneg_left (far_range _ _).2 (discount_pos _ _ _).le
    rcases h.edges he with ho|⟨_,_,ha,_⟩
    · linarith [Strip.outer (t:=t) 1 ho,discounted_upper h.large h.retained k,passage_nn k t n j]
    · have he := h.cost 1
      push_cast at he
      linarith [abs_le.mp ha,discount_pos k n j,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (discount_pos k n j).le]
  · intro n j h hn hj he
    have hh := small_k h.scale
    have h₀ : 6 ≤ j := by unfold birth at hn; omega
    have hl : (layer n j).length ≤ d := by
      have hu := rough_size h.large h.retained
      have hw : φ^(n-j) ≤ φ^(k+t+1) := pow_le_pow_right₀ one_lt_goldenRatio.le (by omega)
      apply Nat.cast_le (α:=ℝ) |>.mp
      change sizeR (layer n j) ≤ _
      linarith
    rw [far_zero hl (interior_five (by have := h.scale; omega) hn hj h.retained h₀),
      mul_zero,add_zero]
    exact neg_nonpos.mpr (passage_nn _ _ _ _)

end RunAppend
