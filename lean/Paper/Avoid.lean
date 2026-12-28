module

public import Paper.Passage
public import Paper.Variation

@[expose] public section

noncomputable section Far

/-! A statistic stable under joins that preserve every five. It counts
positions whose whole neighborhood of a prescribed radius misses 5. -/
open Finset
namespace RunAppend

def clearAt (s : ℕ) (x : Word) (i : ℕ) : Prop :=
  ∀ j, j < x.length → i ≤ j+s → j ≤ i+s → x[j]? ≠ some 5

open scoped Classical in
def scoreAt (s : ℕ) (x : Word) (i : ℕ) : ℝ := if clearAt s x i then 1 else 0

def far (s : ℕ) (x : Word) := ∑ i ∈ range x.length, scoreAt s x i

theorem scoreAt_range (s : ℕ) (x : Word) (i : ℕ) :
    0 ≤ scoreAt s x i ∧ scoreAt s x i ≤ 1 := by unfold scoreAt; split <;> simp

theorem scoreAt_mono {s : ℕ} {x y : Word} {i j : ℕ}
    (h : clearAt s x i → clearAt s y j) : scoreAt s x i ≤ scoreAt s y j := by
  unfold scoreAt
  split_ifs <;> norm_num
  tauto

theorem far_range (s : ℕ) (x : Word) :
    0 ≤ far s x ∧ far s x ≤ (x.length:ℝ) :=
  ⟨sum_nonneg fun _ _ => (scoreAt_range _ _ _).1,
    (sum_le_sum (s:=range x.length) fun i _ => (scoreAt_range s x i).2).trans_eq (by simp)⟩

theorem far_zero {x : Word} {s : ℕ} (hs : x.length ≤ s) (hx : 5 ∈ x) :
    far s x = 0 := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hx
  have hl : j < x.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hj
    contradiction
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  rw [scoreAt,ite_eq_right]
  intro hh
  exact hh j hl (by omega) (by omega) hj

theorem far_join (s : ℕ) (x y : Word) : far s (x++y) ≤ far s x + far s y := by
  rw [far,List.length_append,sum_range_add]
  apply add_le_add
  · apply sum_le_sum
    intro i _
    apply scoreAt_mono
    intro h j hj hl hu
    have he := h j (by rw [List.length_append]; omega) hl hu
    rwa [List.getElem?_append_left hj] at he
  · apply sum_le_sum
    intro i _
    apply scoreAt_mono
    intro h j hj hl hu
    have he := h (x.length+j) (by simpa using hj) (by omega) (by omega)
    rwa [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at he

theorem far_left (s : ℕ) (x : Word) {y : Word} (hy : 5 ∉ y) : far s x ≤ far s (x++y) := by
  rw [far,far,List.length_append,sum_range_add]
  refine le_add_of_le_of_nonneg (sum_le_sum ?_) (sum_nonneg fun _ _ => (scoreAt_range _ _ _).1)
  intro i _
  apply scoreAt_mono
  intro h j _ hl hu
  by_cases hj : j < x.length
  · rw [List.getElem?_append_left hj]
    exact h j hj hl hu
  rw [List.getElem?_append_right (by omega)]
  exact fun hh => hy (List.mem_iff_getElem?.mpr ⟨_,hh⟩)

theorem far_right (s : ℕ) {x : Word} (hx : 5 ∉ x) (y : Word) : far s y ≤ far s (x++y) := by
  rw [far,far,List.length_append,sum_range_add]
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => (scoreAt_range _ _ _).1) (sum_le_sum ?_)
  intro i _
  apply scoreAt_mono
  intro h j hj hl hu
  rw [List.length_append] at hj
  by_cases he : j < x.length
  · rw [List.getElem?_append_left he]
    exact fun hh => hx (List.mem_iff_getElem?.mpr ⟨_,hh⟩)
  rw [List.getElem?_append_right (by omega)]
  exact h _ (by omega) (by omega) (by omega)

theorem far_fuses {x y v : Word} (h : Fuses x y v) (s : ℕ) :
    far s v ≤ far s x + far s y + 3 := by
  obtain ⟨c,rfl,_,hl,hc⟩ := h.cut
  obtain ⟨t,ht⟩ : keep c x <+: x := by
    unfold keep
    split
    · exact List.dropLast_prefix _
    · exact List.prefix_refl _
  have he : (y.take c.right).count 5+(y.drop c.right).count 5=y.count 5 := by
    rw [←List.count_append,List.take_append_drop]
  have he' := congrArg (List.count 5) ht
  rw [List.count_append] at he'
  simp only [join,List.count_append] at hc
  have ht' : 5 ∉ t := List.count_eq_zero.mp (by omega)
  have hy : 5 ∉ y.take c.right := List.count_eq_zero.mp (by omega)
  have ha := far_left s (keep c x) ht'
  rw [ht] at ha
  have hb := far_right s hy (y.drop c.right)
  rw [List.take_append_drop] at hb
  have hd : far s c.insert ≤ 3 := (far_range s _).2.trans (by exact_mod_cast hl)
  exact (far_join _ _ _).trans (by linarith [far_join s c.insert (y.drop c.right)])

end RunAppend

end Far

noncomputable section Avoid

/-! The event of avoiding every five has model probability one.
Its starts are controlled by their midpoint positions in the word. -/
open Finset
namespace RunAppend

def avoid : Set Word := {x | 5 ∉ x}
def seeFive (N s : ℕ) := 1-empirical s avoid (initial N)

theorem five_absent (s : ℕ) : fibLaw s avoid = 1 := by
  have he (h : ℕ) : padded s avoid (Gword h) = sizeR (Gword h) := by
    have hh : 5 ∉ Gword h++guardWord s := by
      simp only [List.mem_append,not_or]
      constructor
      · intro ht; have := fibBlock_odd h true 5 ht; omega
      · intro ht; have := fibBlock_odd (baseIndex s) true 5 ht; omega
    have hg (i : ℕ) : testWord avoid (window (Gword h++guardWord s) s i) = 1 :=
      test_true _ fun h' => hh (List.mem_of_mem_drop (List.mem_of_mem_take h'))
    simp [padded,reads,startsIn,hg,sizeR]
  have hw := he (baseIndex s)
  change padded s avoid (guardWord s) = _ at hw
  rw [fibLaw,he,hw]
  exact div_self (mixLength_pos _).ne'

theorem seeFive_le (N s : ℕ) : 0 ≤ seeFive N s ∧ seeFive N s ≤ TV N s := by
  have he := TV_event N s avoid
  have hh := (empirical_mem s avoid (initial N)).2
  rw [five_absent,abs_of_nonpos (sub_nonpos.mpr hh)] at he
  unfold seeFive; constructor <;> linarith

theorem clear_of_window {s d : ℕ} (hd : 2*d < s) (x : Word) (i : ℕ)
    (hi : window x s i ∈ avoid) : clearAt d x (d+i) := by
  intro j _ hl hu he
  apply hi
  apply List.mem_iff_getElem?.mpr
  refine ⟨j-i,?_⟩
  rw [window,List.getElem?_take,ite_eq_left (by omega),List.getElem?_drop,
    Nat.add_sub_of_le (by omega),he]

theorem ordinary_avoid {s d : ℕ} (hd : 2*d < s) (x : Word) :
    ordinary s avoid x ≤ far d x := by
  by_cases h : s ≤ x.length
  · have he : d+samples s x ≤ x.length := by unfold samples; omega
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=scoreAt d x)
      (range_mono he) (fun i _ _ => (scoreAt_range d x i).1))
    rw [ordinary,startsIn,sum_range_add]
    refine le_add_of_nonneg_of_le (sum_nonneg (fun i _ => (scoreAt_range d x i).1))
      (sum_le_sum ?_)
    intro i _
    by_cases hi : window x s i ∈ avoid
    · rw [test_true _ hi,scoreAt,ite_eq_left (clear_of_window hd _ _ hi)]
    · rw [test_false _ hi]; exact (scoreAt_range d x _).1
  · have he : samples s x = 0 := by unfold samples; omega
    simpa only [ordinary,startsIn,he,range_zero,sum_empty] using (far_range d x).1

theorem padded_avoid {s d : ℕ} (hd : 2*d < s) (x : Word) :
    padded s avoid x ≤ far d x + s := by
  exact (reads_bounds (by omega : 0 < s) avoid x (guardWord s)).2.trans
    (add_le_add_left (ordinary_avoid hd x) _)

end RunAppend

end Avoid

noncomputable section RimSize

/-! Uniform sizes in a region where the moving diagonal stays inside
the retained stack, and more precise estimates at its two sides. -/
open Real Finset
open scoped goldenRatio
namespace RunAppend

theorem height_close (n : ℕ) : spine n ≤ height n+5 := by
  unfold spine
  cases band n <;> simp [slack]

theorem height_reached {k n j : ℕ} (hk : 8 ≤ k) (hl : birth k ≤ n)
    (hu : n ≤ 6*2^k) (hj : j+k+8 ≤ n) : j ≤ height n := by
  have hn : 12 ≤ n := (le_trans (by decide : 12 ≤ 14) (birth_le k (by omega))).trans hl
  have he : epoch n ≤ k+2 := by
    by_contra h
    have hh := (birth_mono (by omega : k+3 ≤ epoch n)).trans (clock hn).2.1
    unfold birth at hh
    rw [pow_add] at hh
    norm_num at hh
    have := Nat.zero_le (2^k)
    omega
  have := height_close n
  unfold epoch at he; omega

theorem reverse_size {j n : ℕ} (hn : 12 ≤ n) (hj : j < height n) :
    (layer n j).length ≤ 5*(layer n (j+1)).length := by
  have he := (R_grouped (layer n j)).total
  rw [layer_step] at he
  have hh := layer_valid hn hj
  rw [he]
  have h {x : Word} (hx : valid x = true) : x.sum ≤ 5*x.length := by
    induction x with
    | nil => simp
    | cons a x ih =>
      have := (valid_digit hx List.mem_cons_self).2
      rw [List.sum_cons,List.length_cons]
      specialize ih (valid_pop hx)
      omega
  exact h hh

theorem leaf_near {j n : ℕ} (hn : 12 ≤ n) (hj : j ≤ height n) (h : height n ≤ j+2) :
    (layer n j).length ≤ 650 := by
  rcases hj.eq_or_lt with he|he
  · rw [he]; exact (leaf_size hn).trans (by decide)
  have h₀ := reverse_size hn he
  rcases (show j+1 ≤ height n by omega).eq_or_lt with hh|hh
  · rw [hh] at h₀; linarith [leaf_size hn]
  have h₁ := reverse_size hn hh
  rw [show j+1+1=height n by omega] at h₁
  have := leaf_size hn; omega

theorem rough_size {j n : ℕ} (hn : 12 ≤ n) (hj : j ≤ height n) :
    sizeR (layer n j)+18 ≤ 1000*φ^(n-j) := by
  induction hn generalizing j with
  | refl =>
    have he : sizeR (layer 12 j) ≤ 260 := by unfold sizeR; exact_mod_cast base_row_bound _
    linarith [one_le_pow₀ (n:=12-j) one_lt_goldenRatio.le]
  | @step n hn ih =>
    change 12 ≤ n at hn
    change j ≤ height (n+1) at hj
    change sizeR (layer (n+1) j)+18 ≤ 1000*φ^(n+1-j)
    by_cases h : j < height n
    · have h₁ := ih h.le
      have h₂ := ih h
      have h₃ := size_stat.patch (layer_fuses hn h).patch
      rw [size_append] at h₃
      have he : j+1 ≤ n := by have := spine_ge n; have := spine_le hn; omega
      rw [show n+1-j=n-(j+1)+2 by omega,pow_add,goldenRatio_sq]
      rw [show n-j=n-(j+1)+1 by omega,pow_succ] at h₁
      linarith [abs_le.mp h₃]
    · have hh : height (n+1) ≤ j+2 := by
        have := height_close n; have := spine_step hn; have := spine_ge (n+1)
        omega
      have he : sizeR (layer (n+1) j) ≤ 650 := by
        unfold sizeR; exact_mod_cast leaf_near (by omega) hj hh
      linarith [one_le_pow₀ (n:=n+1-j) one_lt_goldenRatio.le]

theorem discounted_upper {j n : ℕ} (hn : 12 ≤ n) (hj : j ≤ height n) (k : ℕ) :
    discount k n j * sizeR (layer n j) ≤ 1000*φ^k := by
  have hp := discount_pos k n j
  have he := mul_le_mul_of_nonneg_left (rough_size hn hj) hp.le
  have hh : discount k n j * (1000*φ^(n-j)) = 1000*φ^k := by
    rw [discount,mul_left_comm _ (1000:ℝ),mul_assoc (φ^k),cancel_rho,mul_one]
  linarith

theorem tail_distance {j n : ℕ} (hn : 12 ≤ n) (hj : 5 ≤ j) (hd : j ≤ height n) :
    |sizeR (layer n j) - 2*(tailLength n j:ℝ)| ≤ 4 := by
  have he : |adj (level .h0 j) (band n) ((phase n).tag j)| ≤ 4 := by
    generalize level .h0 j = h
    generalize band n = b
    generalize (phase n).tag j = t
    have hb := bit_le b h t
    have hh : 0 ≤ initialMark h ∧ initialMark h ≤ 1 := by cases h <;> decide
    have ht : -1 ≤ endCost t ∧ endCost t ≤ 1 := by cases t <;> decide
    rw [adj,abs_le]
    omega
  have hh : ((layer n j).length:ℤ)+adj (level .h0 j) (band n) ((phase n).tag j) =
      2*(tailLength n j:ℤ) := tail_exact hn hj hd
  unfold sizeR
  exact_mod_cast (by rw [abs_le] at he ⊢; omega :
    |((layer n j).length:ℤ)-2*(tailLength n j:ℤ)| ≤ 4)

theorem discount_accuracy {j n k d : ℕ} (hn : 12 ≤ n) (hj : 5 ≤ j) (hd : j ≤ height n)
    (hk : j+k ≤ n)
    (he : |(tailLength n j:ℝ)-(Nat.fib (n-j-k+d):ℝ)| ≤ 1) :
    |discount k n j * sizeR (layer n j)-2/√5 * φ^d| ≤ 8*discount k n j := by
  have ht : |sizeR (layer n j)-2/√5*φ^(n-j-k+d)| ≤ 8 := by
    rw [div_mul_eq_mul_div,mul_div_assoc,abs_le]
    constructor <;> linarith [abs_le.mp he,abs_le.mp (tail_distance hn hj hd),
      abs_le.mp (fib_approx (n-j-k+d))]
  rw [←discount_fib hk d,mul_left_comm (2/√5) _ _,←mul_sub,abs_mul,abs_of_pos (discount_pos _ _ _),
    mul_comm 8]
  exact mul_le_mul_of_nonneg_left ht (discount_pos _ _ _).le

theorem west_accuracy {k j : ℕ} (hk : 8 ≤ k) (hj : fringe k ≤ j) (hd : j ≤ height (birth k))
    (hu : j ≤ rim k) :
    |discount k (birth k) j * sizeR (layer (birth k) j)-2/√5 * τ| ≤ 8*discount k (birth k) j := by
  have hp := small_k hk
  have ht : 5 ≤ j := by unfold fringe at hj; omega
  apply discount_accuracy (le_trans (by decide : 12 ≤ 14) (birth_le k (by omega))) ht hd
    (by unfold birth; unfold rim at hu; omega) (d:=2)
  have h : (tailLength (birth k) j:ℝ)+1 = Nat.fib (birth k-j-k+2) := by
    exact_mod_cast west_fib (by omega) hj hu
  rw [abs_le]; constructor <;> linarith

theorem south_accuracy {k n : ℕ} (hk : 8 ≤ k) (hl : birth k ≤ n) (hu : n < birth (k+1))
    (hd : rim k ≤ height n) :
    |discount k n (rim k) * sizeR (layer n (rim k))-2/√5 * φ| ≤ 8*discount k n (rim k) := by
  have hp := small_k hk
  have ht : 5 ≤ rim k := by unfold rim; omega
  have he := discount_accuracy (by have := birth_le k (by omega); omega : 12 ≤ n) ht hd
    (by unfold rim; unfold birth at hl; omega : rim k+k ≤ n) (d:=1)
  rw [pow_one] at he
  apply he
  rw [south_fib (by omega) hl hu,sub_self,abs_zero]
  norm_num

end RunAppend

end RimSize
