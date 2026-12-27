module

public import Paper.Rim
public import Paper.Avoid

@[expose] public section

/-! Uniform sizes in a region where the moving diagonal stays inside
the retained stack, and more precise estimates at its two sides. -/
open Real Finset
open scoped goldenRatio
noncomputable section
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
