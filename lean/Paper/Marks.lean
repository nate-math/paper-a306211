module

public import Paper.Prefix

@[expose] public section

section FibSum

/-! Reordering the length formula. Every scale contributes a Fibonacci
weighted partial sum and a single unweighted correction. -/
namespace RunAppend
open Finset

theorem sum_restrict {M J : ℕ} (h : J ≤ M) (f : ℕ → ℕ) :
    ∑ i ∈ range J, f i = ∑ i ∈ range M, if i < J then f i else 0 := by
  rw [←sum_range_add_sum_Ico _ h]
  have hz : ∑ i ∈ Ico J M, (if i < J then f i else 0) = 0 := by
    apply sum_eq_zero
    intro i hi
    exact ite_eq_right (not_lt_of_ge (mem_Ico.mp hi).1)
  rw [hz,add_zero]
  exact sum_congr rfl fun i hi => (ite_eq_left (mem_range.mp hi)).symm

theorem sum_fib_range (m b N : ℕ) (h : m+2 ≤ N) :
    (∑ i ∈ range N, Nat.fib i * parts b (m+2-i)) + parts b (m+1) =
      ∑ u ∈ range (m+1), Nat.fib (m+3-u) * b.choose u := by
  have ha : (∑ i ∈ range N, Nat.fib i * parts b (m+2-i)) =
      ∑ i ∈ range N, ∑ u ∈ range (m+2), if i < m+2-u then Nat.fib i * b.choose u else 0 := by
    refine sum_congr rfl fun i _ => ?_
    rw [parts, sum_restrict (by omega : m+2-i ≤ m+2), mul_sum]
    refine sum_congr rfl fun u _ => ?_
    split_ifs <;> omega
  rw [ha,sum_comm,sum_range_succ]
  have hz : (∑ i ∈ range N, if i < m+2-(m+1) then Nat.fib i * b.choose (m+1) else 0) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    split
    · rw [show i=0 by omega, Nat.fib_zero,zero_mul]
    · rfl
  rw [hz,add_zero,parts,← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  rw [←sum_restrict (by omega : m+2-u ≤ N) (fun i => Nat.fib i * b.choose u),
      ←sum_mul,←add_one_mul,← Nat.fib_succ_eq_succ_sum]
  have := mem_range.mp hu
  rw [show m+2-u+1=m+3-u by omega]

def fibPart (n k : ℕ) :=
  ∑ u ∈ range (2^k+1), Nat.fib (2^k+3-u) * (n-birth k).choose u

def levels (n : ℕ) := Icc 3 (epoch n)

theorem sum_levels {A : Type} [AddCommMonoid A] (n : ℕ) (f : ℕ → A) :
    ∑ i ∈ range (epoch n-2), f (i+3) = ∑ k ∈ levels n, f k := by
  apply sum_bij (fun i _ => i+3)
  · intro i hi
    simp only [levels,mem_Icc]
    have := mem_range.mp hi
    omega
  · intro i _ j _ he; omega
  · intro k hk
    have := mem_Icc.mp hk
    exact ⟨k-3,mem_range.mpr (by omega),by omega⟩
  · intro i _; rfl

theorem J_eq (n j : ℕ) : J n j = ∑ k ∈ levels n, chunk n j k := sum_levels _ _

theorem born_le {n k : ℕ} (hn : 12 ≤ n) (hk : k ∈ levels n) : birth k ≤ n :=
  (birth_mono (mem_Icc.mp hk).2).trans (clock hn).2.1

theorem weight_reordered {n : ℕ} (hn : 12 ≤ n) :
    weight n 0 + J n 1 = ∑ k ∈ levels n, fibPart n k := by
  simp only [weight,J_eq,Nat.zero_add,mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have h := born_le hn hk
  unfold birth at h
  exact sum_fib_range _ _ _ (by omega)

theorem parts_mono (b : ℕ) : Monotone (parts b) := by
  intro i j hij
  exact sum_le_sum_of_subset (range_mono hij)

theorem J_mono (n : ℕ) : Antitone (J n) := by
  intro i j hij
  exact sum_le_sum fun k _ => parts_mono _ (Nat.sub_le_sub_left hij _)

end RunAppend

end FibSum

section Marks

/-! Counting runs via adjacent marked letters. We use the same score
as in the finite join checks. -/
namespace RunAppend

def flag (a : ℕ) := if a = 1 then 0 else 1
def marks : Word → ℕ
  | [] => 0
  | a::x => flag a + marks x

theorem scan_runs (a k : ℕ) (x : Word) :
    2*marks (a::x) ≤ (scan a k x).length + bonds (a::x) + flag a ∧
    (scan a k x).length + bonds (a::x) + flag a ≤ 2*marks (a::x)+1 := by
  induction x generalizing a k with
  | nil =>
    simp only [scan,List.length_cons,List.length_nil,bonds,marks,flag]
    split <;> omega
  | cons b x ih =>
    have he := ih b 1
    rw [scan,marks,bonds]
    split
    · subst b
      have hh := ih a (k+1)
      simp only [charge,flag] at *
      split_ifs at * <;> omega
    · rename_i h
      rw [List.length_cons]
      have hl : 1 + charge a b = flag a+flag b := by
        simp only [charge,flag]
        split_ifs <;> omega
      omega

theorem R_runs (x : Word) :
    2*marks x ≤ (R x).length + bonds x + 1 ∧ (R x).length ≤ 2*marks x+1 := by
  cases x with
  | nil => decide
  | cons a x =>
    have := scan_runs a 1 x
    have : flag a ≤ 1 := by unfold flag; split <;> omega
    rw [R]
    omega

theorem digit_stats {x : Word} (h : valid x = true) :
    x.length = x.count 1 + x.count 2 + x.count 3 + x.count 4 + x.count 5 ∧
    marks x = x.count 2 + x.count 3 + x.count 4 + x.count 5 ∧
    x.sum = x.length + x.count 2 + 2*x.count 3 + 3*x.count 4 + 4*x.count 5 := by
  induction x with
  | nil => decide
  | cons a x ih =>
    specialize ih (valid_pop h)
    obtain ⟨ha,hb⟩ := valid_digit h List.mem_cons_self
    interval_cases a <;> simp [marks,flag] <;> omega

theorem bonds_append (x y : Word) :
    bonds x ≤ bonds (x ++ y) ∧ bonds (x ++ y) ≤ bonds x + bonds y + 2 := by
  induction x with
  | nil => simp [bonds]
  | cons a x ih =>
    cases x with
    | nil =>
      cases y with
      | nil => simp [bonds]
      | cons b y =>
        simp only [List.cons_append,List.nil_append,bonds,charge]
        split_ifs <;> omega
    | cons b x =>
      rw [List.cons_append, List.cons_append, bonds,bonds]
      rw [List.cons_append] at ih
      omega

theorem prefix_bonds {u x : Word} (h : u <+: x) : bonds u ≤ bonds x := by
  obtain ⟨y,rfl⟩ := h
  exact (bonds_append u y).1

theorem bonds_one {n : ℕ} (hn : 12 ≤ n) : bonds (layer n 1) ≤ 100+2*n := by
  induction hn with
  | refl => decide +kernel
  | @step n hn ih =>
    have hd := height_ge n
    change bonds (layer (n+1) 1) ≤ _
    rw [layer_plain hn (by decide)]
    simp only [Nat.reduceAdd]
    have hh := (bonds_append (layer n 1) (layer n 2)).2
    rw [bonds_zero hn (j:=2) (by decide) (by omega)] at hh
    omega

theorem bonds_layer {n j : ℕ} (hn : 12 ≤ n) (hd : j ≤ height n) :
    bonds (layer n j) ≤ 100*n^2 := by
  match j with
  | 0 =>
    clear hd
    induction hn with
    | refl => decide +kernel
    | @step n hn ih =>
      change bonds (layer (n+1) 0) ≤ 100*(n+1)^2
      rw [layer_plain hn (by decide)]
      simp only [Nat.reduceAdd]
      refine (bonds_append _ _).2.trans ?_
      change 12 ≤ n at hn
      nlinarith [bonds_one hn]
  | 1 => exact (bonds_one hn).trans (by nlinarith)
  | j+2 => rw [bonds_zero hn (by omega) hd]; omega

theorem layer_rare {n j : ℕ} (hn : 12 ≤ n) (hj : 4 ≤ j) (hd : j ≤ height n) :
    (layer n j).count 2 = num2 (level .h0 j) ∧
    (layer n j).count 4 = num4 ((phase n).tag j) := by
  have h : rare (level .h0 j) ((phase n).tag j) (layer n j) = true :=
    (Bool.and_eq_true _ _ |>.mp (fits_profile (fits_at (phase_holds hn) hd))).2
  simpa only [rare,level_tracked j hj,Bool.not_true,Bool.false_or,
    Bool.and_eq_true,beq_iff_eq] using h

theorem count_shallow {n j : ℕ} (hn : 12 ≤ n) (hj : j ≤ 3) (z : ℕ) :
    (layer n j).count z ≤ (W (n+j)).count z := by
  induction j generalizing n with
  | zero => exact le_rfl
  | succ j ih =>
    have he := ih (n:=n+1) (by omega) (by omega)
    rw [layer_plain hn (by omega),List.count_append,
      show n+1+j=n+(j+1) by omega] at he
    omega

theorem layer_even {n j z : ℕ} (hn : 12 ≤ n) (hd : j ≤ height n) (hz : z ∈ [2,4]) :
    (layer n j).count z ≤ 100*(n+6)^4 := by
  rcases le_or_gt j 3 with hj|hj
  · have he := (le_abs_self _).trans (even_le hz (n+j) (by omega))
    unfold countAt cnt at he
    have hh : (W (n+j)).count z ≤ 100*(n+j)^4 := by exact_mod_cast he
    exact (count_shallow hn hj z).trans (hh.trans (by gcongr; omega))
  obtain ⟨ha,hb⟩ := layer_rare hn (by omega) hd
  have : (layer n j).count z ≤ 1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · rw [ha,num2]; split <;> omega
    · rw [hb,num4]; split <;> omega
  exact this.trans (by have : 0 < (n+6)^4 := by positivity
                       omega)

theorem count5_shallow {n j : ℕ} (hn : 12 ≤ n) (hj : j ≤ 6) :
    (layer n j).count 5 ≤ (W (n+j)).count 5 := by
  induction j generalizing n with
  | zero => exact le_rfl
  | succ j ih =>
    have he := ih (n:=n+1) (by omega) (by omega)
    rw [show n+1+j=n+(j+1) by omega] at he
    have hd := height_ge n
    exact le_trans ((Nat.le_add_left _ _).trans (layer_fuses hn (j:=j) (by omega)).lower) he

theorem count5_layer {n j : ℕ} (hn : 12 ≤ n) (hd : j ≤ height n) :
    (layer n j).count 5 ≤ (W (n+6)).count 5 + J n 0 := by
  rcases le_or_gt j 6 with hj|hj
  · have he : (W (n+j)).count 5 ≤ (W (n+6)).count 5 := by
      have ht := hist_mono 5 (L_strict.monotone (Nat.add_le_add_left hj n))
      simpa only [hist,initial_full] using ht
    exact (count5_shallow hn hj).trans (by omega)
  · exact ((fives_high hn hj.le hd).1.trans (J_mono n (Nat.zero_le j))).trans (Nat.le_add_left _ _)

end RunAppend

end Marks
