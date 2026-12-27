module

public import Paper.Marks

@[expose] public section

/-! Streaming the entire histogram. Only two lengths are needed at a time.
The correction to the Fibonacci recurrence is an endpoint statistic. -/
namespace RunAppend

def markedEnd (n : ℕ) := if (W n).getLast? = some 1 then 0 else 1
def score (n : ℕ) := bonds (layer n 1)

theorem scan_exact (a k : ℕ) (x : Word) :
    (scan a k x).length + bonds (a::x) + flag a +
      flag ((a::x).getLast?.getD 1) = 2*marks (a::x)+1 := by
  induction x generalizing a k with
  | nil => simp [scan,bonds,marks]; omega
  | cons b x ih =>
    rw [scan,bonds,marks]
    have he : (a::b::x).getLast? = (b::x).getLast? := by simp
    rw [he]
    split
    · subst b
      have hh := ih a (k+1)
      unfold charge flag at *
      split_ifs at * <;> omega
    · rename_i h
      have hl : 1 + charge a b = flag a+flag b := by
        simp only [charge,flag]
        split_ifs <;> omega
      rw [List.length_cons]
      have := ih b 1
      omega

theorem second_heads {n : ℕ} (hn : 12 ≤ n) :
    (∃ u, layer n 1 = 2::u) ∧ (∃ v, layer n 2 = 2::v) := by
  have hd := height_ge n
  constructor
  · have hh := layer_ok hn (by omega : 1 ≤ height n)
    obtain ⟨r,t,v,hm,he⟩ := find_start (Bool.and_eq_true _ _ |>.mp
      (Bool.and_eq_true _ _ |>.mp hh).1).2
    change (r,t) ∈ [(1,[2,2])] at hm
    simp at hm
    exact ⟨2::r::v,by rw [he,hm.2]; rfl⟩
  · have hh := layer_ok hn (by omega : 2 ≤ height n)
    obtain ⟨r,t,v,hm,he⟩ := find_start (Bool.and_eq_true _ _ |>.mp
      (Bool.and_eq_true _ _ |>.mp hh).1).2
    change (r,t) ∈ [(1,[2])] at hm
    simp at hm
    exact ⟨r::v,by rw [he,hm.2]; rfl⟩

theorem block_last {n : ℕ} (hn : 12 ≤ n) :
    (layer n 1).getLast? = some ((phase n).tag 1).last ∧
    (W (n+1)).getLast? = (layer n 1).getLast? := by
  have hd := height_ge n
  refine ⟨ok_last (layer_ok hn (by omega)),?_⟩
  rw [W_pos_step (by omega)]
  change (W n ++ layer n 1).getLast? = _
  obtain ⟨u,hu⟩ := (second_heads hn).1
  rw [List.getLast?_append,List.getLast?_eq_some_getLast (by rw [hu]; simp : layer n 1 ≠ [])]
  rfl

theorem score_step {n : ℕ} (hn : 12 ≤ n) : score (n+1) = score n + markedEnd (n+1) := by
  obtain ⟨he,hf⟩ := block_last hn
  obtain ⟨s,hs⟩ := List.getLast?_eq_some_iff.mp he
  obtain ⟨u,hu⟩ := (second_heads hn).2
  have hd := height_ge n
  have hb := bonds_zero hn (j:=2) (by decide) (by omega)
  rw [score,layer_plain hn (by decide),score,markedEnd,hf,he]
  change bonds (layer n 1 ++ layer n 2) = _
  rw [hs,hu,bonds_pair,←hu,hb,add_zero]
  cases (phase n).tag 1 <;> rfl

theorem runs_row_one {n : ℕ} (hn : 12 ≤ n) :
    (layer n 2).length + score n + markedEnd (n+1) = 2*marks (layer n 1) := by
  obtain ⟨he,hf⟩ := block_last hn
  rw [markedEnd,hf,he,score,←show R (layer n 1) = layer n 2 from layer_step n 1]
  obtain ⟨u,hu⟩ := (second_heads hn).1
  rw [hu] at he ⊢
  have h := scan_exact 2 1 u
  rw [he,Option.getD_some,show flag 2=1 from rfl] at h
  rw [R]
  simp only [flag] at h
  simp only [Option.some.injEq]
  omega

theorem increment_eq {n : ℕ} (hn : 0 < n) (i : ℕ) :
    diff (countAt i) n = ((layer n 1).count i : ℤ) := by
  simp [diff,countAt,cnt,W_pos_step hn]
  rfl

theorem length_step_eq {n : ℕ} (hn : 0 < n) :
    L (n+1) = L n + (layer n 1).length := by
  rw [L,W_pos_step hn,List.length_append]; rfl

theorem histogram_eq (n : ℕ) :
    (L n:ℤ) = countAt 1 n+countAt 2 n+countAt 3 n+countAt 4 n+countAt 5 n := by
  unfold L countAt cnt
  exact_mod_cast (digit_stats (all_valid n)).1

theorem stream_step {n : ℕ} (hn : 12 ≤ n) :
    (L (n+2):ℤ) = (L (n+1):ℤ) + L n - 2*diff (countAt 5) n
      + diff (countAt 2) n - diff (countAt 4) n - score (n+1) ∧
    2*diff (countAt 3) n = 2*(L n:ℤ) - L (n+1) - diff (countAt 2) n -
      3*diff (countAt 4) n - 4*diff (countAt 5) n := by
  have hd := height_ge n
  obtain ⟨_,h₁,h₂⟩ := digit_stats (layer_valid hn (by omega : 1 ≤ height n))
  have h₃ : L n = (layer n 1).sum := (R_grouped (W n)).total
  have h₄ := runs_row_one hn
  have h₅ := length_step_eq (by omega : 0 < n)
  have h₆ := length_step_eq (by omega : 0 < n+1)
  rw [layer_plain hn (by decide),List.length_append] at h₆
  change L (n+2) = L (n+1) + ((layer n 1).length+(layer n 2).length) at h₆
  simp only [increment_eq (by omega : 0 < n),score_step hn]
  omega

set_option maxRecDepth 10000 in
theorem stream_seed :
    L 12 = 260 ∧ L 13 = 416 ∧ score 12 = 4 ∧ countAt 3 12 = 16 ∧
    countAt 2 12 = 50 ∧ diff (countAt 2) 12 = 16 ∧ second (countAt 2) 12 = 5 ∧
    third (countAt 2) 12 = 1 ∧ countAt 4 12 = 23 ∧ diff (countAt 4) 12 = 18 ∧
    second (countAt 4) 12 = 8 ∧ third (countAt 4) 12 = 2 := by
  decide +kernel

theorem parts_stream (b m : ℕ) : parts (b+1) (m+1) + b.choose m = 2*parts b (m+1) := by
  rw [parts_succ]
  simp only [parts,Finset.sum_range_succ,Nat.add_sub_cancel]
  omega

theorem edge_stream (b m : ℕ) :
    (b+1-m)*(b+1).choose m = (b+1)*b.choose m := by
  rw [mul_comm,←Nat.choose_mul_succ_eq,mul_comm]

end RunAppend
