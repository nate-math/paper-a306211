module

public import Paper.EvenSize

@[expose] public section

/-! Prefixes of the infinite word, located unambiguously in the finite
generations. -/
namespace RunAppend

def initial (N : ℕ) := (W N).take N
def hist (i N : ℕ) := (initial N).count i

theorem initial_length (N : ℕ) : (initial N).length = N := by
  rw [initial,List.length_take,min_eq_left (generation_length N)]

theorem initial_term {N i : ℕ} (hi : i < N) : (initial N)[i]? = some (term (i+1)) := by
  rw [initial,List.getElem?_take,ite_eq_left hi]
  exact limit_value (i+1) N (by omega) (le_trans hi (generation_length N))

theorem initial_at {N n : ℕ} (h : N ≤ L n) : initial N = (W n).take N := by
  apply List.ext_getElem?
  intro i
  rw [initial,List.getElem?_take,List.getElem?_take]
  split
  · rename_i hi
    exact (limit_value (i+1) N (by omega) (le_trans hi (generation_length N))).trans
      (limit_value (i+1) n (by omega) (le_trans hi h)).symm
  · rfl

theorem initial_full (n : ℕ) : initial (L n) = W n := by
  rw [initial_at (le_refl (L n)),L,List.take_of_length_le (le_refl _)]

theorem hist_full (i n : ℕ) : (hist i (L n) : ℤ) = countAt i n := by
  rw [hist,initial_full]; rfl

theorem initial_take {N M : ℕ} (h : N ≤ M) : (initial M).take N = initial N := by
  rw [initial_at (n:=M) (le_trans h (generation_length M))]
  symm
  rw [initial,List.take_take,min_eq_left h]

theorem initial_le {N M : ℕ} (h : N ≤ M) : initial N <+: initial M := by
  rw [List.prefix_iff_eq_take,initial_length,initial_take h]

theorem hist_le (i N : ℕ) : hist i N ≤ N := List.count_le_length.trans (initial_length N).le

theorem hist_mono (i : ℕ) : Monotone (hist i) := by
  intro N M h
  obtain ⟨u,he⟩ := initial_le h
  rw [hist,hist,←he,List.count_append]
  omega

theorem hist_incr (i N : ℕ) : hist i (N+1) ≤ hist i N + 1 := by
  obtain ⟨u,he⟩ := initial_le (Nat.le_succ N)
  have hl := congrArg List.length he
  rw [List.length_append,initial_length,initial_length] at hl
  change hist i N.succ ≤ _
  rw [hist,hist,←he,List.count_append]
  have := List.count_le_length (l:=u) (a:=i)
  omega

theorem L_strict : StrictMono L := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases h : 0 < n
  · have hu : R (W n) ≠ [] := by
      have hh := generation_length n
      cases he : W n with
      | nil => rw [he,List.length_nil] at hh; omega
      | cons a t => exact scan_nonempty a 1 t
    rw [L,L,W_pos_step h,List.length_append]
    exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr hu)
  · rw [show n = 0 by omega]; decide

theorem length_exists (N : ℕ) : ∃ n, N ≤ L n := ⟨N,generation_length N⟩

/-- Least generation long enough to determine the first N letters. -/
def loc (N : ℕ) := Nat.find (length_exists N)

theorem loc_upper (N : ℕ) : N ≤ L (loc N) := Nat.find_spec (length_exists N)

theorem loc_iff {N n : ℕ} : loc N ≤ n ↔ N ≤ L n :=
  ⟨fun h => (loc_upper N).trans (L_strict.monotone h),Nat.find_min' (length_exists N)⟩

theorem loc_lower {N : ℕ} (h : 0 < loc N) : L (loc N-1) < N :=
  lt_of_not_ge (mt loc_iff.mpr (by omega))

theorem loc_full (n : ℕ) : loc (L n) = n :=
  le_antisymm (loc_iff.mpr le_rfl) (L_strict.le_iff_le.mp (loc_upper _))

theorem loc_between {N n : ℕ} (hl : L n < N) (hu : N ≤ L (n+1)) : loc N = n+1 := by
  have := loc_iff.mpr hu
  have : ¬loc N ≤ n := mt loc_iff.mp (not_le.mpr hl)
  omega

theorem initial_split {n N : ℕ} (hn : 0 < n) (hl : L n ≤ N) (hu : N ≤ L (n+1)) :
    initial N = W n ++ (R (W n)).take (N-L n) := by
  rw [initial_at hu,W_pos_step hn,show N = (W n).length+(N-L n) by unfold L at *; omega,
    List.take_length_add_append]
  simp [L]

end RunAppend
