module

public import Paper.EvenPrefix

@[expose] public section

/-! Connecting count functions to positions in the one-based OEIS sequence. -/
open Real Filter Topology Finset
noncomputable section
namespace RunAppend

theorem initial_next (N : ℕ) : initial (N+1) = initial N ++ [term (N+1)] := by
  have he := List.take_add_one (l:=initial (N+1)) (i:=N)
  rw [initial_take (le_refl _),initial_take (Nat.le_succ N),initial_term (Nat.lt_succ_self N)] at he
  exact he

theorem hist_next (i N : ℕ) :
    hist i (N+1) = hist i N + if term (N+1)=i then 1 else 0 := by
  simp [hist,initial_next,List.count_singleton]

def indices (i N : ℕ) := (range N).filter fun j => term (j+1)=i

theorem indices_card (i N : ℕ) : (indices i N).card = hist i N := by
  unfold indices
  rw [card_filter]
  induction N with
  | zero => simp [hist,initial]
  | succ n ih => rw [sum_range_succ,ih,hist_next]

open scoped Classical in
def chance (i N : ℕ) (P : ℕ → Prop) :=
  (((indices i N).filter fun j => P (j+1)).card : ℝ)/(indices i N).card

theorem chance_cut (i N m : ℕ) (h : m ≤ N) {P : ℕ → Prop}
    (hp : ∀ j : ℕ, 0 < j → (P j ↔ j ≤ m)) :
    chance i N P = counts i m / counts i N := by
  classical
  have he : ((indices i N).filter fun j => P (j+1)) = indices i m := by
    ext j
    simp only [indices,mem_filter,mem_range,hp _ (Nat.succ_pos _)]
    constructor
    · rintro ⟨⟨_,ht⟩,hle⟩; exact ⟨by omega,ht⟩
    · rintro ⟨hl,ht⟩; exact ⟨⟨by omega,ht⟩,by omega⟩
  rw [chance,he,indices_card,indices_card]
  rfl

theorem hit_count (j : ℕ) : j ≤ hist 4 (L (11+j)) := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    simp only [hist,initial_full] at *
    rw [←Nat.add_assoc,W_pos_step (by omega),List.count_append]
    have := List.count_pos_iff.mpr (next_all (11+j) 4 (by omega) (by decide) (by decide))
    omega

theorem four_exists (j : ℕ) : ∃ N, j ≤ hist 4 N := ⟨_,hit_count j⟩

/-- A306222, with fourPosition 0 set to 0. -/
def fourPosition (j : ℕ) := Nat.find (four_exists j)

theorem fourPosition_le {j N : ℕ} : fourPosition j ≤ N ↔ j ≤ hist 4 N :=
  ⟨fun h => (Nat.find_spec (four_exists j)).trans (hist_mono _ h),Nat.find_min' (four_exists _)⟩

theorem fourPosition_ge (j : ℕ) : j ≤ fourPosition j :=
  (fourPosition_le.mp le_rfl).trans (hist_le _ _)

theorem fourPosition_top : Tendsto fourPosition atTop atTop :=
  tendsto_atTop_mono fourPosition_ge tendsto_id

theorem fourPosition_spec {j : ℕ} (hj : 0 < j) :
    term (fourPosition j)=4 ∧ hist 4 (fourPosition j)=j ∧ hist 4 (fourPosition j-1)=j-1 := by
  have he := fourPosition_ge j
  have hl : hist 4 (fourPosition j-1) < j :=
    lt_of_not_ge (mt fourPosition_le.mpr (by omega))
  have hu : j ≤ hist 4 (fourPosition j) := fourPosition_le.mp le_rfl
  have h := hist_next 4 (fourPosition j-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ fourPosition j)] at h
  split at h <;> omega

theorem fourPosition_first : fourPosition 1 = 60 := by
  have he : hist 4 59 = 0 ∧ hist 4 60 = 1 := by decide +kernel
  have hh : ¬fourPosition 1 ≤ 59 := mt fourPosition_le.mp (by omega)
  have hu := fourPosition_le.mpr (by omega : 1 ≤ hist 4 60)
  omega

end RunAppend
