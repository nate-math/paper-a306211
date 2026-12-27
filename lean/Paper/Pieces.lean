module

public import Paper.Prefix

@[expose] public section

/-! Prefixes and their projection to whole runs. -/
namespace RunAppend

theorem prefix_split {u x y : Word} (h : u <+: x ++ y) :
    u <+: x ∨ ∃ v, v <+: y ∧ u = x ++ v := by
  obtain ⟨t,ht⟩ := h
  rcases List.append_eq_append_iff.mp ht with ⟨v,hv,_⟩|⟨v,hv,he⟩
  · exact .inl ⟨v,hv.symm⟩
  · exact .inr ⟨v,⟨t,he.symm⟩,hv⟩

theorem prefix_prepend {u x : Word} (h : u <+: x) (y : Word) : y ++ u <+: y ++ x := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨t,List.append_assoc _ _ _⟩

theorem prefix_count {u x : Word} (h : u <+: x) (i : ℕ) : u.count i ≤ x.count i := by
  obtain ⟨t,rfl⟩ := h
  rw [List.count_append]; omega

theorem prefix_valid {u x : Word} (h : u <+: x) (hx : valid x = true) : valid u = true := by
  obtain ⟨t,rfl⟩ := h
  rw [valid,List.all_append,Bool.and_eq_true] at hx
  exact hx.1

theorem valid_digit {x : Word} (hx : valid x = true) {i : ℕ} (hi : i ∈ x) : 1 ≤ i ∧ i ≤ 5 :=
  of_decide_eq_true (List.all_eq_true.mp hx _ hi)

theorem valid_pop {x : Word} {a : ℕ} (h : valid (a::x) = true) : valid x = true :=
  (Bool.and_eq_true _ _ |>.mp h).2

/-- Two words differ only at a join with at most six letters involved. -/
def Patch (u v : Word) : Prop :=
  ∃ x a b y : Word, u = x ++ (a ++ y) ∧ v = x ++ (b ++ y) ∧ a.length + b.length ≤ 6

theorem patch_self (x : Word) : Patch x x := ⟨[],[],[],x,rfl,rfl,by decide⟩

theorem Fuses.patch {x y v : Word} (h : Fuses x y v) : Patch v (x ++ y) := by
  obtain ⟨q,rfl,hr,hi,_⟩ := h.cut
  have hk : ∃ t : Word, x = keep q x ++ t ∧ t.length ≤ 1 := by
    by_cases e : x = []
    · exact ⟨[],by simp [e,keep],by decide⟩
    unfold keep
    split
    · exact ⟨[x.getLast e],(List.dropLast_append_getLast e).symm,by simp⟩
    · exact ⟨[],(List.append_nil _).symm,by decide⟩
  obtain ⟨t,ht,hl⟩ := hk
  refine ⟨keep q x,q.insert,t ++ y.take q.right,y.drop q.right,rfl,?_,?_⟩
  · rw [List.append_assoc t,List.take_append_drop,←List.append_assoc,←ht]
  · rw [List.length_append,List.length_take]; omega

theorem Patch.prefix {u v w : Word} (h : Patch u v) (hp : w <+: u) :
    ∃ z, z <+: v ∧ Patch w z := by
  obtain ⟨x,a,b,y,rfl,rfl,h⟩ := h
  rcases prefix_split hp with h₁|⟨t,ht,rfl⟩
  · exact ⟨w,h₁.trans (List.prefix_append _ _),patch_self _⟩
  rcases prefix_split ht with h₂|⟨r,hr,rfl⟩
  · exact ⟨x,List.prefix_append _ _,x,t,[],[],by simp,by simp,by simp; have := h₂.length_le; omega⟩
  · exact ⟨x ++ (b ++ r),prefix_prepend (prefix_prepend hr _) _,x,a,b,r,rfl,rfl,h⟩

/-- Explicit representation by a list of disjoint maximal runs. -/
inductive Grouped : Word → Word → Prop where
  | nil : Grouped [] []
  | cons {x y : Word} (a k : ℕ) (hne : x.head? ≠ some a) (rest : Grouped x y) :
      Grouped (List.replicate (k+1) a ++ x) ((k+1) :: y)

theorem scan_grouped (a k : ℕ) (x : Word) :
    Grouped (List.replicate (k+1) a ++ x) (scan a (k+1) x) := by
  induction x generalizing a k with
  | nil => exact Grouped.cons _ _ (by simp) .nil
  | cons b x ih =>
    rw [scan]
    split
    · subst b
      have hh := ih a (k+1)
      rwa [List.replicate_succ',List.append_assoc,List.singleton_append] at hh
    · rename_i h
      exact Grouped.cons _ _ (by simpa using h) (ih b 0)

theorem R_grouped (x : Word) : Grouped x (R x) := by
  cases x with
  | nil => exact .nil
  | cons a x => exact scan_grouped a 0 x

theorem Grouped.total {x y} (h : Grouped x y) : x.length = y.sum := by
  induction h with
  | nil => rfl
  | cons a k _ _ ih => rw [List.length_append,List.length_replicate,List.sum_cons,ih]

theorem Grouped.eq_R {x y} (h : Grouped x y) : R x = y := by
  have hs (a k l : ℕ) (x : Word) :
      scan a k (List.replicate l a ++ x) = scan a (k+l) x := by
    induction l generalizing k with
    | zero => rfl
    | succ l ih =>
      rw [List.replicate_succ,List.cons_append,scan,ite_eq_left rfl,ih,show k+1+l=k+l.succ by omega]
  induction h with
  | nil => rfl
  | @cons x y a k h _ ih =>
    rw [List.replicate_succ,List.cons_append,R,hs,show 1+k=k+1 by omega]
    cases x with
    | nil => rw [←ih]; rfl
    | cons b x =>
      have : b ≠ a := by simpa using h
      rw [scan,ite_eq_right this,←ih]; rfl

theorem Grouped.project {x y : Word} (h : Grouped x y) (hy : valid y = true)
    {u : Word} (hu : u <+: x) :
    ∃ s v : Word, s <+: u ∧ u.length ≤ s.length+5 ∧ v <+: y ∧ Grouped s v := by
  induction h generalizing u with
  | nil => exact ⟨[],[],List.nil_prefix,by have := hu.length_le; omega,
      List.nil_prefix,.nil⟩
  | @cons x y a k hx h ih =>
    rcases prefix_split hu with h₁|⟨t,ht,rfl⟩
    · have hh := h₁.length_le
      rw [List.length_replicate] at hh
      have hv := valid_digit hy List.mem_cons_self
      exact ⟨[],[],List.nil_prefix,by simp; omega,List.nil_prefix,.nil⟩
    obtain ⟨s,v,hs,hl,hv,hg⟩ := ih (valid_pop hy) ht
    have he : s.head? ≠ some a := by
      obtain ⟨w,hw⟩ := hs.trans ht
      rw [←hw] at hx
      cases s with
      | nil => simp
      | cons => simpa using hx
    exact ⟨List.replicate (k+1) a ++ s,(k+1)::v,prefix_prepend hs _,
      by rw [List.length_append,List.length_append]; omega,prefix_prepend hv [k+1],.cons _ _ he hg⟩

theorem layer_step (n j : ℕ) : R (layer n j) = layer n (j+1) := (row_step _ _).symm

theorem layer_valid {n j : ℕ} (hn : 12 ≤ n) (hd : j ≤ height n) :
    valid (layer n j) = true := ok_valid (layer_ok hn hd)

theorem layer_project {n j : ℕ} (hn : 12 ≤ n) (hd : j < height n) {u : Word} (hu : u <+: layer n j) :
    ∃ s v : Word, s <+: u ∧ u.length ≤ s.length+5 ∧ v <+: layer n (j+1) ∧ Grouped s v := by
  have h := R_grouped (layer n j)
  rw [layer_step] at h
  exact h.project (layer_valid hn hd) hu

theorem layer_last {n : ℕ} (hn : 12 ≤ n) : layer n (height n) = (band n).word := by
  have h := fits_at (phase_holds hn) (le_refl (height n))
  unfold height at *
  rw [List.drop_length] at h
  exact eq_of_beq ((Bool.and_eq_true _ _).mp h).2

theorem leaf_size {n : ℕ} (hn : 12 ≤ n) : (layer n (height n)).length ≤ 26 := by
  rw [layer_last hn]
  cases band n <;> decide

end RunAppend
