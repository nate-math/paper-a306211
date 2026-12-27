module

public import Paper.Edits

@[expose] public section

/-! The two coded Fibonacci blocks and a common prefix at each scale. -/
namespace RunAppend

def fibBlock : ℕ → Bool → Word
  | 0, m => tile false m
  | h+1, false => fibBlock h true
  | h+1, true => fibBlock h true ++ fibBlock h false

def Gword (h : ℕ) := fibBlock h true
def render (h : ℕ) (x : Binary) : Word := x.flatMap (fibBlock h)
def fibInitial (N : ℕ) := (Gword N).take N

theorem render_nil (h : ℕ) : render h [] = [] := rfl
theorem render_zero (x : Binary) : render 0 x = encode x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    unfold render encode place at *
    rw [List.flatMap_cons,List.flatMap_cons,fibBlock,ih]

theorem render_cons (h : ℕ) (a : Bool) (x : Binary) :
    render h (a::x) = fibBlock h a ++ render h x := List.flatMap_cons

theorem render_append (h : ℕ) (x y : Binary) :
    render h (x++y) = render h x ++ render h y := List.flatMap_append

theorem render_step (h : ℕ) (x : Binary) :
    render h (substF x) = render (h+1) x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    have he : substF (a::x) = substTile true a ++ substF x := List.flatMap_cons
    rw [he,render_append,ih,render_cons]
    cases a <;> simp [substTile,render_cons,render_nil,fibBlock]

theorem Gword_next (h : ℕ) : Gword (h+1) = Gword h ++ fibBlock h false := rfl
theorem Gword_step (h : ℕ) : Gword (h+2) = Gword (h+1) ++ Gword h := rfl

theorem Gword_prefix {i j : ℕ} (h : i ≤ j) : Gword i <+: Gword j := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (List.prefix_append _ _)

theorem Gword_long (h : ℕ) : h+2 ≤ (Gword h).length := by
  induction h using Nat.twoStepInduction with
  | zero | one => decide
  | more h ha hb =>
    rw [Gword_step,List.length_append]
    omega

theorem block_short (h : ℕ) (m : Bool) : (fibBlock h m).length ≤ (Gword h).length := by
  cases m with
  | true => exact le_rfl
  | false =>
    cases h with
    | zero => decide
    | succ h => exact (Gword_prefix (Nat.le_succ h)).length_le

theorem Gword_double (h : ℕ) : (Gword (h+1)).length ≤ 2*(Gword h).length := by
  rw [Gword_next,List.length_append]
  have := block_short h false; omega

theorem fibInitial_length (N : ℕ) : (fibInitial N).length = N := by
  rw [fibInitial,List.length_take,min_eq_left (by linarith [Gword_long N])]

theorem fibInitial_at {N h : ℕ} (he : N ≤ (Gword h).length) :
    fibInitial N <+: Gword h := by
  unfold fibInitial
  rcases le_total N h with h₁|h₂
  · exact (List.take_prefix _ _).trans (Gword_prefix h₁)
  · obtain ⟨t,ht⟩ := Gword_prefix h₂
    rw [←ht,List.take_append_of_le_length he]
    exact List.take_prefix _ _

theorem fibInitial_take {M N : ℕ} (h : M ≤ N) : (fibInitial N).take M = fibInitial M := by
  have hp := List.prefix_iff_eq_take.mp (fibInitial_at (N:=M) (h:=N) (by linarith [Gword_long N]))
  rw [fibInitial_length] at hp
  rw [hp,fibInitial,List.take_take,min_eq_left h]

theorem base_exists (s : ℕ) : ∃ j, s ≤ (Gword j).length := ⟨s,by linarith [Gword_long s]⟩

def baseIndex (s : ℕ) := Nat.find (base_exists s)
def guardWord (s : ℕ) := Gword (baseIndex s)

theorem guard_long (s : ℕ) : s ≤ (guardWord s).length := Nat.find_spec (base_exists _)

theorem guard_short {s : ℕ} (hs : 0 < s) : (guardWord s).length ≤ 2*s := by
  unfold guardWord
  cases h : baseIndex s with
  | zero => change 2 ≤ _; omega
  | succ j =>
    have he : ¬s ≤ (Gword j).length := Nat.find_min (base_exists s)
      (show j < baseIndex s by omega)
    exact (Gword_double _).trans (by omega)

theorem block_prefix {s h : ℕ} (hh : baseIndex s < h) (a : Bool) :
    guardWord s <+: fibBlock h a := by
  cases a with
  | true => exact Gword_prefix hh.le
  | false =>
    cases h with
    | zero => omega
    | succ h => exact Gword_prefix (by omega : baseIndex s ≤ h)

theorem render_prefix {s h : ℕ} (hh : baseIndex s < h) (x : Binary) :
    render h x = [] ∨ guardWord s <+: render h x := by
  cases x with
  | nil => exact .inl rfl
  | cons a x =>
    rw [render_cons]
    exact .inr ((block_prefix hh _).trans (List.prefix_append _ _))

theorem render_small {s h : ℕ} (hs : 0 < s) (hh : h ≤ baseIndex s) (x : Binary) :
    (render h x).length ≤ 2*s*x.length := by
  have h₀ := (Gword_prefix hh).length_le.trans (guard_short hs)
  induction x with
  | nil => simp [render_nil]
  | cons a x ih =>
    rw [render_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have := (block_short h a).trans h₀
    omega

theorem fibBlock_odd (h : ℕ) (m : Bool) : ∀ a ∈ fibBlock h m, a=1 ∨ a=3 := by
  induction h generalizing m with
  | zero => cases m <;> simp [fibBlock,tile]
  | succ h ih =>
    cases m with
    | false => exact ih true
    | true =>
      intro a ha
      rw [fibBlock,List.mem_append] at ha
      exact ha.elim (ih true a) (ih false a)

end RunAppend
