module

public import Paper.Marks

@[expose] public section

/-! Elementary insertions and deletions, and the two orientations of the
Fibonacci substitution. The Boolean true denotes the marked type (0 in
the paper), and false the unmarked type (1). -/

namespace RunAppend

inductive Edits {α : Type} : ℕ → List α → List α → Prop where
  | same (x) : Edits 0 x x
  | replace (x a b y) : Edits (a.length+b.length) (x ++ (a ++ y)) (x ++ (b ++ y))
  | thenDo {x y z i j} : Edits i x y → Edits j y z → Edits (i+j) x z
  | slack {x y i j} : Edits i x y → i ≤ j → Edits j x y

namespace Edits
variable {α : Type} {x y z : List α} {i j : ℕ}

theorem symm (h : Edits i x y) : Edits i y x := by
  induction h with
  | same => exact .same _
  | replace x a b y => exact (Edits.replace x b a y).slack (by omega)
  | thenDo _ _ ih ih' => exact (ih'.thenDo ih).slack (by omega)
  | slack _ he ih => exact ih.slack he

theorem short (h : x.length+y.length ≤ i) : Edits i x y := by
  simpa only [List.nil_append,List.append_nil] using (replace [] x y []).slack h

theorem of_prefix (h : x <+: y) (he : y.length ≤ x.length+i) : Edits i x y := by
  obtain ⟨t,rfl⟩ := h
  rw [List.length_append] at he
  simpa only [List.nil_append,List.append_nil] using
    (replace x [] t []).slack (by simp; omega : ([] : List α).length+t.length ≤ i)

theorem before (h : Edits i x y) (s : List α) : Edits i (s ++ x) (s ++ y) := by
  induction h with
  | same => exact .same _
  | replace a b c d =>
    simpa only [List.append_assoc] using replace (s ++ a) b c d
  | thenDo _ _ ih ih' => exact ih.thenDo ih'
  | slack _ he ih => exact ih.slack he

theorem after (h : Edits i x y) (s : List α) : Edits i (x ++ s) (y ++ s) := by
  induction h with
  | same => exact .same _
  | replace a b c d =>
    simpa only [List.append_assoc] using replace a b c (d ++ s)
  | thenDo _ _ ih ih' => exact ih.thenDo ih'
  | slack _ he ih => exact ih.slack he

theorem join {s t : List α} (h : Edits i x y) (g : Edits j s t) :
    Edits (i+j) (x ++ s) (y ++ t) := (h.after s).thenDo (g.before y)

theorem swap_one {a : α} (h : a :: x = y ++ [a]) : Edits 2 x y := by
  have hh : Edits 1 x (a::x) := by
    simpa using (replace [] [] [a] x)
  rw [h] at hh
  exact hh.thenDo (Edits.of_prefix (List.prefix_append _ _) (by simp : (y++[a]).length ≤ y.length+1)).symm

end Edits

theorem Patch.edits {x y} (h : Patch x y) : Edits 6 x y := by
  obtain ⟨a,b,c,d,rfl,rfl,he⟩ := h
  exact (Edits.replace a b c d).slack he

abbrev Binary := List Bool

def pairs : Word → Binary
  | [] | [_] => []
  | a::b::x => (decide (a ≠ 1 ∨ b ≠ 1)) :: pairs x

def tile (e m : Bool) : Word :=
  if m then (if e then [3,1] else [1,3]) else [1,1]

def place (e : Bool) (x : Binary) : Word := x.flatMap (tile e)

def substTile (e m : Bool) : Binary :=
  if m then (if e then [true,false] else [false,true]) else [true]

def morph (e : Bool) (x : Binary) : Binary := x.flatMap (substTile e)

def encode := place false
def substF := morph true

theorem pairs_length (x : Word) : (pairs x).length = x.length/2 := by
  induction x using pairs.induct with
  | case1 | case2 => simp [pairs]
  | case3 _ _ _ ih =>
    rw [pairs,List.length_cons,List.length_cons,List.length_cons,ih]; omega

theorem pairs_prefix {x y : Word} (h : x <+: y) : pairs x <+: pairs y := by
  obtain ⟨t,rfl⟩ := h
  induction x using pairs.induct with
  | case1 | case2 => exact List.nil_prefix
  | case3 a b x ih =>
    rw [List.cons_append,List.cons_append,pairs,pairs]
    obtain ⟨s,hs⟩ := ih
    exact ⟨s,by rw [List.cons_append,hs]⟩

theorem pairs_edits {x y : Word} (h : x <+: y) (he : y.length ≤ x.length+5) :
    Edits 3 (pairs x) (pairs y) :=
  Edits.of_prefix (pairs_prefix h) (by rw [pairs_length,pairs_length]; omega)

theorem place_length (e x) : (place e x).length = 2*x.length := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    have h : (tile e a).length = 2 := by cases e <;> cases a <;> rfl
    unfold place at *
    rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons]; omega

theorem morph_length (e x) : (morph e x).length ≤ 2*x.length := by
  induction x with
  | nil => simp [morph]
  | cons a x ih =>
    have h : (substTile e a).length ≤ 2 := by cases e <;> cases a <;> decide
    unfold morph at *
    rw [List.flatMap_cons,List.length_append,List.length_cons]; omega

theorem place_append (e : Bool) (x y : Binary) : place e (x++y) = place e x ++ place e y :=
  List.flatMap_append
theorem morph_append (e : Bool) (x y : Binary) : morph e (x++y) = morph e x ++ morph e y :=
  List.flatMap_append

theorem place_switch (e : Bool) (x : Binary) : Edits 2 (place e x) (encode x) := by
  cases e with
  | false => exact (Edits.same _).slack (by decide)
  | true =>
    apply Edits.swap_one (a:=1)
    induction x with
    | nil => rfl
    | cons a x ih =>
      unfold encode place at *
      rw [List.flatMap_cons,List.flatMap_cons,List.append_assoc,←ih]
      cases a <;> rfl

theorem morph_switch (e : Bool) (x : Binary) : Edits 2 (morph e x) (substF x) := by
  cases e with
  | true => exact (Edits.same _).slack (by decide)
  | false =>
    apply Edits.swap_one (a:=true)
    induction x with
    | nil => rfl
    | cons a x ih =>
      unfold substF morph at *
      rw [List.flatMap_cons,List.flatMap_cons,List.append_assoc,←ih]
      cases a <;> rfl

end RunAppend
