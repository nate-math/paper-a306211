module

public import Paper.Stack

@[expose] public section

/-!
# Correcting the counts in a stack

A marked letter is any letter other than 1. The score of two consecutive
marks is one, or two if they agree. Along with isolation, each step
certifies a local conservation law for the number of 5s. From level 4 on,
a one-bit correction turns the transition into Pascal addition, with a
unit source on a whole interval of levels when the new leaf is C.
-/

namespace RunAppend

def charge (a b : Nat) : Nat :=
  if a = 1 ∨ b = 1 then 0 else if a = b then 2 else 1

def bonds : Word → Nat
  | [] | [_] => 0
  | a :: b :: x => charge a b + bonds (b :: x)

theorem bonds_cut (u v : Word) (l : Nat) :
    bonds (u ++ l :: v) = bonds (u ++ [l]) + bonds (l :: v) := by
  induction u with
  | nil => simp [bonds]
  | cons a u ih =>
    cases u with
    | nil => simp [bonds]
    | cons b t =>
      simp only [List.cons_append, bonds]
      simp only [List.cons_append] at ih
      omega

theorem bonds_pair (u v : Word) (l r : Nat) :
    bonds ((u ++ [l]) ++ (r :: v)) =
      bonds (u ++ [l]) + bonds (r :: v) + charge l r := by
  rw [List.append_assoc, List.singleton_append, bonds_cut, bonds]; omega

def deep : Head → Bool
  | .h0 | .h1 => false
  | _ => true

def initialMark (h : Head) : Int :=
  match h with
  | .od | .h5 | .h1 | .h2 => 1
  | _ => 0

def endCost (t : Tag) : Int :=
  match t with
  | .b | .e => 1
  | .d => -1
  | _ => 0

def cost (q : Cut) : Int :=
  (q.insert.length : Int) - q.right - (if q.left then 1 else 0)

/-- A certificate that joins do not erase 5s or create bonds in deep rows. -/
def intact (h : Head) (ta : Tag) (q : Cut) :=
  decide (q.insert.length ≤ 3 ∧ q.insert.count 5 ≤ 1 ∧
    (tracked h = true → cost q + 2*(q.insert.count 5 : Int) =
      -1 + endCost ta + initialMark h.next)) &&
  ta.pieces.all (fun a => h.next.pieces.all (fun b =>
    let (l,s) := a
    let (r,t) := b
    let w := join q s t
    decide (q.right ≤ t.length ∧ s ≠ []) &&
    w.count 5 == s.count 5 + t.count 5 + q.insert.count 5 &&
    (!deep h || decide (bonds (l :: (w ++ [r])) ≤ bonds (l::s) + bonds (t++[r])))))

theorem intact_join {x y : Word} {h : Head} {ta tb : Tag} {q : Cut}
    (hx : ok h ta x = true) (hy : ok h.next tb y = true)
    (hi : intact h ta q = true) :
    (join q x y).count 5 = x.count 5 + y.count 5 + q.insert.count 5 ∧
    (deep h = true → bonds (join q x y) ≤ bonds x + bonds y) := by
  obtain ⟨l,s,u,hm,rfl⟩ := find_end ((Bool.and_eq_true _ _).mp hx).2
  obtain ⟨r,t,v,hn,rfl⟩ := find_start ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hy).1).2
  have hq := List.all_eq_true.mp
    (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hi).2 (l,s) hm) (r,t) hn
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq
  obtain ⟨⟨⟨ht,hs⟩,hf⟩,hb⟩ := hq
  rw [join_local q (u++[l]) s t (r::v) hs ht]
  constructor
  · simp only [List.count_append]; omega
  · intro hd
    simp only [hd, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hb
    rw [List.append_assoc u [l] s,List.singleton_append,bonds_cut u s l,bonds_cut t v r]
    rw [List.append_assoc, List.append_assoc, List.singleton_append,bonds_cut u]
    change _ + bonds ((l :: join q s t) ++ r :: v) ≤ _
    rw [bonds_cut (l :: join q s t)]
    simp only [List.cons_append] at *
    omega

/-- Which orientation of a 3-ending row receives the correction? -/
def bit (z : Leaf) (h : Head) (t : Tag) : Nat :=
  if t == .b && (match h with
      | .h4 | .ev => z != .A && z != .D
      | .h5 | .od => z == .A || z == .D
      | _ => false) then 1 else 0

def born (z : Leaf) : Nat := if z = .C then 1 else 0

/-- The correction to the five-count beyond the retained rows. -/
def cap (z : Leaf) (i : Nat) : Nat :=
  match z with
  | .C => if i < 3 then 1 else 0
  | .D | .E => if i = 0 then 1 else 0
  | _ => 0

def concord (h : Head) (z z' : Leaf) (ta tb : Tag) (q : Cut) : Prop :=
  tracked h = true →
   q.insert.count 5 + bit z' h tb =
     bit z h ta + bit z h.next tb + born z'

instance (h : Head) (z z' : Leaf) (ta tb : Tag) (q : Cut) :
    Decidable (concord h z z' ta tb q) := by unfold concord; infer_instance

/-- Lookup for the next cut. Defaults outside the reachable cases do not matter.
Each trace step checks the table entry as well as the two local joins. -/
def nextCut (h : Head) (t : Tag) (q : Cut) : Cut :=
  match h with
  | .h0 | .h1 => plain
  | .h2 => match t with
    | .a => X [4] | .c => X [2] | .d => X [5] | _ => plain
  | .h3 => match t with
    | .a => X [5] | .c => X [3] | .d => X [3,1,1] | _ => U [1]
  | .h4 | .ev => match t with
    | .a => if q = plain then plain else T [5]
    | .b => if q = X [5] then U [] else V [3]
    | .c => T [3]
    | .d => Z [3]
    | .e => V [3]
  | .h5 | .od => match t with
    | .a => if q = U [] then X [5] else U [1,1]
    | .b => if q = plain then plain else U [1]
    | .c => Z []
    | .d => X [3,1,1]
    | .e => plain

/-- Retain the checks for every step of the certificate. -/
inductive Trace : Head → Cut → List Tag → Leaf → List Tag → Leaf → Prop where
  | step {h : Head} {q q' : Cut} {t : Tag} {ts : List Tag}
      {z : Leaf} {extra : List Tag} {z' : Leaf}
      (law : lawOK h t q q' = true)
      (pick : nextCut h t q = q')
      (hi : intact h t q = true)
      (bal : concord h z z' t (top ts z) q)
      (tail : Trace h.next q' ts z extra z') :
      Trace h q (t::ts) z extra z'
  | stop {q : Cut} {z : Leaf} {extra : List Tag} {z' : Leaf}
      (ok : fits .ev (join q z.word (R z.word)) extra z' = true)
      (caseOK : (z = .A ∧ q = U [1,1] ∧ extra = [] ∧ z' = .B) ∨
        (z = .B ∧ q = plain ∧ extra = [.b,.a] ∧ z' = .A) ∨
        (z = .B ∧ q = U [1] ∧ extra = [] ∧ z' = .C) ∨
        (z = .C ∧ q = X [5] ∧ extra = [.a,.b] ∧ z' = .D) ∨
        (z = .D ∧ q = U [1] ∧ extra = [] ∧ z' = .E) ∨
        (z = .E ∧ q = Z [] ∧ extra = [.e,.a] ∧ z' = .A)) :
      Trace .ev q [] z extra z'

theorem Trace.loop {h : Head} {q q' : Cut} {u v : Tag} {ts : List Tag}
    {z : Leaf} {extra : List Tag} {z' : Leaf}
    (hcycle : h.next.next = h)
    (law1 : lawOK h u q q' = true)
    (law2 : lawOK h.next v q' q = true)
    (pick1 : nextCut h u q = q')
    (pick2 : nextCut h.next v q' = q)
    (hi1 : intact h u q = true)
    (hi2 : intact h.next v q' = true)
    (bal1 : concord h z z' u v q)
    (bal2 : concord h.next z z' v u q')
    (bal3 : concord h.next z z' v (top ts z) q')
    (ih : Trace h q ts z extra z') (n : Nat) :
    Trace h q (rep n u v ts) z extra z' := by
  induction n with
  | zero => exact ih
  | succ n hyp =>
    apply Trace.step law1 pick1 hi1 bal1
    apply Trace.step law2 pick2 hi2
    · cases n
      · exact bal3
      · exact bal2
    · rw [hcycle]; exact hyp

open Tag Head
theorem topB (s : Nat) : top (rep s a b []) .B = a := by cases s <;> rfl

local macro "balance" : tactic =>
  `(tactic| (intro hh; first | contradiction | rfl | (rw [topB]; rfl) | (generalize top _ _ = tp; cases tp <;> rfl)))

local macro "move " q:term : tactic =>
  `(tactic| apply Trace.step (q' := $q) (by decide) rfl (by decide) (by balance))

local macro "cycle " q:term : tactic =>
  `(tactic| apply Trace.loop (q' := $q) rfl (by decide) (by decide) (by rfl) (by rfl) (by decide) (by decide) (by decide) (by decide) (by balance))

local macro "finishLeaf" : tactic =>
  `(tactic| exact Trace.stop (by decide) (by decide))

private theorem postA (s : Nat) :
    Trace ev (X [3,1,1]) (e :: rep s a b [a]) .A [] .B := by
  move (V [3])
  rw [turn]
  move (U [1,1])
  cycle (V [3])
  finishLeaf

private theorem passA (m s : Nat) :
    Trace h0 plain (State.A m s).rows .A [] .B := by
  simp only [State.rows,rep]
  move plain
  move plain
  cases m with
  | zero =>
    move (X [2])
    move (X [3,1,1])
    move (V [3])
    rw [turn]
    move (U [1,1])
    cycle (V [3])
    finishLeaf
  | succ m =>
    move (X [4])
    move (U [1])
    cases m with
    | zero =>
      move (T [3])
      move (X [3,1,1])
      exact postA s
    | succ m =>
      move (T [5])
      move (U [1])
      cycle (T [5])
      move (T [3])
      move (X [3,1,1])
      exact postA s

private theorem passB0 (s : Nat) :
    Trace h0 plain (State.B 0 s).rows .B [] .C := by
  move plain
  move plain
  move (X [5])
  move (U [1])
  move (T [5])
  move (U [1])
  cycle (T [5])
  finishLeaf

private theorem postB (s : Nat) :
    Trace ev plain (rep (s+1) a b []) .B [b,a] .A := by
  cycle plain
  finishLeaf

private theorem passB (m s : Nat) :
    Trace h0 plain (State.B (m+1) s).rows .B [b,a] .A := by
  move plain
  move plain
  move plain
  cases m with
  | zero =>
    move (X [3])
    move (Z [3])
    move plain
    exact postB s
  | succ m =>
    move (X [5])
    move (U [])
    cases m with
    | zero =>
      move (Z [])
      move (Z [3])
      move plain
      exact postB s
    | succ m =>
      move (X [5])
      rw [← turn]
      cycle (U [])
      move (U [])
      move (Z [])
      move (Z [3])
      move plain
      exact postB s

private theorem passC (s : Nat) :
    Trace h0 plain (State.C s).rows .C [a,b] .D := by
  move plain
  move plain
  move plain
  move (X [5])
  move (U [])
  rw [turn]
  move (X [5])
  cycle (U [])
  finishLeaf

private theorem passD (s : Nat) :
    Trace h0 plain (State.D s).rows .D [] .E := by
  move plain
  move plain
  move (X [4])
  move (U [1])
  move (T [5])
  move (U [1])
  cycle (T [5])
  finishLeaf

private theorem passE (s : Nat) :
    Trace h0 plain (State.E s).rows .E [e,a] .A := by
  move plain
  move plain
  move plain
  move (X [5])
  move (U [])
  move (X [5])
  rw [← turn]
  cycle (U [])
  move (U [])
  move (Z [])
  finishLeaf

theorem all_trace (st : State) :
    Trace h0 plain st.rows st.leaf st.extra st.next.leaf := by
  cases st with
  | A m s => exact passA m s
  | B m s => cases m with
    | zero => exact passB0 s
    | succ m => exact passB m s
  | C s => exact passC s
  | D s => exact passD s
  | E s => exact passE s

end RunAppend
