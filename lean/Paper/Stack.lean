import Std

/-!
# The five symbols of OEIS A306211

This file is self-contained with Lean 4.36.0 and its standard library.
Run `lean -DwarningAsError=true Paper/Stack.lean`. The audit
prints theorem statements and the axioms on which the proofs depend.

A. D. Skovgaard's sequence starts with the one-letter word [1]. Each new
generation appends the list of lengths of all maximal constant runs of the
current word. On 29 January 2019, Peter Kagey conjectured an upper bound of
5 and N. J. A. Sloane conjectured that every positive integer occurs.

In the namespace `RunAppend`, `W` is the generation, starting at `W 1`.
`R` scans maximal constant runs. `term` uses one-based indexing.
* `limit_value` shows that any generation reaching position i gives term i.
* `term_bound` proves Kagey's bound for every positive index.
* `infinitely_often_iff` says exactly 1, 2, 3, 4, 5 occur arbitrarily far out.
* `first_positions` locates the first occurrence of each of the five symbols.
* `four_iff` and `ending_block` describe the final symbols of generations.
* `even_differences` gives exact fourth differences of two symbol counts.

The separate note "Why the sixth symbol never appears" explains the stack
invariant, the joins and the source of the doubling pattern.

Sequence and contributors at https://oeis.org/A306211
See also https://oeis.org/A306333 and https://oeis.org/A323479
OEIS material is copyright The OEIS Foundation Inc. and its contributors.
Adapted material is shared under https://creativecommons.org/licenses/by-sa/4.0/
Prepared by OpenAI Codex on 27 December 2026.
-/

-- Runs.lean

/-!
Run-length encoding and the local calculation at a join.
Only Lean's standard library is used. Words are lists of natural numbers.
-/

namespace RunAppend

abbrev Word := List Nat

/-- The unfinished run consists of k copies of a. -/
def scan (a k : Nat) : Word → Word
  | [] => [k]
  | b :: bs =>
    if b = a then scan a (k+1) bs else k :: scan b 1 bs

/-- Replace each maximal constant block by its length. -/
def R : Word → Word
  | [] => []
  | a :: as => scan a 1 as

/-- Generation zero is empty. Generation one is [1]. -/
def W : Nat → Word
  | 0 => []
  | 1 => [1]
  | n+2 => let x := W (n+1); x ++ R x

theorem W_step (n : Nat) : W (n+2) = W (n+1) ++ R (W (n+1)) := by
  rw [W]

private theorem scan_append (a k : Nat) (x y : Word)
    (h : (a::x).getLast? ≠ y.head?) :
    scan a k (x ++ y) = scan a k x ++ R y := by
  induction x generalizing a k with
  | nil =>
    cases y with
    | nil => simp [R]
    | cons b bs =>
      have hba : b ≠ a := by intro e; subst b; exact h rfl
      simp [scan, R, hba]
  | cons b bs ih =>
    have h' : (b::bs).getLast? ≠ y.head? := by simpa using h
    by_cases ba : b = a
    · subst b
      simp only [List.cons_append, scan, ↓reduceIte]
      exact ih _ _ h'
    · simp only [List.cons_append, scan, ba, ↓reduceIte]
      rw [ih b 1 h']

theorem R_split (x y : Word) (h : x.getLast? ≠ y.head?) :
    R (x ++ y) = R x ++ R y := by
  cases x with
  | nil => rfl
  | cons a xs => exact scan_append a 1 xs y h

/-- A join can drop one symbol on the left and a short prefix on the right.
It can insert a short word between the remaining parts. -/
structure Cut where
  left : Bool
  right : Nat
  insert : Word
  deriving Repr, DecidableEq

def keep (q : Cut) (x : Word) := if q.left then x.dropLast else x

def join (q : Cut) (x y : Word) : Word :=
  keep q x ++ (q.insert ++ y.drop q.right)

def plain : Cut := ⟨false,0,[]⟩
def U (s : Word) : Cut := ⟨false,1,s⟩
def X (s : Word) : Cut := ⟨true,1,s⟩
def Z (s : Word) : Cut := ⟨true,0,s⟩
def T (s : Word) : Cut := ⟨true,2,s⟩
def V (s : Word) : Cut := ⟨false,2,s⟩

theorem join_plain (x y : Word) : join plain x y = x ++ y := rfl

theorem join_local (q : Cut) (u s t v : Word)
    (hs : s ≠ []) (ht : q.right ≤ t.length) :
    join q (u ++ s) (t ++ v) = u ++ join q s t ++ v := by
  unfold join keep
  rw [List.drop_append_of_le_length ht, List.dropLast_append_of_ne_nil hs]
  split <;> simp only [List.append_assoc]

/-- A piece specifies a guard symbol and the runs between it and the join. -/
abbrev Piece := Nat × Word

def compatible (l r : Nat) (m : Word) : Bool :=
  m != [] && m.head? != some l && m.getLast? != some r

/-- A local certificate for moving a join through the run transform. -/
def localCheck (q q' : Cut) (a b : Piece) : Bool :=
  let (l,s) := a
  let (r,t) := b
  let m := join q s t
  s != [] && t != [] &&
  s.head? != some l && t.getLast? != some r &&
  decide (q.right ≤ t.length) &&
  R s != [] && decide (q'.right ≤ (R t).length) &&
  compatible l r m && R m == join q' (R s) (R t)

private theorem R_three (u z v : Word) (l r : Nat)
    (hu : u.getLast? = some l) (hv : v.head? = some r)
    (hz : compatible l r z = true) :
    R (u ++ z ++ v) = R u ++ R z ++ R v := by
  simp only [compatible, Bool.and_eq_true, bne_iff_ne] at hz
  obtain ⟨⟨hne,h1⟩,h2⟩ := hz
  have hh : (u ++ z).getLast? ≠ v.head? := by
    rw [hv, List.getLast?_append]
    cases z with
    | nil => contradiction
    | cons a x => cases x <;> simpa using h2
  rw [R_split _ _ hh, R_split _ _ (by rw [hu]; exact Ne.symm h1)]

theorem checked_join (q q' : Cut) (s t u v : Word) (l r : Nat)
    (hu : u.getLast? = some l) (hv : v.head? = some r)
    (check : localCheck q q' (l,s) (r,t) = true) :
    R (join q (u ++ s) (t ++ v)) =
      join q' (R (u ++ s)) (R (t ++ v)) := by
  simp only [localCheck, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
    beq_iff_eq] at check
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs, _⟩, hs₁⟩, ht₁⟩, ht⟩, hs'⟩, ht'⟩, hc⟩, he⟩ := check
  rw [join_local q u s t v hs ht, R_three _ _ _ _ _ hu hv hc, he,
      R_split u s (by rw [hu]; exact Ne.symm hs₁),
      R_split t v (by rw [hv]; exact ht₁), join_local q' _ _ _ _ hs' ht']

end RunAppend

-- Profile.lean

/-! A row keeps its left profile and inherits the next row's right profile. -/

namespace RunAppend

inductive Head where
  | h0 | h1 | h2 | h3 | h4 | h5 | ev | od
  deriving DecidableEq, Repr

def Head.next : Head → Head
  | .h0 => .h1 | .h1 => .h2 | .h2 => .h3 | .h3 => .h4
  | .h4 => .h5 | .h5 => .ev | .ev => .od | .od => .ev

/-- Each pair (r,t) permits a prefix t ++ [r]. -/
def Head.pieces : Head → List Piece
  | .h0 => [(2,[1,1])]
  | .h1 => [(1,[2,2])]
  | .h2 => [(1,[2])]
  | .h3 => [(4,[1])]
  | .h4 => [(3,[1,1])]
  | .h5 => [(5,[2,1])]
  | .ev => [(3,[1,1,1])]
  | .od => [(3,[3,1]),(5,[3,1])]

/-- Letters a,b,c,d,e encode (last digit, length of last run)
as 13,31,11,14,41 respectively. -/
inductive Tag where
  | a | b | c | d | e
  deriving DecidableEq, Repr

def Tag.last : Tag → Nat
  | .b => 3 | .e => 4 | _ => 1

/-- Each pair (l,s) permits a suffix l :: s. -/
def Tag.pieces : Tag → List Piece
  | .a => [2,3,4,5].map (fun l => (l,[1,1,1]))
  | .b => [(1,[3])]
  | .c => [2,3,4,5].map (fun l => (l,[1]))
  | .d => [2,3,4,5].map (fun l => (l,[1,1,1,1]))
  | .e => [(1,[4])]

def valid (x : Word) := x.all (fun z => decide (1 ≤ z ∧ z ≤ 5))

def starts (h : Head) (x : Word) : Bool :=
  h.pieces.any (fun p => x.take (p.2.length+1) == p.2 ++ [p.1])

def ends (t : Tag) (x : Word) : Bool :=
  t.pieces.any (fun p => x.reverse.take (p.2.length+1) == (p.1::p.2).reverse)

def ok (h : Head) (t : Tag) (x : Word) : Bool :=
  decide (10 ≤ x.length) && valid x && starts h x && ends t x

def check (h : Head) (t : Tag) (q q' : Cut) : Bool :=
  decide (q.right ≤ 2) && valid q.insert &&
    t.pieces.all (fun a => h.pieces.all (fun b => localCheck q q' a b))

private theorem front_len (h : Head) :
    ∀ p ∈ h.pieces, p.2.length+1 ≤ 4 := by
  cases h <;> decide

private theorem back_len (t : Tag) :
    ∀ p ∈ t.pieces, p.2.length+1 ≤ 5 := by
  cases t <;> decide

theorem find_end {x : Word} {t : Tag} (hx : ends t x = true) :
    ∃ l s u, (l,s) ∈ t.pieces ∧ x = u ++ [l] ++ s := by
  obtain ⟨⟨l,s⟩,hm,he⟩ := List.any_eq_true.mp hx
  have he' : x.reverse.take (s.length+1) = (l::s).reverse := eq_of_beq he
  have he'' := List.take_append_drop (s.length+1) x.reverse
  rw [he'] at he''
  refine ⟨l,s,(x.reverse.drop (s.length+1)).reverse,hm,?_⟩
  have eq := congrArg List.reverse he''
  simpa only [List.reverse_append, List.reverse_reverse, List.append_assoc,
    List.singleton_append] using eq.symm

theorem find_start {x : Word} {h : Head} (hx : starts h x = true) :
    ∃ r t v, (r,t) ∈ h.pieces ∧ x = t ++ r :: v := by
  obtain ⟨⟨r,t⟩,hm,he⟩ := List.any_eq_true.mp hx
  have he' : x.take (t.length+1) = t ++ [r] := eq_of_beq he
  have he'' := List.take_append_drop (t.length+1) x
  rw [he'] at he''
  exact ⟨r,t,_,hm,by simpa only [List.append_assoc, List.singleton_append] using he''.symm⟩

theorem ok_last {x : Word} {h : Head} {ta : Tag} (hx : ok h ta x = true) :
    x.getLast? = some ta.last := by
  obtain ⟨l,s,u,hm,rfl⟩ := find_end (Bool.and_eq_true _ _ |>.mp hx).2
  have hlast : ∀ p ∈ ta.pieces, p.2.getLast? = some ta.last := by cases ta <;> decide
  have g : s.getLast? = some ta.last := hlast (l,s) hm
  rw [List.getLast?_append,g]; rfl

theorem ok_valid {x : Word} {h : Head} {ta : Tag} (hx : ok h ta x = true) :
    valid x = true := by
  simp only [ok,Bool.and_eq_true] at hx
  exact hx.1.1.2

theorem ok_join {x y : Word} {h h' : Head} {ta tb : Tag} {q q' : Cut}
    (hx : ok h ta x = true) (hy : ok h' tb y = true)
    (law : check h' ta q q' = true) :
    ok h tb (join q x y) = true ∧
      R (join q x y) = join q' (R x) (R y) := by
  simp only [ok, check, Bool.and_eq_true, decide_eq_true_eq] at hx hy law ⊢
  obtain ⟨⟨⟨xl,xv⟩,xs⟩,xe⟩ := hx
  obtain ⟨⟨⟨yl,yv⟩,ys⟩,ye⟩ := hy
  obtain ⟨⟨qr,qv⟩,qcheck⟩ := law
  have kl : 9 ≤ (keep q x).length := by
    unfold keep; split
    · rw [List.length_dropLast]; omega
    · omega
  have dl : 8 ≤ (y.drop q.right).length := by rw [List.length_drop]; omega
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · simp only [join, List.length_append]; omega
  · unfold valid at *
    rw [List.all_eq_true] at xv yv qv ⊢
    intro z hz
    simp only [join,List.mem_append] at hz
    rcases hz with hz | hz | hz
    · apply xv
      unfold keep at hz
      split at hz
      · exact (List.dropLast_sublist x).subset hz
      · exact hz
    · exact qv z hz
    · exact yv _ (List.mem_of_mem_drop hz)
  · obtain ⟨p,hm,he⟩ := List.any_eq_true.mp xs
    have ls := front_len h p hm
    apply List.any_eq_true.mpr
    refine ⟨p,hm,?_⟩
    unfold join
    rw [List.take_append_of_le_length (by omega)]
    have eq : (keep q x).take (p.2.length+1) = x.take (p.2.length+1) := by
      unfold keep; split
      · rw [List.dropLast_eq_take,List.take_take,Nat.min_eq_left (by omega)]
      · rfl
    rw [eq]; exact he
  · obtain ⟨p,hm,he⟩ := List.any_eq_true.mp ye
    have ls := back_len tb p hm
    apply List.any_eq_true.mpr
    refine ⟨p,hm,?_⟩
    have ll : p.2.length+1 ≤ (y.drop q.right).reverse.length := by
      rw [List.length_reverse]; omega
    unfold join
    rw [← List.append_assoc, List.reverse_append, List.take_append_of_le_length ll,
        List.reverse_drop,List.take_take,Nat.min_eq_left (by omega)]
    exact he
  · obtain ⟨l,s,u,hm,rfl⟩ := find_end xe
    obtain ⟨r,t,v,hn,rfl⟩ := find_start ys
    exact checked_join q q' s t (u ++ [l]) (r::v) l r List.getLast?_concat rfl
      (List.all_eq_true.mp (List.all_eq_true.mp qcheck (l,s) hm) (r,t) hn)

end RunAppend

-- Rare.lean

/-! In the deep rows a 4 can occur only at the end and a 2 only at
the start of row 5. This makes the fourth differences particularly simple. -/
namespace RunAppend

def tracked : Head → Bool
  | .h4 | .h5 | .ev | .od => true
  | _ => false

def num2 (h : Head) : Nat := if h = .h5 then 1 else 0
def num4 (t : Tag) : Nat := if t = .e then 1 else 0

def rare (h : Head) (t : Tag) (x : Word) : Bool :=
  !tracked h || (x.count 2 == num2 h && x.count 4 == num4 t)

def guardOK (h : Head) (t : Tag) (q : Cut) : Bool :=
  !tracked h ||
    (tracked h.next && (t != .e || q.left) &&
     q.insert.count 2 == 0 && q.insert.count 4 == 0 &&
     h.next.pieces.all (fun p =>
       let k := p.2 ++ [p.1]
       decide (q.right ≤ k.length) &&
       (k.take q.right).count 2 == num2 h.next &&
       (k.take q.right).count 4 == 0))

theorem rare_join {x y : Word} {h : Head} {ta tb : Tag} {q : Cut}
    (hx : ok h ta x = true) (hy : ok h.next tb y = true)
    (rx : rare h ta x = true) (ry : rare h.next tb y = true)
    (hg : guardOK h ta q = true) :
    rare h tb (join q x y) = true := by
  by_cases ht : tracked h = true
  · simp only [guardOK,ht,Bool.not_true,Bool.false_or,Bool.and_eq_true,
      beq_iff_eq] at hg
    obtain ⟨⟨⟨⟨ht',hq⟩,hi₂⟩,hi₄⟩,hg⟩ := hg
    simp only [rare,ht,ht',Bool.not_true, Bool.false_or,Bool.and_eq_true,
      beq_iff_eq] at rx ry ⊢
    have hk : (keep q x).count 2 = num2 h ∧ (keep q x).count 4 = 0 := by
      obtain ⟨u,hu⟩ := List.getLast?_eq_some_iff.mp (ok_last hx)
      rw [hu] at rx ⊢
      unfold keep
      cases ta <;> cases hl : q.left <;>
        simp [hl,Tag.last,num4,List.count_append] at rx hq ⊢ <;> omega
    simp only [ok,Bool.and_eq_true] at hy
    obtain ⟨r,t,v,hm,hv⟩ := find_start hy.1.2
    have hv' : y = (t ++ [r]) ++ v := by simpa using hv
    have htaken := List.all_eq_true.mp hg (r,t) hm
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at htaken
    have eq : y.take q.right = (t ++ [r]).take q.right := by
      rw [hv', List.take_append_of_le_length htaken.1.1]
    have hd : (y.drop q.right).count 2 = 0 ∧ (y.drop q.right).count 4 = num4 tb := by
      have hc (z : Nat) := congrArg (List.count z) (List.take_append_drop q.right y)
      have h₂ := hc 2
      have h₄ := hc 4
      rw [List.count_append,eq,htaken.1.2] at h₂
      rw [List.count_append,eq,htaken.2] at h₄
      omega
    simp only [join,List.count_append,hk.1,hk.2,hd.1,hd.2,hi₂,hi₄]
    omega
  · simp [rare, ht]

end RunAppend

-- Stack.lean

/-! A finite description of a stack of successive run transforms. -/
namespace RunAppend

inductive Leaf where
  | A | B | C | D | E
  deriving DecidableEq, Repr

def Leaf.word : Leaf → Word
  | .A => [1,1,1,3,1,1,1,3,1,3]
  | .B => [1,1,1,3,1,1,1,3,1,3,1,1,1,3,1,1,1]
  | .C => [1,1,1,3,1,1,1,3,1,3,1,1,1,3,1,1,1,1,1,3,1,1,1,3,1,3]
  | .D => [1,1,1,3,1,1,1,1,1,5,1,5,1]
  | .E => [1,1,1,3,1,1,1,1,1,5,1,5,1,1,1,5,1,1,1,1]

def Leaf.tag : Leaf → Tag
  | .A => .b | .B => .a | .C => .b | .D => .c | .E => .d

def top (ts : List Tag) (z : Leaf) := ts.headD z.tag

def fits (h : Head) (x : Word) (ts : List Tag) (z : Leaf) : Bool :=
  match ts with
  | [] => h == .ev && x == z.word
  | t :: rest => (ok h t x && rare h t x) && fits h.next (R x) rest z

theorem fits_profile {h : Head} {x : Word} {ts : List Tag} {z : Leaf}
    (hx : fits h x ts z = true) :
    (ok h (top ts z) x && rare h (top ts z) x) = true := by
  cases ts with
  | nil =>
    simp only [fits, Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    cases z <;> decide
  | cons t ts => exact (Bool.and_eq_true _ _ |>.mp hx).1

theorem fits_ok {h : Head} {x : Word} {ts : List Tag} {z : Leaf}
    (hx : fits h x ts z = true) : ok h (top ts z) x = true :=
  (Bool.and_eq_true _ _ |>.mp (fits_profile hx)).1

def lawOK (h : Head) (t : Tag) (q q' : Cut) :=
  check h.next t q q' && guardOK h t q

/-- In the new stack the terminal symbols move up one level. The frontier
can extend by two levels, recorded by the list extra. -/
def shift (ts : List Tag) (z : Leaf) (extra : List Tag) : List Tag :=
  match ts with
  | [] => extra
  | _::rest => rest ++ z.tag :: extra

def Pass (h : Head) (q : Cut) (ts : List Tag) (z : Leaf)
    (extra : List Tag) (z' : Leaf) : Prop :=
  ∀ x, fits h x ts z = true →
    fits h (join q x (R x)) (shift ts z extra) z' = true

theorem Pass.step {h : Head} {q q' : Cut} {t : Tag} {ts : List Tag}
    {z : Leaf} {extra : List Tag} {z' : Leaf}
    (law : lawOK h t q q' = true)
    (ih : Pass h.next q' ts z extra z') :
    Pass h q (t::ts) z extra z' := by
  intro x hx
  simp only [fits, Bool.and_eq_true] at hx
  obtain ⟨hl,hg⟩ := Bool.and_eq_true _ _ |>.mp law
  obtain ⟨ho,he⟩ := ok_join hx.1.1 (fits_ok hx.2) hl
  have hr := rare_join hx.1.1 (fits_ok hx.2) hx.1.2
    (Bool.and_eq_true _ _ |>.mp (fits_profile hx.2)).2 hg
  have hh : shift (t::ts) z extra = top ts z :: shift ts z extra := by
    cases ts <;> rfl
  rw [hh, fits, Bool.and_eq_true, he]
  exact ⟨(Bool.and_eq_true _ _).mpr ⟨ho,hr⟩, ih (R x) hx.2⟩

theorem Pass.stop {q : Cut} {z : Leaf} {extra : List Tag} {z' : Leaf}
    (leaf : fits .ev (join q z.word (R z.word)) extra z' = true) :
    Pass .ev q [] z extra z' := by
  intro x hx
  have : x = z.word := eq_of_beq (Bool.and_eq_true _ _ |>.mp hx).2
  subst x; exact leaf

/-- Prepend n copies of the ordered pair u,v. -/
def rep : Nat → Tag → Tag → List Tag → List Tag
  | 0, _, _, rest => rest
  | n+1, u, v, rest => u :: v :: rep n u v rest

theorem rep_append (n : Nat) (u v : Tag) (s t : List Tag) :
    rep n u v s ++ t = rep n u v (s ++ t) := by
  induction n <;> simp_all [rep]

theorem rep_right (n : Nat) (u v : Tag) (s : List Tag) :
    rep n u v (u::v::s) = rep (n+1) u v s := by
  induction n <;> simp_all only [rep]

theorem Pass.loop {h : Head} {q q' : Cut} {u v : Tag} {ts : List Tag}
    {z : Leaf} {extra : List Tag} {z' : Leaf}
    (hcycle : h.next.next = h)
    (law1 : lawOK h u q q' = true)
    (law2 : lawOK h.next v q' q = true)
    (ih : Pass h q ts z extra z') (n : Nat) :
    Pass h q (rep n u v ts) z extra z' := by
  induction n with
  | zero => exact ih
  | succ n hyp =>
    exact Pass.step law1 (Pass.step law2 (by rw [hcycle]; exact hyp))

end RunAppend

-- State.lean

/-! Two counters suffice to describe arbitrarily high stacks. -/
namespace RunAppend
open Tag

inductive State where
  | A (m s : Nat)
  | B (m s : Nat)
  | C (s : Nat)
  | D (s : Nat)
  | E (s : Nat)
  deriving DecidableEq, Repr

def State.leaf : State → Leaf
  | .A .. => .A
  | .B .. => .B
  | .C .. => .C
  | .D .. => .D
  | .E .. => .E

def State.rows : State → List Tag
  | .A m s => rep (m+1) a b (c::d::e::rep s a b [a])
  | .B m s => b::rep m a b (c::d::e::rep (s+1) a b [])
  | .C s => c::d::e::rep (s+1) a b [a]
  | .D s => d::e::rep (s+3) a b []
  | .E s => e::rep (s+3) a b [c]

def State.next : State → State
  | .A m s => .B m s
  | .B 0 s => .C s
  | .B (m+1) s => .A m (s+2)
  | .C s => .D s
  | .D s => .E s
  | .E s => .A (s+2) 0

def State.extra : State → List Tag
  | .B (_+1) _ => [b,a]
  | .C _ => [a,b]
  | .E _ => [e,a]
  | _ => []

def holds (st : State) (x : Word) := fits .h0 x st.rows st.leaf

theorem State.shift_next (st : State) :
    shift st.rows st.leaf st.extra = st.next.rows := by
  cases st with
  | A m s =>
    change (b :: rep m a b (c::d::e::rep s a b [a])) ++ [b] = _
    rw [List.cons_append, rep_append]
    simp only [List.cons_append,rep_append]
    rw [List.nil_append, rep_right]
    rfl
  | B m s =>
    cases m with
    | zero =>
      change (c::d::e::rep (s+1) a b []) ++ [a] = _
      simp only [List.cons_append,rep_append]; rfl
    | succ m =>
      change (rep (m+1) a b (c::d::e::rep (s+1) a b [])) ++ [a,b,a] = _
      simp only [rep_append, List.cons_append,List.nil_append]
      rw [rep_right]; rfl
  | C s =>
    change (d::e::rep (s+1) a b [a]) ++ [b,a,b] = _
    simp only [List.cons_append,rep_append,List.nil_append]
    rw [rep_right,rep_right]; rfl
  | D s =>
    change (e::rep (s+3) a b []) ++ [c] = _
    simp only [List.cons_append,rep_append]; rfl
  | E s =>
    change (rep (s+3) a b [c]) ++ [d,e,a] = _
    rw [rep_append]; rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem start : holds (.A 0 0) (W 12) = true := by decide +kernel

end RunAppend

-- Closure.lean

/-!
The transition certificate. Every single step is checked by reducing the
local identities at the join. Each loop stands for any number of row pairs.
-/
namespace RunAppend
open Tag Head

theorem turn (n : Nat) (u v : Tag) (tail : List Tag) :
    rep n u v (u :: tail) = u :: rep n v u tail := by
  induction n <;> simp_all only [rep]

local macro "move " q:term : tactic =>
  `(tactic| apply Pass.step (q' := $q) (by decide))

local macro "cycle " q:term : tactic =>
  `(tactic| apply Pass.loop (q' := $q) rfl (by decide) (by decide))

local macro "finishLeaf" : tactic =>
  `(tactic| exact Pass.stop (by decide))

private theorem postA (s : Nat) :
    Pass ev (X [3,1,1]) (e :: rep s a b [a]) .A [] .B := by
  move (V [3])
  rw [turn]
  move (U [1,1])
  cycle (V [3])
  finishLeaf

private theorem passA (m s : Nat) :
    Pass h0 plain (State.A m s).rows .A [] .B := by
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
    Pass h0 plain (State.B 0 s).rows .B [] .C := by
  move plain
  move plain
  move (X [5])
  move (U [1])
  move (T [5])
  move (U [1])
  cycle (T [5])
  finishLeaf

private theorem postB (s : Nat) :
    Pass ev plain (rep (s+1) a b []) .B [b,a] .A := by
  cycle plain
  finishLeaf

private theorem passB (m s : Nat) :
    Pass h0 plain (State.B (m+1) s).rows .B [b,a] .A := by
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
    Pass h0 plain (State.C s).rows .C [a,b] .D := by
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
    Pass h0 plain (State.D s).rows .D [] .E := by
  move plain
  move plain
  move (X [4])
  move (U [1])
  move (T [5])
  move (U [1])
  cycle (T [5])
  finishLeaf

private theorem passE (s : Nat) :
    Pass h0 plain (State.E s).rows .E [e,a] .A := by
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

theorem all_pass (st : State) :
    Pass h0 plain st.rows st.leaf st.extra st.next.leaf := by
  cases st with
  | A m s => exact passA m s
  | B m s => cases m with
    | zero => exact passB0 s
    | succ m => exact passB m s
  | C s => exact passC s
  | D s => exact passD s
  | E s => exact passE s

theorem advance (st : State) (x : Word) (hx : holds st x = true) :
    holds st.next (x ++ R x) = true := by
  have step := all_pass st x hx
  rw [st.shift_next, join_plain] at step
  exact step

end RunAppend

-- Bound.lean

/-! Main statements on the maximum and the join between generations. -/

namespace RunAppend

def State.run (st : State) : Nat → State
  | 0 => st
  | n+1 => st.next.run n

theorem later {n : Nat} {st : State} (h : 0 < n) (hs : holds st (W n) = true)
    (k : Nat) : holds (st.run k) (W (n+k)) = true := by
  induction k generalizing n st with
  | zero => exact hs
  | succ k ih =>
    rw [State.run, ← Nat.add_assoc, Nat.add_right_comm]
    apply ih (by omega)
    cases n with
    | zero => contradiction
    | succ n =>
      rw [W_step]
      exact advance st _ hs

theorem all_states (n : Nat) (hn : 12 ≤ n) :
    ∃ st, holds st (W n) = true := by
  have hx := later (by decide : 0 < 12) start (n-12)
  rw [Nat.add_sub_of_le hn] at hx
  exact ⟨_,hx⟩

set_option maxRecDepth 10000 in
private theorem small : ∀ i : Fin 12, valid (W i.val) = true := by decide +kernel

theorem all_valid (n : Nat) : valid (W n) = true := by
  by_cases h : 12 ≤ n
  · obtain ⟨st,hs⟩ := all_states n h
    exact ok_valid (fits_ok hs)
  · exact small ⟨n, by omega⟩

/-- Kagey's bound for all finite stages of A306211. -/
theorem kagey (n z : Nat) (hz : z ∈ W n) : 1 ≤ z ∧ z ≤ 5 := by
  have hv := all_valid n
  unfold valid at hv
  exact of_decide_eq_true (List.all_eq_true.mp hv z hz)

set_option maxRecDepth 10000 in
/-- The 255th symbol is already 5 at stage 12. -/
theorem attained : (W 12)[254]? = some 5 := by decide +kernel

/-- The range of the nested words is exactly 1 through 5. -/
theorem range_iff (z : Nat) : (∃ n, z ∈ W n) ↔ 1 ≤ z ∧ z ≤ 5 := by
  constructor
  · rintro ⟨n,h⟩; exact kagey n z h
  · intro h
    have f : ∀ i : Fin 6, 1 ≤ i.val → i.val ∈ W 12 := by decide +kernel
    exact ⟨12, f ⟨z,by omega⟩ h.1⟩

private theorem h1_start {t : Tag} {x : Word} (hx : ok .h1 t x = true) :
    x.head? = some 2 := by
  simp only [ok, Bool.and_eq_true, starts, Head.pieces, List.any_cons,
    List.any_nil, Bool.or_false, beq_iff_eq] at hx
  have hp := congrArg List.head? hx.1.2
  rw [List.head?_take] at hp
  exact hp

private theorem second_row {st : State} {x : Word} (hx : holds st x = true) :
    (R x).head? = some 2 := by
  have ne : st.rows ≠ [] := by
    cases st <;> simp [State.rows,rep]
  unfold holds at hx
  cases hh : st.rows with
  | nil => contradiction
  | cons t ts =>
    rw [hh, fits,Bool.and_eq_true] at hx
    exact h1_start (fits_ok hx.2)

set_option maxRecDepth 10000 in
/-- After stage 4 no run straddles the boundary between W n and R(W n).
Here n is the stage *before* appending, so the first covered join makes W 5. -/
theorem no_merge (n : Nat) (hn : 4 ≤ n) :
    (W n).getLast? ≠ (R (W n)).head? := by
  by_cases h : 12 ≤ n
  · obtain ⟨st,hs⟩ := all_states n h
    rw [second_row hs, ok_last (fits_ok hs)]
    cases top st.rows st.leaf <;> decide
  · have f : ∀ i : Fin 12, 4 ≤ i.val →
        (W i.val).getLast? ≠ (R (W i.val)).head? := by decide +kernel
    exact f ⟨n,by omega⟩ hn

theorem block_rule (n : Nat) (hn : 4 ≤ n) :
    R (W (n+1)) = R (W n) ++ R (R (W n)) := by
  have h := R_split _ _ (no_merge n hn)
  cases n with
  | zero => omega
  | succ n => rw [W_step]; exact h

end RunAppend

-- Limit.lean

/-!
The one-based infinite sequence and infinitely many visits to each of its
five letters. All statements concern the actual limit of the nested words.
-/
namespace RunAppend

private theorem scan_nonempty (a k : Nat) (x : Word) : scan a k x ≠ [] := by
  induction x generalizing a k with
  | nil => simp [scan]
  | cons b bs ih =>
    rw [scan]
    split
    · exact ih _ _
    · exact List.cons_ne_nil _ _

theorem generation_length (n : Nat) : n ≤ (W n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      have grow : 0 < (R (W (n+1))).length := by
        apply List.length_pos_iff.mpr
        cases he : W (n+1) with
        | nil =>
          rw [he, List.length_nil] at ih
          omega
        | cons a as => exact scan_nonempty a 1 as
      rw [W_step, List.length_append]
      omega

theorem stable {m n i z : Nat} (hmn : m ≤ n) (h : (W m)[i]? = some z) :
    (W n)[i]? = some z := by
  induction hmn with
  | refl => exact h
  | @step k _ ih =>
    cases k with
    | zero => simp [W] at ih
    | succ k =>
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp ih
      rw [W_step, List.getElem?_append_left hi]
      exact ih

/-- OEIS indexing starts at 1. The extra value at index 0 is unused. -/
def term (i : Nat) : Nat := ((W i)[i-1]?).getD 0

private theorem present (i : Nat) (hi : 0 < i) :
    (W i)[i-1]? = some (term i) := by
  have ht : i-1 < (W i).length := by
    have := generation_length i
    omega
  unfold term
  rw [List.getElem?_eq_getElem ht]
  rfl

/-- Any generation already containing the position gives the same answer. -/
theorem limit_value (i n : Nat) (hi : 0 < i) (hn : i ≤ (W n).length) :
    (W n)[i-1]? = some (term i) := by
  rcases Nat.le_total i n with h|h
  · exact stable h (present i hi)
  · have ht : i-1 < (W n).length := by omega
    have eq := stable h (List.getElem?_eq_getElem ht)
    rw [present i hi] at eq
    exact (List.getElem?_eq_getElem ht).trans eq.symm

theorem term_bound (i : Nat) (hi : 0 < i) : 1 ≤ term i ∧ term i ≤ 5 :=
  kagey i _ (List.mem_iff_getElem?.mpr ⟨i-1,present i hi⟩)

set_option maxRecDepth 10000 in
private theorem seed_letters : ∀ j : Fin 5, j.val+1 ∈ R (W 11) := by
  decide +kernel

/-- Every block appended from W 11 onwards includes every letter. -/
theorem next_all (n z : Nat) (hn : 11 ≤ n) (hlo : 1 ≤ z) (hhi : z ≤ 5) :
    z ∈ R (W n) := by
  induction hn with
  | refl =>
    have h := seed_letters ⟨z-1,by omega⟩
    change z-1+1 ∈ R (W 11) at h
    rwa [Nat.sub_add_cancel hlo] at h
  | @step k hk ih =>
    rw [block_rule k (by exact Nat.le_trans (by decide : 4 ≤ 11) hk)]
    exact List.mem_append_left _ ih

/-- A value occurs arbitrarily far out exactly when it is one of 1..5. -/
theorem infinitely_often_iff (z : Nat) :
    (∀ N : Nat, ∃ i : Nat, N < i ∧ term i = z) ↔ 1 ≤ z ∧ z ≤ 5 := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := h 0
    exact term_bound i hi
  · rintro ⟨hlo,hhi⟩ N
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (next_all (N+11) z (by omega) hlo hhi)
    let p := (W (N+11)).length + j
    have h : (W (N+12))[p]? = some z := by
      change (W ((N+10)+2))[p]? = some z
      rw [W_step]
      change (W (N+11) ++ R (W (N+11)))[p]? = some z
      rw [List.getElem?_append_right (by unfold p; omega)]
      rwa [show p - (W (N+11)).length = j by unfold p; omega]
    have hh := generation_length (N+11)
    obtain ⟨hp,_⟩ := List.getElem?_eq_some_iff.mp h
    refine ⟨p+1, by unfold p; omega, ?_⟩
    have h' := limit_value (p+1) (N+12) (by omega) hp
    exact Option.some.inj (h'.symm.trans h)

end RunAppend

-- Four.lean

/-! Positions of the 4s in A306333. -/
namespace RunAppend

def atE : State → Bool
  | .E _ => true
  | _ => false

theorem last_four {x : Word} {st : State} (hx : holds st x = true) :
    x.getLast? = some 4 ↔ atE st = true := by
  rw [ok_last (fits_ok hx)]
  cases st <;> simp [State.rows, rep, top, List.headD, Tag.last, atE]

theorem countdown_end (m s : Nat) :
    (State.A m s).run (2*m+4) = .E (s + 2*m) := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1)+4 = 2*m+4+1+1 by omega, State.run, State.run]
    change (State.A m (s+2)).run (2*m+4) = _
    rw [ih,show s+2+2*m = s+2*(m+1) by omega]

private theorem countdown_before (m s i : Nat) (lt : i < 2*m+4) :
    atE ((State.A m s).run i) = false := by
  induction m generalizing s i with
  | zero =>
    match i with
    | 0 | 1 | 2 | 3 => rfl
    | _+4 => omega
  | succ m ih =>
    match i with
    | 0 | 1 => rfl
    | i+2 =>
      rw [State.run,State.run]
      exact ih (s+2) i (by omega)

/-- A first return to a stack of type E. -/
theorem return_E (s : Nat) :
    (State.E s).run (2*s+9) = .E (2*s+4) := by
  rw [show 2*s+9=2*(s+2)+4+1 by omega,State.run]
  change (State.A (s+2) 0).run (2*(s+2)+4) = _
  rw [countdown_end]; congr 1; omega

theorem no_early_E (s i : Nat) (lo : 0 < i) (hi : i < 2*s+9) :
    atE ((State.E s).run i) = false := by
  cases i with
  | zero => omega
  | succ i =>
    rw [State.run]
    exact countdown_before (s+2) 0 i (by omega)

/-- Generation numbers, indexed from k = 2. -/
def event (k : Nat) := 2^k + k + 5

def size : Nat → Nat
  | 0 => 0
  | k+1 => 2 * size k + 4

theorem size_pow (k : Nat) : 2 * size k + 8 = 2^(k+3) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1+3 = k+3+1 by omega,Nat.pow_succ,size]
    omega

theorem event_step (k : Nat) :
    event (k+4) = event (k+3) + (2 * size k + 9) := by
  unfold event
  rw [show k+4 = k+3+1 by omega,Nat.pow_succ, ← size_pow]
  omega

theorem event_holds (k : Nat) :
    holds (.E (size k)) (W (event (k+3))) = true := by
  induction k with
  | zero =>
    have h := later (by decide : 0 < 12) start 4
    exact h
  | succ k ih =>
    have h := later (n:=event (k+3)) (by exact Nat.zero_lt_succ _) ih (2 * size k + 9)
    rw [return_E,←event_step] at h
    rw [show k+1+3=k+4 by omega, size]
    exact h

private theorem interval (n : Nat) (hn : 16 ≤ n) :
    ∃ k, event (k+3) ≤ n ∧ n < event (k+4) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ m ih =>
    let n := 16+m
    change ∃ k, event (k+3) ≤ n+1 ∧ n+1 < event (k+4)
    change ∃ k, event (k+3) ≤ n ∧ n < event (k+4) at ih
    obtain ⟨k,lo,hi⟩ := ih
    by_cases h : n+1 = event (k+4)
    · refine ⟨k+1,by rw [show k+1+3=k+4 by omega, h]; exact Nat.le_refl _,?_⟩
      rw [event_step (k+1)]
      rw [show k+1+3=k+4 by omega]
      omega
    · exact ⟨k,by omega,by omega⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem early : ∀ i : Fin 16, (W i.val).getLast? = some 4 ↔ i.val = 11 := by
  decide +kernel

/-- The observed doubling rule is exact, with no omitted intermediate 4s. -/
theorem four_iff (n : Nat) :
    (W n).getLast? = some 4 ↔ ∃ k : Nat, 2 ≤ k ∧ n = 2^k + k + 5 := by
  constructor
  · intro hx
    by_cases hn : 16 ≤ n
    · obtain ⟨k,lo,hi⟩ := interval n hn
      have ht := later (n:=event (k+3)) (by exact Nat.zero_lt_succ _)
        (event_holds k) (n-event (k+3))
      rw [Nat.add_sub_of_le lo] at ht
      by_cases eq : n = event (k+3)
      · exact ⟨k+3,by omega,eq⟩
      · rw [event_step] at hi
        have h := (last_four ht).mp hx
        rw [no_early_E _ _ (by omega) (by omega)] at h
        contradiction
    · have en : n = 11 := (early ⟨n,by omega⟩).mp hx
      exact ⟨2,by decide,en⟩
  · rintro ⟨k,hk,rfl⟩
    match k with
    | 0 | 1 => omega
    | 2 => exact (early ⟨11,by decide⟩).mpr rfl
    | k+3 => exact (last_four (event_holds k)).mpr rfl

/- First positions within W 12, with one-based indexing. -/
set_option maxRecDepth 10000 in
theorem first_positions :
    [1,2,3,4,5].map (fun z => (W 12).idxOf z + 1) = [1,3,37,60,255] := by
  decide +kernel

private def topValue (st : State) := (top st.rows st.leaf).last

private theorem from_A (m s i : Nat) (hi : i < 2*m+4) :
    topValue ((State.A m s).run i) =
      if i % 2 = 1 ∧ i < 2*m+2 then 3 else 1 := by
  induction m generalizing s i with
  | zero =>
    match i with
    | 0 | 1 | 2 | 3 => rfl
    | _+4 => omega
  | succ m ih =>
    match i with
    | 0 => simp [State.run, topValue,State.rows,rep,top,List.headD,Tag.last]
    | 1 => simp [State.run,State.next,topValue,State.rows,rep,top,List.headD,Tag.last]
    | i+2 =>
      rw [State.run,State.run]
      change topValue ((State.A m (s+2)).run i) = _
      rw [ih _ _ (by omega)]
      split <;> split <;> omega

/- The entire last-symbol sequence from generation 11, in blocks
    4 (13)^(2^(k-1)-1) 11. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem ending_block (k r : Nat) (hk : 2 ≤ k) (hr : r ≤ 2^k) :
    (W (2^k + k + 5 + r)).getLast? =
      some (if r = 0 then 4 else if r % 2 = 0 ∧ r < 2^k then 3 else 1) := by
  match k with
  | 0 | 1 => omega
  | 2 =>
    have h : ∀ i : Fin 5, (W (11+i.val)).getLast? =
        some (if i.val = 0 then 4 else if i.val % 2 = 0 ∧ i.val < 4 then 3 else 1) := by
      decide +kernel
    exact h ⟨r,by omega⟩
  | k+3 =>
    have h := later (n:=event (k+3)) (by exact Nat.zero_lt_succ _) (event_holds k) r
    unfold event at h
    rw [ok_last (fits_ok h)]
    change some (topValue ((State.E (size k)).run r)) = _
    cases r with
    | zero => rfl
    | succ r =>
      rw [State.run]
      change some (topValue ((State.A (size k + 2) 0).run r)) = _
      have he := size_pow k
      rw [from_A _ _ _ (by omega)]
      congr 1
      simp only [Nat.succ_ne_zero, ite_false]
      split <;> split <;> omega

end RunAppend

-- Differences.lean

/-! The seemingly irregular counts of 2 and 4 have simple fourth differences. -/

namespace RunAppend

def cnt (z : Nat) (x : Word) : Int := x.count z

def countAt (z n : Nat) : Int := cnt z (W n)

def diff (f : Nat → Int) (n : Nat) := f (n+1) - f n

def hit (z n : Nat) : Int := if (W n).getLast? = some z then 1 else 0

def State.tag (st : State) (i : Nat) := top (st.rows.drop i) st.leaf

theorem rep_len (n : Nat) (u v : Tag) (l : List Tag) :
    (rep n u v l).length = 2*n+l.length := by
  induction n <;> simp_all [rep] <;> omega

theorem depth (st : State) : 6 ≤ st.rows.length := by
  cases st <;> simp only [State.rows,rep_len,List.length_cons,List.length_nil] <;> omega

theorem down {h : Head} {x : Word} {ts : List Tag} {z : Leaf}
    (hx : fits h x ts z = true) (hn : 0 < ts.length) :
    fits h.next (R x) ts.tail z = true := by
  cases ts with
  | nil => contradiction
  | cons t ts => exact (Bool.and_eq_true _ _ |>.mp hx).2

private theorem rows {x : Word} {st : State} (hx : holds st x = true) :
    ok .h1 (st.tag 1) (R x) = true ∧
    ok .h2 (st.tag 2) (R (R x)) = true ∧
    ok .h3 (st.tag 3) (R (R (R x))) = true ∧
    ok .h4 (st.tag 4) (R (R (R (R x)))) = true ∧
    rare .h4 (st.tag 4) (R (R (R (R x)))) = true := by
  have hd := depth st
  have h1 := down hx (by omega)
  have h2 := down h1 (by simp; omega)
  have h3 := down h2 (by simp; omega)
  have h4 := down h3 (by simp; omega)
  have hp := (Bool.and_eq_true _ _).mp (fits_profile h4)
  simpa only [State.tag, ← List.drop_one, List.drop_drop, Nat.reduceAdd, Head.next] using
    And.intro (fits_ok h1) (And.intro (fits_ok h2) (And.intro (fits_ok h3) hp))

theorem r2_step (n : Nat) (hn : 12 ≤ n) :
    R (R (W (n+1))) = R (R (W n)) ++ R (R (R (W n))) := by
  obtain ⟨st,hst⟩ := all_states n hn
  obtain ⟨h1,h2,_⟩ := rows hst
  have he := ok_last h1
  have hs : (R (R (W n))).head? = some 2 := by
    simp only [ok,Bool.and_eq_true,starts,Head.pieces,List.any_cons,
        List.any_nil,Bool.or_false,beq_iff_eq] at h2
    have hp := congrArg List.head? h2.1.2
    rw [List.head?_take] at hp
    exact hp
  rw [block_rule n (by omega)]
  apply R_split
  rw [he,hs]; cases st.tag 1 <;> decide

theorem d1 (z n : Nat) (hn : 12 ≤ n) :
    diff (countAt z) n = cnt z (R (W n)) := by
  cases n with
  | zero => omega
  | succ n =>
    unfold diff countAt cnt
    rw [W_step,List.count_append]; omega

theorem d2 (z n : Nat) (hn : 12 ≤ n) :
    diff (diff (countAt z)) n = cnt z (R (R (W n))) := by
  rw [diff,d1 z _ (by omega),d1 z n hn,block_rule n (by omega)]
  unfold cnt; rw [List.count_append]; omega

theorem d3 (z n : Nat) (hn : 12 ≤ n) :
    diff (diff (diff (countAt z))) n = cnt z (R (R (R (W n)))) := by
  rw [diff,d2 z _ (by omega),d2 z n hn,r2_step n hn]
  unfold cnt; rw [List.count_append]; omega

def cut3 : Tag → Cut
  | .a => X [4]
  | .c => X [2]
  | .d => X [5]
  | _ => plain

theorem r3_step {st : State} {n : Nat} (hn : 12 ≤ n)
    (hs : holds st (W n) = true) :
    R (R (R (W (n+1)))) =
      join (cut3 (st.tag 2)) (R (R (R (W n)))) (R (R (R (R (W n))))) := by
  obtain ⟨_,h2,h3,_⟩ := rows hs
  have hc : check .h3 (st.tag 2) plain (cut3 (st.tag 2)) = true := by
    cases st.tag 2 <;> decide
  rw [r2_step n hn]
  exact (ok_join h2 h3 hc).2

/-- Increment of the 3rd difference at a known join, for z = 2 or 4. -/
private def inc (z : Nat) (t2 t3 t4 : Tag) : Int :=
  let q := cut3 t2
  (if z = 2 then 0 else (num4 t4 : Int)) + cnt z q.insert -
    (if q.left then cnt z [t3.last] else 0)

private theorem calc_inc (z : Nat) (hz : z = 2 ∨ z = 4)
    (t2 t3 t4 : Tag) (x y : Word) (hx : ok .h3 t3 x = true)
    (hy : ok .h4 t4 y = true) (ry : rare .h4 t4 y = true) :
    cnt z (join (cut3 t2) x y) - cnt z x = inc z t2 t3 t4 := by
  have hkeep : cnt z (keep (cut3 t2) x) =
      cnt z x - (if (cut3 t2).left then cnt z [t3.last] else 0) := by
    obtain ⟨u,hu⟩ := List.getLast?_eq_some_iff.mp (ok_last hx)
    unfold keep cnt
    rw [hu, List.dropLast_concat]
    simp only [List.count_append]
    split <;> simp [List.count_append]
  have hfront : y.head? = some 1 := by
    simp only [ok,Bool.and_eq_true,starts,Head.pieces,List.any_cons,
        List.any_nil,Bool.or_false,beq_iff_eq] at hy
    have hp := congrArg List.head? hy.1.2
    rw [List.head?_take] at hp
    exact hp
  have htail : cnt z (y.drop (cut3 t2).right) = cnt z y := by
    obtain ⟨u,rfl⟩ := List.head?_eq_some_iff.mp hfront
    rcases hz with rfl|rfl <;> cases t2 <;>
      simp [cnt,cut3,plain,X]
  have hcount : cnt z y = (if z = 2 then 0 else (num4 t4 : Int)) := by
    simp only [rare,tracked,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at ry
    rcases hz with rfl|rfl <;> simp [cnt,ry.1,ry.2,num2]
  have hcat (u v : Word) : cnt z (u++v) = cnt z u + cnt z v := by simp [cnt]
  unfold join inc
  dsimp only
  rw [hcat,hcat,hkeep,htail,hcount]
  omega

end RunAppend

namespace RunAppend

def indicator (st : State) (z i : Nat) : Int :=
  if ((st.run i).tag 0).last = z then 1 else 0

private def law (st : State) :=
  inc 2 (st.tag 2) (st.tag 3) (st.tag 4) = indicator st 4 4 ∧
  inc 4 (st.tag 2) (st.tag 3) (st.tag 4) =
    indicator st 3 3 + indicator st 4 4 - indicator st 4 3

private theorem all_law (st : State) : law st := by
  cases st with
  | A m s | B m s =>
    match m with
    | 0 | 1 | 2 | _+3 => exact ⟨rfl,rfl⟩
  | C s | D s | E s => exact ⟨rfl,rfl⟩

theorem inc_hit {st : State} {n : Nat} (hn : 12 ≤ n)
    (hs : holds st (W n) = true) (z i : Nat) :
    hit z (n+i) = indicator st z i := by
  have h := later (by omega : 0 < n) hs i
  have hh : (W (n+i)).getLast? = some ((st.run i).tag 0).last := by
    simpa [State.tag] using ok_last (fits_ok h)
  simp [hit,hh,indicator]

def fourth (f : Nat → Int) := diff (diff (diff (diff f)))

theorem late_diffs (n : Nat) (hn : 12 ≤ n) :
    fourth (countAt 2) n = hit 4 (n+4) ∧
    fourth (countAt 4) n = hit 3 (n+3) + hit 4 (n+4) - hit 4 (n+3) := by
  obtain ⟨st,hst⟩ := all_states n hn
  obtain ⟨_,_,h3,h4,hrare⟩ := rows hst
  have step (z : Nat) (hz : z = 2 ∨ z = 4) :
      fourth (countAt z) n = inc z (st.tag 2) (st.tag 3) (st.tag 4) := by
    rw [fourth,diff,d3 z _ (by omega),d3 z _ hn,r3_step hn hst]
    exact calc_inc z hz _ _ _ _ _ h3 h4 hrare
  rw [step 2 (Or.inl rfl),step 4 (Or.inr rfl),
      inc_hit hn hst 4 4,inc_hit hn hst 4 3,inc_hit hn hst 3 3]
  exact all_law st

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem early_diffs : ∀ i : Fin 12, 3 ≤ i.val →
    fourth (countAt 2) i.val = hit 4 (i.val+4) ∧
    fourth (countAt 4) i.val = hit 3 (i.val+3) + hit 4 (i.val+4) - hit 4 (i.val+3) := by
  decide +kernel

theorem even_differences (n : Nat) (hn : 3 ≤ n) :
    fourth (countAt 2) n = hit 4 (n+4) ∧
    fourth (countAt 4) n = hit 3 (n+3) + hit 4 (n+4) - hit 4 (n+3) := by
  by_cases h : 12 ≤ n
  · exact late_diffs n h
  · exact early_diffs ⟨n,by omega⟩ hn

end RunAppend
