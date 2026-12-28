module

public import Paper.Corr

@[expose] public section

/-!
Five-free gaps. For a fixed width s, keep the two outside gaps separately
and count all the avoiding starts in the gaps between fives. Clipping a
five-free end never changes this internal count.
-/
namespace RunAppend.Gaps

inductive Block where
  | blank (length : Nat)
  | marked (first last interior : Nat)
  deriving Repr, DecidableEq

def span (s d : Nat) := d + 1 - s

def Block.total (s : Nat) : Block → Nat
  | .blank n => span s n
  | .marked a b m => span s a + m + span s b

def Block.lead : Block → Nat
  | .blank n => n
  | .marked a _ _ => a

def cat (s : Nat) : Block → Block → Block
  | .blank a, .blank b => .blank (a+b)
  | .blank a, .marked b c m => .marked (a+b) c m
  | .marked a b m, .blank c => .marked a (b+c) m
  | .marked a b m, .marked c d n => .marked a d (m + span s (b+c) + n)

def atom (a : Nat) : Block := if a = 5 then .marked 0 0 0 else .blank 1

def ofWord (s : Nat) : Word → Block
  | [] => .blank 0
  | a :: x => cat s (atom a) (ofWord s x)

theorem cat_assoc (s : Nat) (a b c : Block) :
    cat s (cat s a b) c = cat s a (cat s b c) := by
  cases a <;> cases b <;> cases c <;> simp [cat,Nat.add_assoc]

theorem ofWord_append (s : Nat) (x y : Word) :
    ofWord s (x++y) = cat s (ofWord s x) (ofWord s y) := by
  induction x with
  | nil => simp only [List.nil_append,ofWord]; cases ofWord s y <;> simp [cat]
  | cons a x ih => rw [List.cons_append,ofWord,ofWord,ih,cat_assoc]

theorem ofWord_blank {x : Word} (s : Nat) (h : x.count 5 = 0) :
    ofWord s x = .blank x.length := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    by_cases ha : a = 5
    · subst a; simp at h
    · have hh : x.count 5 = 0 := by simpa [List.count_cons,ha] using h
      simp [ofWord,ih hh,atom,ha,cat,Nat.add_comm]

def trimFront (d : Nat) : Block → Block
  | .blank a => .blank (a-d)
  | .marked a b m => .marked (a-d) b m

def trimBack (d : Nat) : Block → Block
  | .blank a => .blank (a-d)
  | .marked a b m => .marked a (b-d) m

def glue (s : Nat) (q : Cut) (a b : Block) :=
  cat s (trimBack (if q.left then 1 else 0) a)
    (cat s (ofWord s q.insert) (trimFront q.right b))

theorem trim_front {x : Word} (s d : Nat) (hf : (x.take d).count 5 = 0) :
    trimFront d (ofWord s x) = ofWord s (x.drop d) := by
  by_cases hx : d ≤ x.length
  · have he := ofWord_append s (x.take d) (x.drop d)
    rw [List.take_append_drop,ofWord_blank s hf,List.length_take,Nat.min_eq_left hx] at he
    rw [he]; cases ofWord s (x.drop d) <;> simp [cat,trimFront]
  · have hh : x.length ≤ d := by omega
    rw [List.take_of_length_le hh] at hf
    rw [ofWord_blank s hf,List.drop_eq_nil_of_le hh,ofWord,trimFront,Nat.sub_eq_zero_of_le hh]

theorem trim_back {x : Word} (s : Nat) (hf : (x.dropLast).count 5 = x.count 5) :
    trimBack 1 (ofWord s x) = ofWord s x.dropLast := by
  rcases List.eq_nil_or_concat x with rfl|⟨x,a,rfl⟩
  · rfl
  · rw [List.concat_eq_append] at hf ⊢
    simp only [List.dropLast_concat,List.count_append] at hf
    have ha := ofWord_blank (x:=[a]) s (by omega)
    rw [List.dropLast_concat,ofWord_append,ha]
    cases ofWord s x <;> simp [cat,trimBack]

theorem glue_correct (s : Nat) (q : Cut) (x y : Word)
    (hf : (join q x y).count 5 = x.count 5 + y.count 5 + q.insert.count 5) :
    glue s q (ofWord s x) (ofWord s y) = ofWord s (join q x y) := by
  simp only [join,List.count_append] at hf
  have hy := List.count_append (a:=5) (l₁:=y.take q.right) (l₂:=y.drop q.right)
  rw [List.take_append_drop] at hy
  have hx : (keep q x).count 5 ≤ x.count 5 := by
    unfold keep; split
    · exact List.Sublist.count_le 5 (List.dropLast_sublist x)
    · exact Nat.le_refl _
  have hx' : (keep q x).count 5 = x.count 5 := by omega
  have he : trimBack (if q.left then 1 else 0) (ofWord s x) = ofWord s (keep q x) := by
    unfold keep at hx' ⊢; split
    · rename_i h
      simp only [h, ↓reduceIte] at hx'
      exact trim_back s hx'
    · cases ofWord s x <;> simp [trimBack]
  rw [glue,he,trim_front (x:=y) s q.right (by omega),join,ofWord_append,ofWord_append]

end RunAppend.Gaps
