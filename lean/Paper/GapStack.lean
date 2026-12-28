module

public import Paper.Gaps
public import Paper.Clock

@[expose] public section

/-! Compress an entire generation, retaining one summary per stack row. -/
namespace RunAppend.Gaps

/-- Direct specification. At the bottom it is also used to initialize at most
three short rows after the state changes. -/
def describe (s : Nat) : Word → List Tag → List Block
  | x, [] => [ofWord s x]
  | x, _::ts => ofWord s x :: describe s (R x) ts

theorem describe_head (s : Nat) (x : Word) (ts : List Tag) :
    (describe s x ts).headD (.blank 0) = ofWord s x := by cases ts <;> rfl

def advance (s : Nat) (z : Leaf) (extra : List Tag) :
    Head → Cut → List Tag → List Block → List Block
  | _, q, [], _ => describe s (join q z.word (R z.word)) extra
  | h, q, t::ts, a::rest =>
    glue s q a (rest.headD (.blank 0)) :: advance s z extra h.next (nextCut h t q) ts rest
  | _, _, _::_, [] => []

theorem advance_correct (s : Nat) {h q ts z extra z'} (tr : Trace h q ts z extra z')
    {x : Word} (hx : fits h x ts z = true) :
    advance s z extra h q ts (describe s x ts) =
      describe s (join q x (R x)) (shift ts z extra) := by
  induction tr generalizing x with
  | @step h q q' t ts z extra z' law pick hi bal tail ih =>
    have hl := ((Bool.and_eq_true _ _).mp law).1
    have hat := (Bool.and_eq_true _ _).mp hx
    have ho := ((Bool.and_eq_true _ _).mp hat.1).1
    have hy := fits_ok hat.2
    have he := (ok_join ho hy hl).2
    have hf := (intact_join ho hy hi).1
    have hh : shift (t::ts) z extra = top ts z :: shift ts z extra := by
      cases ts <;> rfl
    rw [hh,describe,advance,describe_head,glue_correct s q x (R x) hf,pick,ih hat.2,describe,he]
  | @stop q z extra z' ok cases =>
    have he : x = z.word := eq_of_beq ((Bool.and_eq_true _ _).mp hx).2
    subst x
    rfl

structure Stack where
  state : State
  data : List Block

def Stack.step (s : Nat) (v : Stack) : Stack :=
  let u := v.state
  ⟨u.next, advance s u.leaf u.extra .h0 plain u.rows v.data⟩

def initialStack (s : Nat) : Stack :=
  ⟨.A 0 0, describe s (W 12) (State.A 0 0).rows⟩

def run (s i : Nat) : Stack := Nat.repeat (Stack.step s) i (initialStack s)

theorem run_spec (s i : Nat) :
    run s i = ⟨phase (12+i),describe s (W (12+i)) (phase (12+i)).rows⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change Stack.step s (run s i) = _
    have he := advance_correct s (all_trace (phase (12+i))) (phase_holds (by omega))
    rw [State.shift_next,join_plain] at he
    have hw : W (12+i+1) = W (12+i) ++ R (W (12+i)) :=
      by rw [show 12+i=11+i+1 by omega]; exact W_step (11+i)
    rw [ih,Stack.step,← Nat.add_assoc,phase_step (by omega),hw]
    simp only [he]

def count (s n : Nat) : Nat :=
  if n < 12 then (ofWord s (W n)).total s
  else ((run s (n-12)).data.headD (.blank 0)).total s

theorem count_spec (s n : Nat) : count s n = (ofWord s (W n)).total s := by
  unfold count
  split
  · rfl
  next h => rw [run_spec,Nat.add_sub_of_le (by omega : 12 ≤ n),describe_head]

end RunAppend.Gaps
