module

import Paper.GapStarts
-- Load executable code for `lean --run` as well as declarations for the compiler.
meta import Paper.GapStarts

/-! Print generation, width, total starts and starts containing 5.
For example: lake env lean --run Windows.lean 937 47 4870847 -/

open RunAppend.Gaps

public def main (args : List String) : IO Unit := do
  let some (n::widths) := args.mapM String.toNat?
    | throw (IO.userError "expected a generation and positive integer widths")
  if widths.isEmpty then throw (IO.userError "supply at least one window width")
  let m := count 0 n
  for s in widths do
    if s == 0 || s >= m then throw (IO.userError s!"width {s} outside [1, {m-1}]")
    IO.println s!"{n} {s} {m-s} {m-s-count s n}"
