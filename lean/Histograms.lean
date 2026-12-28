module

import Paper.Counter
-- Load executable code for `lean --run` as well as declarations for the compiler.
meta import Paper.Counter

/-! Print a range of histograms without recomputing earlier generations.
Run for example `lake env lean --run Histograms.lean 12 20`.
Columns are n, L_n, C₁(n), C₂(n), C₃(n), C₄(n), C₅(n). -/

open RunAppend.Streaming

def printRow (n : Nat) (row : Histogram) : IO Unit := do
  let (total,a,b,c,d,e) := row
  IO.println s!"{n} {total} {a} {b} {c} {d} {e}"

public def main (args : List String) : IO Unit := do
  let [some lo, some hi] := args.map String.toNat?
    | throw (IO.userError "expected two natural numbers, first and last generation")
  if lo > hi then throw (IO.userError "expected the lower endpoint first")
  for n in [lo:min 12 (hi+1)] do
    printRow n (histogram n)
  if 12 ≤ hi then
    let mut s := run (lo-12)
    for n in [max 12 lo:hi+1] do
      printRow n s.read
      s := s.step
