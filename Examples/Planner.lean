import AdaptiveInference.Archive.Planner

/-! Pick a measurement site: `lake exe planner 0:4 1/2:3 -1:9/2`. Each argument is an input
and the error of a reading there. Exit codes: 0 certified, 1 inconclusive, 2 bad input. -/

open Archive

def number (s : String) : Option Rat := do
  match s.splitOn "/" with
  | [n] => return (← n.toInt?)
  | [n,d] =>
    let denom ← d.toNat?
    guard (denom > 0)
    return (← n.toInt? : Int) / (denom : Rat)
  | _ => none

def site (s : String) : Option Site := do
  let [x,e] := s.splitOn ":" | none
  let err ← number e
  guard (0 ≤ err)
  return ⟨← number x, err⟩

def main (args : List String) : IO UInt32 := do
  let some (s::ss) := args.mapM site | do
    IO.eprintln "Supply at least one input:error pair, e.g. 0:4 1/2:3 -1:9/2. Errors must be nonnegative."
    return 2
  let pick := best rowA rowB s ss
  let m := margin rowA rowB pick
  IO.println s!"site={pick.x} error={pick.err} guaranteed_margin={m}"
  if m > 0 then
    IO.println s!"certified: A,C reading <= {rowA.hi + gap rowA.x pick.x + pick.err} or B,C reading >= {rowB.lo - gap rowB.x pick.x - pick.err}"
    return 0
  IO.println "inconclusive: no listed site separates the two explanations"
  return 1
