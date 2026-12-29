import AdaptiveInference.Archive.Parity

/-! Run the record check at three error levels, then binary search on up to 1024 records. -/

open Archive

def main : IO Unit := do
  let x := [rowA,rowC 10]
  let y := [rowB,rowC 10]
  IO.println s!"Feasible logs: {checkCross x x 0}, {checkCross y y 0}"
  for e in ([4,9/2,5] : List Rat) do
    IO.println s!"noise={e}, distinguishable={canSolve x y e}"
  for k in [1,2,3,4,5,6,7,8,9,10] do
    let n := 2^k
    let mut success := 0
    for i in [:n] do
      if transcript i (search k 0) == label i then success := success + 1
    IO.println s!"N={n} adaptive={k} batch={n-1} canonical_correct={success}"
    if success != n then throw (IO.userError "search regression")
