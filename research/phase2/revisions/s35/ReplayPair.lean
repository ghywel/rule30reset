import PairChecks

open Ruliology.CellularAutomata.Rule30OuterCover.PairRevision

/-- Execute the two closed propositions used by PairCover.lean. This command
reports failure with a nonzero exit code. It makes no new declarations of proofs. -/
def main : IO UInt32 := do
  let starts := List.range 1024
  let prefixOK := checkPrefix 5 0 starts
  let weightOK := checkWeighted 10 starts
  IO.println s!"five-pair conditional ranks: {prefixOK}"
  IO.println s!"ten-tick weighted profiles ≤ 174: {weightOK}"
  return if prefixOK && weightOK then 0 else 1
