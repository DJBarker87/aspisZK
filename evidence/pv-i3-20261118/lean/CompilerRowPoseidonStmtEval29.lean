import CompilerRowPoseidonStmtModel29
import CompilerRowEmptySteps28
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

/-- The statement-side parent hash input: left digest, right digest with the node tweak added to its last word. -/
def tweak29 : Nat := 1095962629

def parentIn29 (L R : List Nat) : List Nat := L ++ R.take 7 ++ [(R.getD 7 0 + tweak29) % pM25]

def parentL29 (L R : List Nat) : List Nat := (permL29 (parentIn29 L R)).take 8

def rowL29 (k : Nat) : List Nat := valsOf29 (I3.publicEmptyTable[k]!)

/-- Evaluation of ONE step of the pure model (kernel reduction of the pure list model only). -/
theorem step0_eval29 : parentL29 (List.replicate 8 0) (List.replicate 8 0) = rowL29 0 := by
  decide +kernel

/-- The twenty pure-model parent evaluations of the empty-root table (`T[0]` the parent of two zero digests,
`T[k + 1]` the parent of `T[k]` with itself), by kernel reduction of the pure list model only. -/
theorem empty_steps_eval29 :
    ∀ k, k < 19 → parentL29 (rowL29 k) (rowL29 k) = rowL29 (k + 1) := by
  decide +kernel

#print axioms step0_eval29
#print axioms empty_steps_eval29
end I2
