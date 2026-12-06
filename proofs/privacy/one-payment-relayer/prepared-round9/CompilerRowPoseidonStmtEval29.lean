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

/-- One bounded parent evaluation of the empty-root table (row k hashed with itself is row k+1), by kernel
reduction of the pure list model on a single concrete row (relayer pin: the 19-row bounded quantifier is cut
into per-row lemmas). -/
theorem step0_row29 : parentL29 (rowL29 0) (rowL29 0) = rowL29 1 := by
  decide +kernel

theorem step1_row29 : parentL29 (rowL29 1) (rowL29 1) = rowL29 2 := by
  decide +kernel

theorem step2_row29 : parentL29 (rowL29 2) (rowL29 2) = rowL29 3 := by
  decide +kernel

theorem step3_row29 : parentL29 (rowL29 3) (rowL29 3) = rowL29 4 := by
  decide +kernel

theorem step4_row29 : parentL29 (rowL29 4) (rowL29 4) = rowL29 5 := by
  decide +kernel

theorem step5_row29 : parentL29 (rowL29 5) (rowL29 5) = rowL29 6 := by
  decide +kernel

theorem step6_row29 : parentL29 (rowL29 6) (rowL29 6) = rowL29 7 := by
  decide +kernel

theorem step7_row29 : parentL29 (rowL29 7) (rowL29 7) = rowL29 8 := by
  decide +kernel

theorem step8_row29 : parentL29 (rowL29 8) (rowL29 8) = rowL29 9 := by
  decide +kernel

theorem step9_row29 : parentL29 (rowL29 9) (rowL29 9) = rowL29 10 := by
  decide +kernel

theorem step10_row29 : parentL29 (rowL29 10) (rowL29 10) = rowL29 11 := by
  decide +kernel

theorem step11_row29 : parentL29 (rowL29 11) (rowL29 11) = rowL29 12 := by
  decide +kernel

theorem step12_row29 : parentL29 (rowL29 12) (rowL29 12) = rowL29 13 := by
  decide +kernel

theorem step13_row29 : parentL29 (rowL29 13) (rowL29 13) = rowL29 14 := by
  decide +kernel

theorem step14_row29 : parentL29 (rowL29 14) (rowL29 14) = rowL29 15 := by
  decide +kernel

theorem step15_row29 : parentL29 (rowL29 15) (rowL29 15) = rowL29 16 := by
  decide +kernel

theorem step16_row29 : parentL29 (rowL29 16) (rowL29 16) = rowL29 17 := by
  decide +kernel

theorem step17_row29 : parentL29 (rowL29 17) (rowL29 17) = rowL29 18 := by
  decide +kernel

theorem step18_row29 : parentL29 (rowL29 18) (rowL29 18) = rowL29 19 := by
  decide +kernel

theorem empty_steps_eval29 :
    ∀ k, k < 19 → parentL29 (rowL29 k) (rowL29 k) = rowL29 (k + 1) := by
  intro k hk
  interval_cases k
  · exact step0_row29
  · exact step1_row29
  · exact step2_row29
  · exact step3_row29
  · exact step4_row29
  · exact step5_row29
  · exact step6_row29
  · exact step7_row29
  · exact step8_row29
  · exact step9_row29
  · exact step10_row29
  · exact step11_row29
  · exact step12_row29
  · exact step13_row29
  · exact step14_row29
  · exact step15_row29
  · exact step16_row29
  · exact step17_row29
  · exact step18_row29

#print axioms step0_eval29
#print axioms empty_steps_eval29
end I2
