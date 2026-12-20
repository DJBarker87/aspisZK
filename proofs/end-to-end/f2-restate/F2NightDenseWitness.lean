import F2NightDenseElimination

/-! Keep the reduction charges even if no free column exists. The literal
backend materializes every kernel basis vector before returning its first. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

open CompPoly CompPoly.DenseMatrix

structure DenseWitnessWork where
  elimination : EliminationWork
  freeColumnCandidates : Nat
  pivotCount : Nat
  basisCells : Nat

variable {K : Type} [Field K] [BEq K]

def witnessMetered (M : DenseMatrix K) : Option (Array K) × DenseWitnessWork :=
  match M with
  | ⟨rows, cols, data⟩ =>
    let reduced := rrefMeteredLoop (cols + 1) rows cols 0 0 data #[]
    let R : DenseMatrix K := ⟨rows, cols, reduced.1.1⟩
    let free := freeColumns cols reduced.1.2
    let basis := free.map (basisVectorForFreeColumn R reduced.1.2)
    (if basis.size = 0 then none else some (basis.getD 0 #[]),
      ⟨reduced.2, cols, reduced.1.2.size, free.size * cols⟩)

theorem witnessMetered_spec (M : DenseMatrix K) :
    let out := witnessMetered M
    out.1 = homogeneousWitnessInPlace M ∧
    (∀ op, out.2.elimination op ≤ (M.cols + 1) * op.stepCap M.rows M.cols) ∧
    out.2.freeColumnCandidates = M.cols ∧ out.2.basisCells ≤ M.cols * M.cols := by
  cases M with
  | mk rows cols data =>
    obtain ⟨hr, hc⟩ := rrefMeteredLoop_spec (cols + 1) rows cols 0 0 data #[]
    let reduced := rrefMeteredLoop (cols + 1) rows cols 0 0 data #[]
    have hw : (freeColumns cols reduced.1.2).size ≤ cols := by
      unfold freeColumns
      rw [List.size_toArray]
      exact (List.length_filter_le _ _).trans_eq List.length_range
    refine ⟨?_, hc, rfl, Nat.mul_le_mul_right _ hw⟩
    simp only [witnessMetered, homogeneousWitnessInPlace, homogeneousKernelBasisInPlace, rrefInPlace]
    exact congrArg (fun r : Array K × Array Nat =>
      let R : DenseMatrix K := ⟨rows, cols, r.1⟩
      let basis := (freeColumns cols r.2).map (basisVectorForFreeColumn R r.2)
      if basis.size = 0 then none else some (basis.getD 0 #[])) hr

/-- Each membership or pivot-row scan tests at most the pivot count. -/
def DenseWitnessWork.pivotComparisonCap (work : DenseWitnessWork) : Nat :=
  (work.freeColumnCandidates + work.basisCells) * work.pivotCount

#print axioms witnessMetered_spec

end AspisE2E.F2Night
