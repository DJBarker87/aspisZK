import R2LAttemptCCoverageColumn
import R2LAttemptCCoverageCell

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
abbrev CoverageMatrix := Array CoverageColumn 1272#usize
abbrev emptyCoverageBasis : prover.GuardBasis :=
  { columns := Array.repeat 112#usize (Array.repeat 112#usize aspis_core.field.M31.ZERO),
    used := Array.repeat 112#usize false, rank := 0#usize }
abbrev zeroCoverageColumn : CoverageColumn :=
  Array.repeat 12#usize (Array.repeat 112#usize aspis_core.field.M31.ZERO)

/-- One scheduled column, including native raw-word comparison and the source
inverse. A raw nonzero word is not silently treated as a field nonzero proof.
Every reached inverse error/divergence remains part of this Result. -/
def coverageMinorAction (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize) (matrix : CoverageMatrix) (diagonal : prover.GuardBasis) (j : Usize) :
    Result (CoverageMatrix × prover.GuardBasis × Bool) := do
  let block := coverageBlock j
  let localIndex := coverageOffset j
  let diagonal1 := if localIndex = 0#usize then emptyCoverageBasis else diagonal
  let column ← coverageColumnModel zeroCoverageColumn alpha active
    (coverageCellDecode prover.guard3.COVERAGE_COLUMNS[j.val]!)
  let column1 ← prover.guard3.coverage_reduce column matrix j
  let row ← Array.index_usize column1 block
  let factor ← Array.index_usize row localIndex
  let n := if block = 11#usize then 40#usize else 112#usize
  let (row1,back) ← Array.index_mut_usize column1 block
  let (diagonal2,reduced) ← prover.guard_insert_column diagonal1 row1 n
  let nonzero ← core.cmp.PartialEq.ne.trait_default
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31 factor aspis_core.field.M31.ZERO
  let (diagonal3,accepted) ← if nonzero then do
    let used ← Array.index_usize diagonal2.used localIndex
    let accepted ← if used then ok (decide (diagonal2.rank = Usize.wrapping_add localIndex 1#usize)) else ok false
    ok (diagonal2,accepted)
    else ok (diagonal2,false)
  let matrix1 ← if accepted then do
    let inverse ← aspis_core.field.M31.inv factor
    let normalized ← prover.guard3.coverage_normalize_tail (back reduced) inverse (Usize.wrapping_add block 1#usize)
    Array.update matrix j normalized
    else ok matrix
  ok (matrix1,diagonal3,accepted)

theorem guard3_coverage_minor_body_spec (platform : I1.PlatformWord64)
    (alpha : Array aspis_core.field.QM31 10#usize) (active : Array U16 64#usize)
    (matrix : CoverageMatrix) (diagonal : prover.GuardBasis) (j : Usize) (accepted : Bool) :
    prover.guard3.coverage_minor_loop.body alpha active matrix diagonal j accepted =
      if j.val < 1272 ∧ accepted = true then do
        let (matrix1,diagonal1,accepted1) ← coverageMinorAction alpha active matrix diagonal j
        ok (ControlFlow.cont (matrix1,diagonal1,Usize.wrapping_add j 1#usize,accepted1))
      else ok (ControlFlow.done (accepted,matrix)) := by
  by_cases entered : j < 1272#usize
  · cases accepted with
    | false => simp only [prover.guard3.coverage_minor_loop.body, entered, ite_true,
        Bool.false_eq_true, and_false, ite_false]
    | true =>
      simp only [prover.guard3.coverage_minor_loop.body, coverageMinorAction,
        entered, show j.val < 1272 from entered, and_self, ite_true,
        (coverage_block_spec j).1, (coverage_offset_spec j).1, result_ite_ok,
        lift, bind_ok, guard3_coverage_cell_spec, guard3_coverage_column_spec platform, Std.bind_assoc]
      congr 1
      funext column
      congr 1
      funext reduced
      congr 1
      funext row
      congr 1
      funext factor
      congr 1
      funext backPair
      rcases backPair with ⟨row1,back⟩
      dsimp! only
      simp only [Std.bind_assoc, bind_ok]
      congr 1
      funext insertPair
      rcases insertPair with ⟨diagonal2,inserted⟩
      dsimp! only
      simp only [Std.bind_assoc, bind_ok]
      congr 1
      funext nonzero
      cases nonzero <;> simp! only [Bool.false_eq_true, ite_false, ite_true,
        bind_ok, Std.bind_assoc]
  · simp only [prover.guard3.coverage_minor_loop.body, entered,
      show ¬j.val < 1272 from entered, false_and, ite_false]

def coverageMinorModel (alpha : Array aspis_core.field.QM31 10#usize) (active : Array U16 64#usize) :
    Nat → CoverageMatrix → prover.GuardBasis → Usize → Bool → Result (Bool × CoverageMatrix)
  | 0, matrix, _, _, accepted => ok (accepted,matrix)
  | fuel+1, matrix, diagonal, j, accepted =>
    if j.val < 1272 ∧ accepted = true then do
      let (matrix1,diagonal1,accepted1) ← coverageMinorAction alpha active matrix diagonal j
      coverageMinorModel alpha active fuel matrix1 diagonal1 (Usize.wrapping_add j 1#usize) accepted1
    else ok (accepted,matrix)

theorem coverage_minor_loop_step (platform : I1.PlatformWord64)
    (alpha : Array aspis_core.field.QM31 10#usize) (active : Array U16 64#usize)
    (matrix : CoverageMatrix) (diagonal : prover.GuardBasis) (j : Usize) (accepted : Bool) :
    prover.guard3.coverage_minor_loop matrix alpha active diagonal j accepted =
      if j.val < 1272 ∧ accepted = true then do
        let (matrix1,diagonal1,accepted1) ← coverageMinorAction alpha active matrix diagonal j
        prover.guard3.coverage_minor_loop matrix1 alpha active diagonal1 (Usize.wrapping_add j 1#usize) accepted1
      else ok (accepted,matrix) := by
  unfold prover.guard3.coverage_minor_loop
  rw [loop.eq_1]
  dsimp! only
  rw [guard3_coverage_minor_body_spec platform]
  split
  · simp only [Std.bind_assoc]
    apply congrArg (fun f => coverageMinorAction alpha active matrix diagonal j >>= f)
    funext triple
    rcases triple with ⟨matrix1,diagonal1,accepted1⟩
    dsimp! only
    rw [bind_ok]
  · simp only [bind_ok]

theorem coverage_minor_loop_fuel (platform : I1.PlatformWord64)
    (alpha : Array aspis_core.field.QM31 10#usize) (active : Array U16 64#usize)
    (fuel : Nat) (matrix : CoverageMatrix) (diagonal : prover.GuardBasis) (j : Usize)
    (accepted : Bool) (budget : 1272 ≤ j.val+fuel) :
    prover.guard3.coverage_minor_loop matrix alpha active diagonal j accepted =
      coverageMinorModel alpha active fuel matrix diagonal j accepted := by
  induction fuel generalizing matrix diagonal j accepted with
  | zero =>
    rw [coverage_minor_loop_step platform]
    simp only [coverageMinorModel, show ¬j.val < 1272 from by omega, false_and, ite_false]
  | succ fuel ih =>
    rw [coverage_minor_loop_step platform, coverageMinorModel]
    by_cases entered : j.val < 1272 ∧ accepted = true
    · simp only [entered, ite_true]
      apply congrArg (fun f => coverageMinorAction alpha active matrix diagonal j >>= f)
      funext triple
      apply ih
      rw [indexed_usize_progress platform 1272 (by decide) j entered.1]
      omega
    · simp only [entered, ite_false]

theorem guard3_coverage_minor_loop_spec (platform : I1.PlatformWord64)
    (matrix : CoverageMatrix) (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize) (diagonal : prover.GuardBasis) (j : Usize) (accepted : Bool) :
    prover.guard3.coverage_minor_loop matrix alpha active diagonal j accepted =
      coverageMinorModel alpha active (1272-j.val) matrix diagonal j accepted := by
  exact coverage_minor_loop_fuel platform alpha active _ matrix diagonal j accepted (by omega)

theorem guard3_coverage_minor_spec (platform : I1.PlatformWord64)
    (matrix : CoverageMatrix) (alpha : Array aspis_core.field.QM31 10#usize) (active : Array U16 64#usize) :
    prover.guard3.coverage_minor matrix alpha active =
      coverageMinorModel alpha active 1272 matrix emptyCoverageBasis 0#usize true := by
  exact guard3_coverage_minor_loop_spec platform matrix alpha active emptyCoverageBasis 0#usize true

#print axioms guard3_coverage_minor_body_spec
#print axioms coverage_minor_loop_step
#print axioms coverage_minor_loop_fuel
#print axioms guard3_coverage_minor_loop_spec
#print axioms guard3_coverage_minor_spec
end PTOP.R2L.C
end
