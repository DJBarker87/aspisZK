import R2LAttemptCIndexed
import R2LAttemptCCoverageWrite

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
abbrev SemanticCells := Array aspis_core.field.QM31 271#usize

/-- Exact raw-word subtraction in ascending cell order, retaining arithmetic failure. -/
def coverageBalanceAction (dependent raw : SemanticCells) (k : Usize) : Result SemanticCells := do
  let value ← aspis_core.field.QM31.sub raw[k.val]! dependent[k.val]!
  ok (raw.set k value)

theorem guard3_coverage_balance_body_spec (dependent raw : SemanticCells) (k : Usize) :
    prover.guard3.coverage_balance_loop.body dependent raw k =
      indexedStep 271 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (coverageBalanceAction dependent) raw k := by
  by_cases entered : k < 271#usize
  · simp only [prover.guard3.coverage_balance_loop.body, indexedStep,
      coverageBalanceAction, entered, show k.val < 271 from entered, ite_true]
    rw [I2.idx_ok29 raw k entered, bind_ok, I2.idx_ok29 dependent k entered, bind_ok]
    simp only [Std.bind_assoc, bind_ok]
    apply congrArg (fun f => aspis_core.field.QM31.sub raw[k.val]! dependent[k.val]! >>= f)
    funext value
    rw [guard_update_ok raw k value entered, bind_ok]
    simp only [lift, bind_ok]
  · simp only [prover.guard3.coverage_balance_loop.body, indexedStep,
      entered, show ¬k.val < 271 from entered, ite_false]

theorem guard3_coverage_balance_loop_spec (platform : I1.PlatformWord64)
    (raw dependent : SemanticCells) (k : Usize) :
    prover.guard3.coverage_balance_loop raw dependent k =
      indexedModel 271 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (coverageBalanceAction dependent) (271-k.val) raw k := by
  unfold prover.guard3.coverage_balance_loop
  simp only [guard3_coverage_balance_body_spec]
  exact indexed_loop_spec 271 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (coverageBalanceAction dependent) (indexed_usize_progress platform 271 (by decide)) raw k

theorem guard3_coverage_balance_spec (platform : I1.PlatformWord64) (raw dependent : SemanticCells) :
    prover.guard3.coverage_balance raw dependent =
      indexedModel 271 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (coverageBalanceAction dependent) 271 raw 0#usize := by
  exact guard3_coverage_balance_loop_spec platform raw dependent 0#usize

/-- Each semantic cell is multiplied before its four ordered raw-limb writes.
No field canonicality or arithmetic-success premise is used. -/
def coverageLimbsAction (raw : SemanticCells) (beta : aspis_core.field.QM31)
    (column : CoverageColumn) (k : Usize) : Result CoverageColumn := do
  let value ← aspis_core.field.QM31.mul raw[k.val]! beta
  let address := Usize.wrapping_mul 4#usize k
  let c1 ← coverageWrite column address value.c0.a
  let c2 ← coverageWrite c1 (Usize.wrapping_add address 1#usize) value.c0.b
  let c3 ← coverageWrite c2 (Usize.wrapping_add address 2#usize) value.c1.a
  coverageWrite c3 (Usize.wrapping_add address 3#usize) value.c1.b

theorem guard3_coverage_semantic_limbs_body_spec (raw : SemanticCells)
    (beta : aspis_core.field.QM31) (column : CoverageColumn) (k : Usize) :
    prover.guard3.coverage_semantic_limbs_loop.body raw beta column k =
      indexedStep 271 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (coverageLimbsAction raw beta) column k := by
  by_cases entered : k < 271#usize
  · simp only [prover.guard3.coverage_semantic_limbs_loop.body, indexedStep,
      coverageLimbsAction, entered, show k.val < 271 from entered, ite_true, lift, bind_ok]
    rw [I2.idx_ok29 raw k entered, bind_ok]
    simp only [guard3_coverage_set_spec, Std.bind_assoc, bind_ok]
  · simp only [prover.guard3.coverage_semantic_limbs_loop.body, indexedStep,
      entered, show ¬k.val < 271 from entered, ite_false]

theorem guard3_coverage_semantic_limbs_loop_spec (platform : I1.PlatformWord64)
    (column : CoverageColumn) (raw : SemanticCells) (beta : aspis_core.field.QM31) (k : Usize) :
    prover.guard3.coverage_semantic_limbs_loop column raw beta k =
      indexedModel 271 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (coverageLimbsAction raw beta) (271-k.val) column k := by
  unfold prover.guard3.coverage_semantic_limbs_loop
  simp only [guard3_coverage_semantic_limbs_body_spec]
  exact indexed_loop_spec 271 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (coverageLimbsAction raw beta) (indexed_usize_progress platform 271 (by decide)) column k

theorem guard3_coverage_semantic_limbs_spec (platform : I1.PlatformWord64)
    (column : CoverageColumn) (raw : SemanticCells) (beta : aspis_core.field.QM31) :
    prover.guard3.coverage_semantic_limbs column raw beta =
      indexedModel 271 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (coverageLimbsAction raw beta) 271 column 0#usize := by
  exact guard3_coverage_semantic_limbs_loop_spec platform column raw beta 0#usize

#print axioms guard3_coverage_balance_body_spec
#print axioms guard3_coverage_balance_loop_spec
#print axioms guard3_coverage_balance_spec
#print axioms guard3_coverage_semantic_limbs_body_spec
#print axioms guard3_coverage_semantic_limbs_loop_spec
#print axioms guard3_coverage_semantic_limbs_spec
end PTOP.R2L.C
end
