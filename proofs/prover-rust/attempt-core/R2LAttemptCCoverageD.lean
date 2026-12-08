import R2LAttemptCCoverageExtra
import R2LAttemptCCoverageBuild

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

theorem result_ite_ok {A : Type} (p : Prop) [Decidable p] (a b : A) :
    (if p then Result.ok a else Result.ok b) = Result.ok (if p then a else b) := by
  split <;> rfl

/-- Native address calculation is retained, including wrapping on raw inputs. -/
def coverageDAddress (j : Usize) : Usize :=
  Usize.wrapping_sub (Usize.wrapping_add
    (Usize.wrapping_add 1#usize (Usize.wrapping_mul 27#usize
      (Usize.wrapping_add 8#usize (coverageExtraQuotient j)))) (coverageExtraRemainder j)) 1#usize

/-- Ordered D-column writes. Only equal transported rows contribute. The
constant slot is updated before the nonconstant read, just as in the source.
Native scalar conversion, addition and dynamic address errors remain explicit. -/
def coverageDAction (row : Usize) (raw : SemanticCells) (j : Usize) : Result SemanticCells := do
  let target ← prover.guard3.coverage_tau j
  if target = row then
    let k := coverageExtraRemainder j
    let constant ← aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
      (if k = 0#usize then 1024#u32 else 512#u32)
    let initial ← aspis_core.field.QM31.add raw[0]! constant
    let raw1 := raw.set 0#usize initial
    if k > 0#usize then
      let cell ← Array.index_usize raw1 (coverageDAddress j)
      let coefficient ← aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
        (if Usize.wrapping_add 8#usize (coverageExtraQuotient j) = 8#usize
          then 2#u32 else 1#u32)
      let value ← aspis_core.field.QM31.add cell coefficient
      Array.update raw1 (coverageDAddress j) value
    else ok raw1
  else ok raw

theorem guard3_coverage_d_body_spec (row : Usize) (raw : SemanticCells) (j : Usize) :
    prover.guard3.coverage_d_semantics_loop.body row raw j =
      indexedStep 56 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (coverageDAction row) raw j := by
  by_cases entered : j < 56#usize
  · simp only [prover.guard3.coverage_d_semantics_loop.body, indexedStep,
      coverageDAction, entered, show j.val < 56 from entered, ite_true, Std.bind_assoc]
    apply congrArg (fun f => prover.guard3.coverage_tau j >>= f)
    funext target
    split
    · rw [(coverage_extra_rem j).1, bind_ok, I2.idx_ok29 raw 0#usize (by decide), bind_ok]
      simp only [result_ite_ok, bind_ok, Std.bind_assoc]
      apply congrArg (fun f => aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
        (if coverageExtraRemainder j = 0#usize then 1024#u32 else 512#u32) >>= f)
      funext constant
      apply congrArg (fun f => aspis_core.field.QM31.add raw[0]! constant >>= f)
      funext initial
      rw [guard_index_mut_ok raw 0#usize (by decide), bind_ok]
      dsimp! only
      split
      · simp only [(coverage_extra_div j).1, result_ite_ok, bind_ok, lift, Std.bind_assoc, coverageDAddress]
      · simp only [lift, bind_ok]
    · simp only [bind_ok, lift]
  · simp only [prover.guard3.coverage_d_semantics_loop.body, indexedStep,
      entered, show ¬j.val < 56 from entered, ite_false]

theorem guard3_coverage_d_loop_spec (platform : I1.PlatformWord64)
    (raw : SemanticCells) (row j : Usize) :
    prover.guard3.coverage_d_semantics_loop raw row j =
      indexedModel 56 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (coverageDAction row) (56-j.val) raw j := by
  unfold prover.guard3.coverage_d_semantics_loop
  simp only [guard3_coverage_d_body_spec]
  exact indexed_loop_spec 56 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (coverageDAction row) (indexed_usize_progress platform 56 (by decide)) raw j

theorem guard3_coverage_d_spec (platform : I1.PlatformWord64)
    (raw : SemanticCells) (row : Usize) :
    prover.guard3.coverage_d_semantics raw row =
      indexedModel 56 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (coverageDAction row) 56 raw 0#usize := by
  exact guard3_coverage_d_loop_spec platform raw row 0#usize

#print axioms result_ite_ok
#print axioms guard3_coverage_d_body_spec
#print axioms guard3_coverage_d_loop_spec
#print axioms guard3_coverage_d_spec
end PTOP.R2L.C
end
