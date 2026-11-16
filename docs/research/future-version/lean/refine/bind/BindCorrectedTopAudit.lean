import AspisR33FailureBoundModel
import AspisR33Correspondence
import Lean.Util.FoldConsts

/-! Read-only constant walk of the corrected mathematical roots. No proof
hypothesis or implementation-refinement theorem is introduced by this audit. -/
open Lean Elab Command
set_option maxRecDepth 4096
set_option pp.universes true
set_option pp.proofs false
#print axioms AspisR33.FailureBoundModel.final_decoding40
#print axioms AspisR33.FailureBoundModel.hq_of_done
#print AspisR33.exp
#print AspisR1.RawRecordedOracleExtractionMassBin.failureMass
#print AspisPerStep.RowStarts.capMax
#print AspisRowStarts40.verifierCharge40
#print AspisR33.FailureBoundModel.failure_bound40P_model
#print axioms AspisR33.FailureBoundModel.failure_bound40P_model
#print AspisR33.FailureBoundModel.failure_le_per_query_model
#print axioms AspisR33.FailureBoundModel.failure_le_per_query_model
#print AspisR33.Correspondence.effectiveProof_eq
#print axioms AspisR33.Correspondence.effectiveProof_eq
#print AspisR33.Correspondence.execution_agreement
#print axioms AspisR33.Correspondence.execution_agreement
#print AspisR33.Correspondence.verifier_effective
#print axioms AspisR33.Correspondence.verifier_effective
#print AspisR33.Correspondence.claims_canonical
#print axioms AspisR33.Correspondence.claims_canonical
#print AspisR33.Correspondence.derived_canonical
#print axioms AspisR33.Correspondence.derived_canonical
#print AspisR33.Correspondence.finalPart_iff
#print axioms AspisR33.Correspondence.finalPart_iff
#print AspisR33.Correspondence.verify_iff
#print axioms AspisR33.Correspondence.verify_iff
#print AspisR33.Correspondence.typed_row33
#print axioms AspisR33.Correspondence.typed_row33
#print AspisR33.Correspondence.decision_eq
#print axioms AspisR33.Correspondence.decision_eq
#print AspisR33.Correspondence.run_effective
#print axioms AspisR33.Correspondence.run_effective
#print AspisR33.Correspondence.run_agreement
#print axioms AspisR33.Correspondence.run_agreement
#print AspisR33.Correspondence.old_accepts_new
#print axioms AspisR33.Correspondence.old_accepts_new
#print AspisR33.Correspondence.new_accepts_old
#print axioms AspisR33.Correspondence.new_accepts_old
#print AspisR33.Correspondence.prover_accepted_iff
#print axioms AspisR33.Correspondence.prover_accepted_iff

run_cmd do
  let env ← getEnv
  for m in [`R1PublicSourceRawSuccess, `R1PublicSourceBoundary, `PublicRawAmountGuardAgreement] do
    if env.header.moduleNames.contains m then
      throwError m!"blocked old decode-helper module imported: {m}"
  logInfo "BLOCKED_HELPER_IMPORTS_ABSENT"
  let roots : List Name := [``AspisR33.FailureBoundModel.failure_bound40P_model, ``AspisR33.FailureBoundModel.failure_le_per_query_model, ``AspisR33.Correspondence.effectiveProof_eq, ``AspisR33.Correspondence.execution_agreement, ``AspisR33.Correspondence.verifier_effective, ``AspisR33.Correspondence.claims_canonical, ``AspisR33.Correspondence.derived_canonical, ``AspisR33.Correspondence.finalPart_iff, ``AspisR33.Correspondence.verify_iff, ``AspisR33.Correspondence.typed_row33, ``AspisR33.Correspondence.decision_eq, ``AspisR33.Correspondence.run_effective, ``AspisR33.Correspondence.run_agreement, ``AspisR33.Correspondence.old_accepts_new, ``AspisR33.Correspondence.new_accepts_old, ``AspisR33.Correspondence.prover_accepted_iff]
  let mut todo := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : List Name := []
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if !seen.contains n then
      seen := seen.insert n
      if let some ci := env.checked.get.find? n then
        todo := ci.type.getUsedConstants.toList ++ todo
        if let some v := ci.value? true then
          todo := v.getUsedConstants.toList ++ todo
        match ci with
        | .axiomInfo _ => axioms := n :: axioms
        | .inductInfo v => todo := v.ctors ++ todo
        | _ => pure ()
  logInfo m!"CONSTANT_WALK_COUNT {seen.size}"
  for n in seen.toList do
    if n.toString.startsWith "Aspis" || n.toString.startsWith "R0P" then
      logInfo m!"CONSTANT_WALK_MODEL {n}"
  for n in axioms do
    logInfo m!"CONSTANT_WALK_AXIOM {n}"
    unless n == ``propext || n == ``Classical.choice || n == ``Quot.sound do
      throwError m!"unaccepted model axiom: {n}"
  for n in [``R0P.Public, ``AspisR1.SemanticPublicWire.parsePublic,
      ``AspisR1.SemanticPublicWire.decodeAfter,
      ``AspisR1.SemanticPublicWire.readDestination,
      ``R0P.Public.pool, ``R0P.Public.deploymentDomain, ``R0P.Public.destination,
      ``AspisR1.SemanticPublicWire.Common.pool,
      ``AspisR1.SemanticPublicWire.Common.deploymentDomain,
      ``AspisR1.SemanticPublicWire.Common.destination,
      ``AspisR1.PublicOptionShape.canonical] do
    unless seen.contains n do
      throwError m!"corrected public-path constant missing: {n}"
    logInfo m!"CORRECTED_CONSTANT_PRESENT {n}"
  for n in [``AspisR1.SemanticPublicWire.parsePublic,
      ``AspisR1.SemanticPublicWire.decodeAfter,
      ``AspisR1.PublicOptionShape.canonical] do
    let some ci := env.find? n | throwError m!"missing {n}"
    logInfo m!"CORRECTED_DEFINITION {n}\n{ci.value?.get!}"
