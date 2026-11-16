import AspisR33FailureBoundModel
import AspisR33Correspondence

#print axioms AspisR33.FailureBoundModel.failure_bound40P_model
#print axioms AspisR33.FailureBoundModel.failure_le_per_query_model
#print axioms AspisR33.Correspondence.effectiveProof_eq
#print axioms AspisR33.Correspondence.claims_canonical
#print axioms AspisR33.Correspondence.run_agreement
#print axioms AspisR33.Correspondence.execution_agreement
#print axioms AspisR33.Correspondence.verifier_effective
#print axioms AspisR33.Correspondence.derived_canonical
#print axioms AspisR33.Correspondence.finalPart_iff
#print axioms AspisR33.Correspondence.verify_iff
#print axioms AspisR33.Correspondence.typed_row33
#print axioms AspisR33.Correspondence.decision_eq
#print axioms AspisR33.Correspondence.run_effective
#print axioms AspisR33.Correspondence.old_accepts_new
#print axioms AspisR33.Correspondence.new_accepts_old
#print axioms AspisR33.Correspondence.prover_accepted_iff

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.header.moduleNames
  let mut out : Array String := #[]
  for i in [0:names.size] do
    let m := names[i]!
    let md := env.header.moduleData[i]!
    if md.imports.isEmpty then out := out.push s!"{m}\t"
    for imp in md.imports do
      out := out.push s!"{m}\t{imp.module}"
  IO.FS.writeFile "/home/dombarker/project-offloads/future-version-20261111/p0/env/r33-import-graph.tsv"
    (String.intercalate "\n" out.toList ++ "\n")
  logInfo m!"R33 closure modules {names.size} edges {out.size}"
