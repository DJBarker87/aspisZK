import AspisGeomHweightsProved
import AspisGeomHsecondOCAProved
import AspisAcceptanceJoinOCA
import AspisStage2TransportOCA

/-! Audit the concrete closures beside their authenticated join consumers. -/
set_option autoImplicit false
#print axioms AspisRefine.geomFact_equalityTables
#print axioms AspisRefine.Join.hweights_proved
#print axioms AspisRefine.Join.hsecond_oca_proved
#check @AspisRefine.Join.acceptance_join_oca
#check @AspisRefine.Join.hweights_proved
#check @AspisRefine.Join.hsecond_oca_proved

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
  IO.FS.writeFile "/home/dombarker/project-offloads/future-version-20261111/p0/geom/r8-import-graph.tsv"
    (String.intercalate "\n" out.toList ++ "\n")
  for n in [`AspisRefine.geomFact_equalityTables, `AspisRefine.Join.hweights_proved,
      `AspisRefine.Join.hsecond_oca_proved] do
    let ci ← getConstInfo n
    logInfo m!"STATEMENT {n}: {ci.type}"
  logInfo m!"modules {names.size} edges {out.size}"
