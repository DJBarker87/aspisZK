import AspisX2.Funs
import Lean

/-! Definition census: traverse emitted declaration types and bodies. Standard
Lean, Mathlib and Aeneas declarations are leaves of this source census. -/
open Lean Elab Command

private def emitted (n : Name) : Bool :=
  ["AspisX1", "AspisX2", "AspisShared"].any (fun s => (Name.mkSimple s).isPrefixOf n)

private partial def visit (env : Environment) (n : Name)
    (seen : NameSet) : NameSet := Id.run do
  if seen.contains n || !emitted n then return seen
  let mut seen := seen.insert n
  if let some ci := env.find? n then
    let es := ci.type.getUsedConstants ++ (ci.value?.map Expr.getUsedConstants).getD #[]
    for d in es do seen := visit env d seen
  return seen

run_cmd do
  let env ← getEnv
  for root in [``AspisX2.aspis_statement.poseidon2.permute_optimized_untraced,
      ``AspisX2.aspis_statement.poseidon2.hash_fields,
      ``AspisX2.aspis_statement.pool_v1.format.pool_v1_note_commitment] do
    logInfo m!"ROOT {root}"
    let names := (visit env root {}).toArray.qsort (fun a b => a.toString < b.toString)
    for n in names do
      let some ci := env.find? n | continue
      let kind := match ci with
        | .axiomInfo _ => "OPAQUE"
        | .defnInfo _ => "BODY"
        | .thmInfo _ => "PROOF"
        | .opaqueInfo _ => "OPAQUE-BODY"
        | _ => "TYPE"
      logInfo m!"{kind} {n}"

#print axioms AspisX2.aspis_statement.poseidon2.permute_optimized_untraced
#print axioms AspisX2.aspis_statement.poseidon2.hash_fields
#print axioms AspisX2.aspis_statement.pool_v1.format.pool_v1_note_commitment
