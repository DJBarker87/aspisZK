import Tickets
import Folded
import Running

/- Two external declarations represent SHA-256 in the translated driver.
Abstract both of them, including calls under closures and loop bodies. The
kernel checks the transformed declarations and the stopping theorem. -/
namespace V2.ClientProof.Shared
open Lean AspisV2Client

private def hostName := ``AspisV2Client.aspis_prover.host_hashv
private def fastName := ``AspisV2Client.speed_kernels.sha256_fast.sha256
private def renamed (n : Name) := `ClientHash ++ n

partial def abstractHash (n : Name) (a b : Expr) :
    StateT (NameMap Bool) CoreM Unit := do
  if (← get).contains n then return
  let pub := privateToUserName n
  unless [`AspisV2Client, `V2.ClientProof.Interval].any (·.isPrefixOf pub) do return
  if (← getEnv).contains (renamed n) then
    modify (·.insert n true)
    return
  let info ← getConstInfo n
  let some val := info.value? (allowOpaque := true) | return
  modify (·.insert n false)
  for k in info.type.getUsedConstants ++ val.getUsedConstants do
    abstractHash k a b
  let seen ← get
  let rewrite (e : Expr) := e.replace fun
    | .const k us =>
      if k == hostName then some a else if k == fastName then some b
      else if seen.find? k == some true then some (mkApp2 (.const (renamed k) us) a b)
      else none
    | _ => none
  let ty := rewrite info.type
  let body := rewrite val
  if ty == info.type && body == val then return
  let hostTy := (← getConstInfo hostName).type
  let fastTy := (← getConstInfo fastName).type
  let ty' := mkForall `host .default hostTy
    (mkForall `fast .default fastTy (ty.abstract #[a,b]))
  let body' := mkLambda `host .default hostTy
    (mkLambda `fast .default fastTy (body.abstract #[a,b]))
  let newName := renamed n
  let base : ConstantVal := ⟨newName, info.levelParams, ty'⟩
  match info with
  | .thmInfo _ => addDecl (.thmDecl ⟨base,body',[newName]⟩)
  | .defnInfo d => addDecl (.defnDecl ⟨base,body',d.hints,.safe,[newName]⟩)
  | _ => throwError "unexpected dependency {n}"
  modify (·.insert n true)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let roots := [``V2.ClientProof.Interval.cuts, ``V2.ClientProof.Interval.foldedIndependent,
      ``f5w24_prover.ProverSessionC1.start_attempt, ``f5w24_prover.ProverSessionC1.finish_c1,
      ``f5w24_prover.ProverSessionC2.finish_c2, ``f5w24_prover.ProverSessionFolded.finish_folded]
    for decl in roots do
      let (_,seen) ← (abstractHash decl (mkFVar (← mkFreshFVarId))
        (mkFVar (← mkFreshFVarId))).run {}
      logInfo m!"{decl} {hostName} {fastName} {seen.toList.length} Rechecked {(seen.toList.filter (·.2)).length} declarations"

#print axioms ClientHash.V2.ClientProof.Interval.cuts
#print axioms ClientHash.V2.ClientProof.Interval.foldedIndependent
end V2.ClientProof.Shared
