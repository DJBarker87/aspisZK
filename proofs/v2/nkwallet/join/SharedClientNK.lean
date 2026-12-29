import AspisV2ClientPin8.Funs
import SharedClient
import nkwallet.join.RunningC15NK

/- Abstract the two SHA-256 external declarations (`host_hashv` and `sha256`) across
the PIN-8 `AspisV2ClientPin8` session functions (`ProverSessionC1.start_attempt`,
`ProverSessionC1.finish_c1`, `ProverSessionC2.finish_c2`, `ProverSessionFolded.finish_folded`)
and `AspisV2ClientPin8.f5w24_prover.prove_f5w24_attempt`. -/
namespace V2.ClientProof.Shared.NK
open Lean AspisV2ClientPin8

private def hostName := ``AspisV2Client.aspis_prover.host_hashv
private def hostNameRoot := ``_root_.aspis_prover.host_hashv
private def fastName := ``AspisV2Client.speed_kernels.sha256_fast.sha256
private def fastNameRoot := ``_root_.speed_kernels.sha256_fast.sha256
private def renamed (n : Name) := `ClientHashNK ++ n

partial def abstractHashNK (n : Name) (a b : Expr) :
    StateT (NameMap Bool) CoreM Unit := do
  if (← get).contains n then return
  let pub := privateToUserName n
  unless [`AspisV2ClientPin8].any (·.isPrefixOf pub) do return
  if (← getEnv).contains (renamed n) then
    modify (·.insert n true)
    return
  let info ← getConstInfo n
  let some val := info.value? (allowOpaque := true) | return
  modify (·.insert n false)
  for k in info.type.getUsedConstants ++ val.getUsedConstants do
    abstractHashNK k a b
  let seen ← get
  let rewrite (e : Expr) := e.replace fun
    | .const k us =>
      if k == hostName || k == hostNameRoot then some a
      else if k == fastName || k == fastNameRoot then some b
      else if seen.find? k == some true then some (mkApp2 (.const (renamed k) us) a b)
      else none
    | _ => none
  let ty := rewrite info.type
  let body := rewrite val
  if ty == info.type && body == val then return
  let hostTy := (← getConstInfo hostName).type
  let fastTy := (← getConstInfo fastName).type
  let ty' := mkForall `host .default hostTy
    (mkForall `fast .default fastTy (ty.abstract #[a, b]))
  let body' := mkLambda `host .default hostTy
    (mkLambda `fast .default fastTy (body.abstract #[a, b]))
  let newName := renamed n
  let base : ConstantVal := ⟨newName, info.levelParams, ty'⟩
  match info with
  | .thmInfo _ => addDecl (.thmDecl ⟨base, body', [newName]⟩)
  | .defnInfo d => addDecl (.defnDecl ⟨base, body', d.hints, .safe, [newName]⟩)
  | _ => throwError "unexpected dependency {n}"
  modify (·.insert n true)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let roots := [
      ``AspisV2ClientPin8.f5w24_prover.ProverSessionC1.start_attempt,
      ``AspisV2ClientPin8.f5w24_prover.ProverSessionC1.finish_c1,
      ``AspisV2ClientPin8.f5w24_prover.ProverSessionC2.finish_c2,
      ``AspisV2ClientPin8.f5w24_prover.ProverSessionFolded.finish_folded,
      ``AspisV2ClientPin8.f5w24_prover.prove_f5w24_attempt
    ]
    for decl in roots do
      let (_, seen) ← (abstractHashNK decl (mkFVar (← mkFreshFVarId))
        (mkFVar (← mkFreshFVarId))).run {}
      logInfo m!"{decl} {hostName} {fastName} {seen.toList.length} Rechecked {(seen.toList.filter (·.2)).length} declarations"

#print axioms ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionC1.start_attempt
#print axioms ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionC1.finish_c1
#print axioms ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionC2.finish_c2
#print axioms ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionFolded.finish_folded
#print axioms ClientHashNK.AspisV2ClientPin8.f5w24_prover.prove_f5w24_attempt
end V2.ClientProof.Shared.NK
