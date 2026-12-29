import nkwallet.join.SeedNK

/- Two external declarations represent SHA-256 in the translated driver.
Abstract both of them, including calls under closures and loop bodies. The
kernel checks the transformed declarations and the stopping theorem. -/
namespace V2.Coupling.NK
open Lean AspisV2Prover AspisV2ProverPin8

private def hostName := ``aspis_prover.host_hashv
private def fastName := ``speed_kernels.sha256_fast.sha256
private def renamed (n : Name) := `OpenHashPin8 ++ n

partial def abstractHash (n : Name) (a b : Expr) :
    StateT (NameMap Bool) CoreM Unit := do
  if (← get).contains n then return
  let pub := privateToUserName n
  unless [`AspisV2ProverPin8, `AspisV2Prover, `V2.Retry5.NK, `V2.ProverRefine2.NK, `V2.ProverRefine3.NK,
      `V2.ProverRefine4, `V2.ProverRefine5, `V2.Prover9].any (·.isPrefixOf pub) do return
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
    | .proj k i v =>
      if k == `V2.Prover9.Joint then some (.proj (renamed k) i v) else none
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
    let (_,seen) ← (abstractHash ``V2.Retry5.NK.driver_stop (mkFVar (← mkFreshFVarId))
      (mkFVar (← mkFreshFVarId))).run {}
    logInfo m!"Rechecked {(seen.toList.filter (·.2)).length} declarations"

#print axioms OpenHashPin8.V2.Retry5.NK.driver_stop
end V2.Coupling.NK
