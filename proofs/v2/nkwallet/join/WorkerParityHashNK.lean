import nkwallet.join.WorkerParityNK
import nkwallet.join.SharedClientNK
import SplitEquiv

namespace V2.NKWallet.WorkerParityNK
theorem eq_host_inst :
    AspisV2ClientPin8.f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 =
    AspisV2Client.f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 := by
  unfold AspisV2ClientPin8.f5w24_prover.Host.Insts.Aspis_coreDigestDigest32
    AspisV2Client.f5w24_prover.Host.Insts.Aspis_coreDigestDigest32
  rfl
end V2.NKWallet.WorkerParityNK

namespace V2.ClientProof.Shared.NK
open Lean

private def hostName1 := ``AspisV2Client.aspis_prover.host_hashv
private def hostName2 := ``_root_.aspis_prover.host_hashv
private def fastName1 := ``AspisV2Client.speed_kernels.sha256_fast.sha256
private def fastName2 := ``_root_.speed_kernels.sha256_fast.sha256

private def renamedW (n : Name) : Name :=
  if (`AspisV2ClientPin8).isPrefixOf (privateToUserName n) ||
     (`V2.NKWallet.WorkerParityNK).isPrefixOf (privateToUserName n)
  then `ClientHashNK ++ n
  else `ClientHash ++ n

partial def abstractHashWorkerNK (n : Name) (a b : Expr) :
    StateT (NameMap Bool) CoreM Unit := do
  if (← get).contains n then return
  let pub := privateToUserName n
  unless [`AspisV2ClientPin8, `V2.NKWallet.WorkerParityNK, `AspisV2Client].any (·.isPrefixOf pub) do return
  let rn := renamedW n
  if (← getEnv).contains rn then
    modify (·.insert n true)
    return
  let info ← getConstInfo n
  let some val := info.value? (allowOpaque := true) | return
  modify (·.insert n false)
  for k in info.type.getUsedConstants ++ val.getUsedConstants do
    abstractHashWorkerNK k a b
  let seen ← get
  let rewrite (e : Expr) := e.replace fun
    | .const k us =>
      if k == hostName1 || k == hostName2 then some a
      else if k == fastName1 || k == fastName2 then some b
      else if seen.find? k == some true then some (mkApp2 (.const (renamedW k) us) a b)
      else none
    | _ => none
  let ty := rewrite info.type
  let body := rewrite val
  if ty == info.type && body == val then return
  let hostTy := (← getConstInfo hostName1).type
  let fastTy := (← getConstInfo fastName1).type
  let ty' := mkForall `host .default hostTy
    (mkForall `fast .default fastTy (ty.abstract #[a, b]))
  let body' := mkLambda `host .default hostTy
    (mkLambda `fast .default fastTy (body.abstract #[a, b]))
  let base : ConstantVal := ⟨rn, info.levelParams, ty'⟩
  match info with
  | .thmInfo _ => addDecl (.thmDecl ⟨base, body', [rn]⟩)
  | .defnInfo d => addDecl (.defnDecl ⟨base, body', d.hints, .safe, [rn]⟩)
  | _ => throwError "unexpected dependency {n}"
  modify (·.insert n true)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let roots := [
      ``V2.NKWallet.WorkerParityNK.eq_host_inst,
      ``V2.NKWallet.WorkerParityNK.eq_f5w24_prover_PrunedArityTree_from_top_leaves,
      ``V2.NKWallet.WorkerParityNK.eq_f5w24_prover_commit_c1_f5,
      ``V2.NKWallet.WorkerParityNK.eq_f5w24_prover_commit_c2_f5,
      ``V2.NKWallet.WorkerParityNK.eq_f5w24_prover_commit_folded_g
    ]
    for n in roots do
      let (_, seen) ← (abstractHashWorkerNK n
        (mkFVar (← mkFreshFVarId)) (mkFVar (← mkFreshFVarId))).run {}
      logInfo m!"{n}: visited {seen.toList.length}, abstracted {(seen.toList.filter (·.2)).length}"

#print axioms ClientHashNK.V2.NKWallet.WorkerParityNK.eq_host_inst
#print axioms ClientHashNK.V2.NKWallet.WorkerParityNK.eq_f5w24_prover_commit_c1_f5
#print axioms ClientHashNK.V2.NKWallet.WorkerParityNK.eq_f5w24_prover_commit_c2_f5
#print axioms ClientHashNK.V2.NKWallet.WorkerParityNK.eq_f5w24_prover_commit_folded_g
end V2.ClientProof.Shared.NK
