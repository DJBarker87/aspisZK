import nkwallet.join.SplitEquivCoreNK

noncomputable section
namespace V2.ClientProof.Shared.NK
open Lean

private def hostName1 := ``AspisV2Client.aspis_prover.host_hashv
private def hostName2 := ``_root_.aspis_prover.host_hashv
private def fastName1 := ``AspisV2Client.speed_kernels.sha256_fast.sha256
private def fastName2 := ``_root_.speed_kernels.sha256_fast.sha256

private def renamedSplit (n : Name) : Name :=
  if (`AspisV2ClientPin8).isPrefixOf (privateToUserName n) ||
     (`V2.ClientProof.Interval.Split.NK).isPrefixOf (privateToUserName n) ||
     (`V2.NKWallet.WorkerParityNK).isPrefixOf (privateToUserName n)
  then `ClientHashNK ++ n
  else `ClientHash ++ n

partial def abstractHashSplitNK (n : Name) (a b : Expr) :
    StateT (NameMap Bool) CoreM Unit := do
  if (← get).contains n then return
  let pub := privateToUserName n
  unless [`AspisV2ClientPin8, `V2.ClientProof.Interval.Split.NK, `V2.NKWallet.WorkerParityNK,
          `AspisV2Client, `V2.ClientProof.Interval].any (·.isPrefixOf pub) do return
  let rn := renamedSplit n
  if (← getEnv).contains rn then
    modify (·.insert n true)
    return
  let info ← getConstInfo n
  let some val := info.value? (allowOpaque := true) | return
  modify (·.insert n false)
  for k in info.type.getUsedConstants ++ val.getUsedConstants do
    abstractHashSplitNK k a b
  let seen ← get
  let rewrite (e : Expr) := e.replace fun
    | .const k us =>
      if k == hostName1 || k == hostName2 then some a
      else if k == fastName1 || k == fastName2 then some b
      else if seen.find? k == some true then some (mkApp2 (.const (renamedSplit k) us) a b)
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
    for n in [``V2.ClientProof.Interval.Split.NK.splitEqMono_of_req,
              ``V2.ClientProof.Interval.Split.NK.splitEqMono] do
      let (_, seen) ← (abstractHashSplitNK n
        (mkFVar (← mkFreshFVarId)) (mkFVar (← mkFreshFVarId))).run {}
      logInfo m!"{n}: visited {seen.toList.length}, abstracted {(seen.toList.filter (·.2)).length}"
end V2.ClientProof.Shared.NK

namespace V2.ClientProof.Interval.Split.NK
open Aeneas Aeneas.Std Result AspisV2Client f5w24_prover
open V2.ClientProof.Interval (Seed Output reversals)
open V2.ClientProof.Interval.Split (DropTransparent thenOk)
open V2.ClientProof.Dispatch (work branch receive send)
open Coupling Sound.RO Sound.RO.Exchange
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem remaining_eq_runSplitNK (H : MultiRho3.Hash) (w : WorkerScratch24)
    (op : Coordinator.Next ProverSessionC1) :
    Seeded.NK.remainingNK H w op =
    Fourteen.Worker.serial (Coordinator.finish
      (ClientHashNK.V2.ClientProof.Interval.Split.NK.runSplit (host H) (fast H) w op)) := by
  have hp1 : Interval.pos (Fourteen.Worker.units .c1) = 2048#usize :=
    UScalar.eq_of_val_eq (Interval.pos_val .c1 2048 le_rfl)
  have hp2 : Interval.pos (Fourteen.Worker.units .c2) = 2048#usize :=
    UScalar.eq_of_val_eq (Interval.pos_val .c2 2048 le_rfl)
  have hp3 : Interval.pos (Fourteen.Worker.units .folded) = 8192#usize :=
    UScalar.eq_of_val_eq (Interval.pos_val .folded 8192 le_rfl)
  unfold Seeded.NK.remainingNK ClientHashNK.V2.ClientProof.Interval.Split.NK.runSplit
  simp only [send, Bool.false_eq_true, ite_false, Workspace.fresh, work,
    ClientHash.V2.ClientProof.Interval.worker, hp1, hp2, hp3]
  unfold Coordinator.Next at op
  cases op with
  | div => simp only [Dispatch.branch, thenOk, Coordinator.finish, bind_div, Result.match.div]
  | vis e c => cases e; simp only [Dispatch.branch, thenOk, Coordinator.finish, bind_vis, Result.match.vis]
  | ret r =>
    cases r with
    | Err e => simp only [Dispatch.branch, thenOk, Coordinator.finish, bind_ok, Result.match.ok]
    | Ok z =>
      obtain ⟨x, a, sa⟩ := z
      simp only [Dispatch.branch, thenOk, bind_ok, Result.match.ok, uncurry, Std.bind_assoc]
      cases ClientHash.AspisV2Client.f5w24_prover.c1_subtrees_range_24 (host H) (fast H) w a.deref sa 0#usize 2048#usize with
      | div => simp only [receive, Coordinator.finish, bind_div, Result.match.div]
      | vis e c => cases e; simp only [receive, Coordinator.finish, bind_vis, Result.match.vis]
      | ret r1 =>
        obtain ⟨res1, _⟩ := r1
        cases res1 with
        | Err e => simp only [receive, Coordinator.finish, bind_ok, Result.match.ok, uncurry]
        | Ok va =>
          simp only [receive, bind_ok, Result.match.ok, uncurry, Std.bind_assoc]
          cases ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionC1.finish_c1 (host H) (fast H) x va.deref with
          | div => simp only [Dispatch.branch, Coordinator.finish, bind_div, Result.match.div]
          | vis e c => cases e; simp only [Dispatch.branch, Coordinator.finish, bind_vis, Result.match.vis]
          | ret r2 =>
            cases r2 with
            | Err e => simp only [Dispatch.branch, Coordinator.finish, bind_ok, Result.match.ok]
            | Ok z2 =>
              obtain ⟨y, b, sb⟩ := z2
              simp only [Dispatch.branch, bind_ok, Result.match.ok, uncurry, Std.bind_assoc]
              cases ClientHash.AspisV2Client.f5w24_prover.c2_subtrees_range_24 (host H) (fast H) w b.deref sb 0#usize 2048#usize with
              | div => simp only [receive, Coordinator.finish, bind_div, Result.match.div]
              | vis e c => cases e; simp only [receive, Coordinator.finish, bind_vis, Result.match.vis]
              | ret r3 =>
                obtain ⟨res3, _⟩ := r3
                cases res3 with
                | Err e => simp only [receive, Coordinator.finish, bind_ok, Result.match.ok, uncurry]
                | Ok vb =>
                  simp only [receive, bind_ok, Result.match.ok, uncurry, Std.bind_assoc]
                  cases ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionC2.finish_c2 (host H) (fast H) y vb.deref with
                  | div => simp only [Dispatch.branch, Coordinator.finish, bind_div, Result.match.div]
                  | vis e c => cases e; simp only [Dispatch.branch, Coordinator.finish, bind_vis, Result.match.vis]
                  | ret r4 =>
                    cases r4 with
                    | Err e => simp only [Dispatch.branch, Coordinator.finish, bind_ok, Result.match.ok]
                    | Ok z4 =>
                      obtain ⟨z, c, sc⟩ := z4
                      simp only [Dispatch.branch, bind_ok, Result.match.ok, uncurry, Std.bind_assoc]
                      cases ClientHash.AspisV2Client.f5w24_prover.folded_subtrees_range_24 (host H) (fast H) w c.deref sc 0#usize 8192#usize with
                      | div => simp only [receive, Coordinator.finish, bind_div, Result.match.div]
                      | vis e c => cases e; simp only [receive, Coordinator.finish, bind_vis, Result.match.vis]
                      | ret r5 =>
                        obtain ⟨res5, _⟩ := r5
                        cases res5 with
                        | Err e => simp only [receive, Coordinator.finish, bind_ok, Result.match.ok, uncurry]
                        | Ok vc => simp only [receive, bind_ok, Result.match.ok, uncurry]

theorem remainingEqMono_of_reqNK (H : MultiRho3.Hash) (drop : DropTransparent)
    (w : WorkerScratch24) (hw : WorkerScratch24.new = .ok (.Ok w))
    (hiC : SharedLoPoints) (hhiC : SharedLoPoints.new 256#usize = .ok (.Ok hiC))
    (s : CPublic) (t : CTrace) (v : Output) (x : Seeded.Inputs)
    (c : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets)
    (hreq : ∀ st b sa,
      ClientHashNK.AspisV2ClientPin8.f5w24_prover.withSecrets (host H) (fast H) s t v x c =
        .ok (.Ok (st, b, sa)) → reversals) :
    Seeded.NK.remainingNK H w (ClientHashNK.AspisV2ClientPin8.f5w24_prover.withSecrets (host H) (fast H) s t v x c) =
    Fourteen.Worker.serial (Coordinator.finish
      (ClientHashNK.AspisV2ClientPin8.f5w24_prover.withSecretsMono (host H) (fast H) s t w.shared1024 hiC v x c)) := by
  rw [remaining_eq_runSplitNK]
  have htotal : ClientHash.V2.ClientProof.Interval.Total (host H) (fast H) := fun _ => ⟨_, rfl⟩
  rw [ClientHashNK.V2.ClientProof.Interval.Split.NK.splitEqMono_of_req (host H) (fast H) drop htotal w hw hiC hhiC s t v x c hreq]

theorem remainingEqMonoNK (H : MultiRho3.Hash) (drop : DropTransparent)
    (w : WorkerScratch24) (hw : WorkerScratch24.new = .ok (.Ok w))
    (hiC : SharedLoPoints) (hhiC : SharedLoPoints.new 256#usize = .ok (.Ok hiC))
    (calls : reversals) (s : CPublic) (t : CTrace) (v : Output) (x : Seeded.Inputs)
    (c : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets) :
    Seeded.NK.remainingNK H w (ClientHashNK.AspisV2ClientPin8.f5w24_prover.withSecrets (host H) (fast H) s t v x c) =
    Fourteen.Worker.serial (Coordinator.finish
      (ClientHashNK.AspisV2ClientPin8.f5w24_prover.withSecretsMono (host H) (fast H) s t w.shared1024 hiC v x c)) :=
  remainingEqMono_of_reqNK H drop w hw hiC hhiC s t v x c (fun _ _ _ _ => calls)

#print axioms remainingEqMono_of_reqNK
#print axioms remainingEqMonoNK
end V2.ClientProof.Interval.Split.NK
