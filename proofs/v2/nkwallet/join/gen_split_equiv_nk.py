#!/usr/bin/env python3
"""Port docs/v2-128/clientproof6/SplitEquiv.lean to AspisV2ClientPin8 -> SplitEquivNK.lean."""
from pathlib import Path
import sys


def main() -> None:
    v2 = Path(sys.argv[1])
    out = Path(sys.argv[2])
    s = (v2 / "clientproof6" / "SplitEquiv.lean").read_text()

    # Imports & header
    old_hdr = """import CommitEquiv
import MonoContinuation
set_option linter.unusedSimpArgs false
noncomputable section
namespace V2.ClientProof.Interval.Split
open Aeneas Aeneas.Std Result AspisV2Client f5w24_prover
open V2.ClientProof.Interval (Seed Output Total reversals subtreeSize)
open V2.ClientProof.Dispatch (work branch receive send)
open Coupling Sound.RO Sound.RO.Exchange"""

    new_hdr = """import CommitEquiv
import SplitEquiv
import nkwallet.join.MonoContinuationNK
import nkwallet.join.WorkerParityHashNK
set_option linter.unusedSimpArgs false
noncomputable section
namespace V2.ClientProof.Interval.Split.NK
open Aeneas Aeneas.Std Result
open AspisV2ClientPin8 AspisV2ClientPin8.f5w24_prover
open AspisV2Client.f5w24_prover (WorkerScratch24 SharedLoPoints PrunedArityTree ColumnsRef)
open V2.ClientProof.Interval (Seed Output Total reversals subtreeSize)
open V2.ClientProof.Interval.Split (DropTransparent thenOk thenOk_bind thenOk_ok thenOk_err
  thenOk_break thenOk_if thenOk_option thenOk_as_try thenOk_assoc worker_unpack
  c1CommitEquiv c2CommitEquiv foldedCommitEquiv)
open V2.ClientProof.Dispatch (work branch receive send)
open V2.NKWallet.WorkerParityNK
open Coupling Sound.RO Sound.RO.Exchange

theorem c1CommitEquivNK (hash : Total) (calls : reversals)
    (w : WorkerScratch24) (hw : AspisV2Client.f5w24_prover.WorkerScratch24.new = .ok (.Ok w))
    (b : Decoding.Base) (d : Decoding.Q) (salt : Seed) :
    (do
      let bytes ← serialize_c1_packed b d
      let (res, _) ← AspisV2Client.f5w24_prover.c1_subtrees_range_24 w bytes.deref salt 0#usize 2048#usize
      match res with
      | .Err e => ok (.Err e)
      | .Ok out => do
        let top ← deserialize_top_leaves out.deref
        match top with
        | .Err e => ok (.Err e)
        | .Ok leaves => do
          let o ← AspisV2ClientPin8.f5w24_prover.PrunedArityTree.from_top_leaves Host.Insts.Aspis_coreDigestDigest32 () leaves true
          match o with
          | none => ok (.Err AspisV2Client.verifier.Error.Allocation)
          | some t => ok (.Ok t)) =
    commit_c1_f5 Host.Insts.Aspis_coreDigestDigest32 () true w.shared1024 b d salt := by
  simp only [eq_f5w24_prover_serialize_c1_packed, eq_f5w24_prover_deserialize_top_leaves,
    eq_f5w24_prover_PrunedArityTree_from_top_leaves, eq_f5w24_prover_commit_c1_f5, eq_host_inst]
  exact c1CommitEquiv hash calls w hw b d salt

theorem c2CommitEquivNK (hash : Total) (calls : reversals)
    (w : WorkerScratch24) (hw : AspisV2Client.f5w24_prover.WorkerScratch24.new = .ok (.Ok w))
    (h1 h2 : Decoding.Q) (salt : Seed) :
    (do
      let bytes ← serialize_c2_packed h1 h2
      let (res, _) ← AspisV2Client.f5w24_prover.c2_subtrees_range_24 w bytes.deref salt 0#usize 2048#usize
      match res with
      | .Err e => ok (.Err e)
      | .Ok out => do
        let top ← deserialize_top_leaves out.deref
        match top with
        | .Err e => ok (.Err e)
        | .Ok leaves => do
          let o ← AspisV2ClientPin8.f5w24_prover.PrunedArityTree.from_top_leaves Host.Insts.Aspis_coreDigestDigest32 () leaves true
          match o with
          | none => ok (.Err AspisV2Client.verifier.Error.Allocation)
          | some t => ok (.Ok t)) =
    commit_c2_f5 Host.Insts.Aspis_coreDigestDigest32 () true w.shared1024 h1 h2 salt := by
  simp only [eq_f5w24_prover_serialize_c2_packed, eq_f5w24_prover_deserialize_top_leaves,
    eq_f5w24_prover_PrunedArityTree_from_top_leaves, eq_f5w24_prover_commit_c2_f5, eq_host_inst]
  exact c2CommitEquiv hash calls w hw h1 h2 salt

theorem foldedCommitEquivNK (hash : Total) (calls : reversals)
    (w : WorkerScratch24) (hw : AspisV2Client.f5w24_prover.WorkerScratch24.new = .ok (.Ok w))
    (q1 : Slice AspisV2Client.aspis_core.field.decic.Decic) (salt : Seed) :
    (do
      let bytes ← serialize_q1_packed q1
      let (res, _) ← AspisV2Client.f5w24_prover.folded_subtrees_range_24 w bytes.deref salt 0#usize 8192#usize
      match res with
      | .Err e => ok (.Err e)
      | .Ok out => do
        let top ← deserialize_top_leaves out.deref
        match top with
        | .Err e => ok (.Err e)
        | .Ok leaves => do
          let o ← AspisV2ClientPin8.f5w24_prover.PrunedArityTree.from_top_leaves Host.Insts.Aspis_coreDigestDigest32 () leaves true
          match o with
          | none => ok (.Err AspisV2Client.verifier.Error.Allocation)
          | some t => ok (.Ok t)) =
    commit_folded_g Host.Insts.Aspis_coreDigestDigest32 () true w.shared1024 q1 salt := by
  simp only [eq_f5w24_prover_serialize_q1_packed, eq_f5w24_prover_deserialize_top_leaves,
    eq_f5w24_prover_PrunedArityTree_from_top_leaves, eq_f5w24_prover_commit_folded_g, eq_host_inst]
  exact foldedCommitEquiv hash calls w hw q1 salt"""
    assert old_hdr in s, "old_hdr not found"
    s = s.replace(old_hdr, new_hdr, 1)

    # Remove duplicated DropTransparent .. thenOk_assoc (already imported from SplitEquiv!)
    i_drop = s.index("def DropTransparent : Prop :=")
    i_enc = s.index("theorem encode_record_err_semantic ")
    s = s[:i_drop] + s[i_enc:]

    # Qualify ONLY bare type names (NOT followed by `.method`!) to AspisV2Client;
    # keep every method call (`Quintic.mul`, `TranscriptF5.scalar_g`, `PointWeightsF5W24.materialize`, etc.) in AspisV2ClientPin8!
    import re
    s = s.replace("c1_subtrees_range_24", "AspisV2Client.f5w24_prover.c1_subtrees_range_24")
    s = s.replace("c2_subtrees_range_24", "AspisV2Client.f5w24_prover.c2_subtrees_range_24")
    s = s.replace("folded_subtrees_range_24", "AspisV2Client.f5w24_prover.folded_subtrees_range_24")
    s = s.replace("PrunedArityTree.root", "AspisV2ClientPin8.f5w24_prover.PrunedArityTree.root")
    s = s.replace("verifier.Error", "AspisV2Client.verifier.Error")
    s = s.replace("transport.Variant.S2", "AspisV2Client.transport.Variant.S2")
    s = s.replace("Coordinator.Next ProverSessionC1", "Coordinator.Next AspisV2Client.f5w24_prover.ProverSessionC1")
    s = s.replace("TranscriptF5 Host", "TranscriptF5 AspisV2Client.f5w24_prover.Host")
    for bare_ty in [
        "aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24",
        "aspis_statement.pool_v1.f5w24_trace.Trace24",
        "aspis_core.field.M31",
        "aspis_core.field.quintic.Quintic",
        "aspis_core.field.decic.Decic",
        "aspis_prover.state_only_entropy.StateOnlyAttemptSecrets",
        "f5w24_weights.PointWeightsF5W24",
        "f5w24_verify.TranscriptF5",
    ]:
        s = re.sub(
            r"(?<![A-Za-z0-9_.])" + re.escape(bare_ty) + r"(?![A-Za-z0-9_.])",
            "AspisV2Client." + bare_ty,
            s,
        )
    # Undo double prefix if any
    s = s.replace("AspisV2Client.AspisV2Client.", "AspisV2Client.")
    s = s.replace("AspisV2Client.f5w24_prover.AspisV2Client.f5w24_prover.", "AspisV2Client.f5w24_prover.")
    s = s.replace("AspisV2ClientPin8.f5w24_prover.AspisV2ClientPin8.f5w24_prover.", "AspisV2ClientPin8.f5w24_prover.")

    # WorkerScratch24.new and SharedLoPoints.new in theorem hypotheses come from AspisV2Client,
    # while bodies of ProverSession* / commit_* use AspisV2ClientPin8.
    s = s.replace("(hw : WorkerScratch24.new = .ok (.Ok w))",
                  "(hw : AspisV2Client.f5w24_prover.WorkerScratch24.new = .ok (.Ok w))")
    s = s.replace("(hhiC : SharedLoPoints.new 256#usize = .ok (.Ok hiC))",
                  "(hhiC : AspisV2Client.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hiC))")

    # Use clean Pin8-native wrappers so zero cross-crate Host.Insts mismatch ever enters finish* proofs!
    s = s.replace(
        "  rw [← foldedCommitEquiv hash calls w hw q1.deref folded_salt]",
        "  rw [← foldedCommitEquivNK hash calls w hw q1.deref folded_salt]",
    )
    s = s.replace(
        "  rw [← c2CommitEquiv hash calls w hw h1_coeffs h2_coeffs c2_salt]",
        "  rw [← c2CommitEquivNK hash calls w hw h1_coeffs h2_coeffs c2_salt]",
    )
    s = s.replace(
        "  rw [← c1CommitEquiv hash calls w hw base_coeffs d_coeffs c1_salt]",
        "  rw [← c1CommitEquivNK hash calls w hw base_coeffs d_coeffs c1_salt]",
    )

    # Only SharedLoPoints.new / STREAM_BLOCK / SUBTREE_LEAVES need parity at top of finish_folded
    s = s.replace(
        "    simp only [uncurry, bind_ok, ProverSessionFolded.finish_folded, hsh1024, subtreeSize, hhiC,",
        "    simp only [uncurry, bind_ok, ProverSessionFolded.finish_folded,\n"
        "      eq_f5w24_prover_SharedLoPoints_new, eq_f5w24_prover_STREAM_BLOCK,\n"
        "      eq_f5w24_prover_SUBTREE_LEAVES, hsh1024, subtreeSize, hhiC,",
    )

    # In splitEqMono_of_req, c1Roundtrip uses AspisV2Client.f5w24_prover.serialize_c1_packed & Host.Insts
    s = s.replace(
        "V2.ClientProof.Split.c1Roundtrip Host.Insts.Aspis_coreDigestDigest32 bc1 a6",
        "V2.ClientProof.Split.c1Roundtrip AspisV2Client.f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 bc1 a6",
    )
    s = s.replace(
        "exact False.elim (hno _ (by rw [hc1_ser, bind_ok]))",
        "exact False.elim (hno _ (by rw [eq_f5w24_prover_serialize_c1_packed, hc1_ser, bind_ok]))",
    )
    s = s.replace("AspisV2Client.core.mem.drop", "_root_.core.mem.drop")

    # Split into SplitEquivCoreNK.lean (pure proofs) + SplitEquivNK.lean (hash abstraction & remainingEqMonoNK)
    i_end = s.index("#print axioms splitEqMono\nend V2.ClientProof.Interval.Split")
    core_txt = s[:i_end] + "#print axioms splitEqMono\n#print axioms splitEqMono_of_req\nend V2.ClientProof.Interval.Split.NK\n"
    (out / "SplitEquivCoreNK.lean").write_text(core_txt)
    print(f"Wrote {out / 'SplitEquivCoreNK.lean'} ({len(core_txt.splitlines())} lines)")

    tail_new = """import nkwallet.join.SplitEquivCoreNK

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
"""
    (out / "SplitEquivNK.lean").write_text(tail_new)
    print(f"Wrote {out / 'SplitEquivNK.lean'} ({len(tail_new.splitlines())} lines)")


if __name__ == "__main__":
    main()
