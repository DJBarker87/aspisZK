import E2EPortH13Final
set_option autoImplicit false
noncomputable section
namespace AspisE2E.PortH

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine.Payment AspisRefine.Pool
open AspisRefine.State AspisRefine.State.Log5 AspisRefine.State.Runtime6
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.State.Fold8
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisSequenceInvariants.NativeBounds32
open AspisE2E.ForestBase AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore
open AspisE2E.AsmGlue AspisE2E.AsmGlue.Class AspisE2E.AsmGlue.Custody AspisE2E.Assembly.DS
open AspisE2E.FaithfulVaultEffect AspisE2E.FaithfulJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisBlitzRustCampW2 AspisRefine.Stage2

open AspisE2E.Assembly.DS.PortS
attribute [local instance] Classical.propDecidable

/-- Extend the real post-state on its domain of successful calls.
On every other input there is no account effect. The extension is
chosen once, independently of the oracle and the campaign. -/
def reachedPost (invoke : InvocationSemantics) (post : InvocationPostState) :
    InvocationPostState := fun ix infos before =>
  if ∃ initial ret, invoke ix infos initial = .ok (.Ok ret) then
    post ix infos before else before

theorem reachedPost_success {invoke : InvocationSemantics} (post : InvocationPostState)
    {ix infos initial ret} (h : invoke ix infos initial = .ok (.Ok ret)) :
    reachedPost invoke post ix infos = post ix infos := by
  funext before
  exact if_pos ⟨initial, ret, h⟩

theorem reachedPost_frame {invoke : InvocationSemantics} {post : InvocationPostState}
    (frame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke post)
    (other : InvocationSemantics) :
    AspisContracts.RuntimeCpi.poolInvokeFrame other (reachedPost invoke post) := by
  intro ix infos initial ret before _ key ro
  unfold reachedPost
  split
  · next h =>
      obtain ⟨init,answer,run⟩ := h
      exact frame ix infos init answer before run key ro
  · rfl

variable {pool token system : solana_pubkey.Pubkey} {cellBytes : PoolCellBytes}
    {cellLamports : PoolCellLamports}
    (r : DoubleSpendRowsE2E pool token system cellBytes cellLamports)

def realVerifierPost := reachedPost (verifierInvocation r.VerifierAccepts r.response) r.verifier

/-- Build the full family from the real rows. The response is the
oracle-parametric verifier, with no predicate filtering its answer. -/
def rowsAtOracle (dc : DataCells) (lc : LamportCells) (H : Bytes → State) :
    DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports where
  systemId := r.systemId
  tokenId := r.tokenId
  hPoolNeSys := r.hPoolNeSys
  hPoolNeTok := r.hPoolNeTok
  eqRow := r.eqRow
  bytesRow := r.bytesRow
  clone := r.clone
  metas := r.metas
  builders := r.builders
  createExecute := r.createExecute
  createBoundary := r.createBoundary
  unsigned := r.unsigned
  signed := r.signed
  createMeta := r.createMeta
  allocateMeta := r.allocateMeta
  assignMeta := r.assignMeta
  transferMeta := r.transferMeta
  unsignedFrame := r.unsignedFrame
  signedFrame := r.signedFrame
  createFrame := r.createFrame
  VerifierAccepts := fun _ _ _ => True
  response := oracleInvoke dc lc H
  verifier := realVerifierPost r
  verifierBoundary := (oracle_ds_verifier_boundary_and_frame dc lc H).1
  verifierFrame := reachedPost_frame r.verifierFrame _
  execute := r.execute
  boundary := r.boundary
  frame := r.frame
  writePost := r.writePost
  writeBoundary := r.writeBoundary
  writeFrame := r.writeFrame
  lamportPost := r.lamportPost
  lamportBoundary := r.lamportBoundary
  ownerRow := by
    intro ix before key owned outside
    obtain ⟨u,s,v⟩ := r.ownerRow ix before key owned outside
    refine ⟨u,s,fun infos => ?_⟩
    unfold realVerifierPost reachedPost
    split
    · exact v infos
    · exact ⟨rfl,rfl,le_rfl⟩
  hBorrowCarried := r.hBorrowCarried
  hLamportsCarried := r.hLamportsCarried

#print axioms reachedPost_success
#print axioms reachedPost_frame
#print axioms rowsAtOracle
end AspisE2E.PortH
