import AspisRR327Positions

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round327
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft
open OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
open AspisOneTx AspisR33 AspisR33.Run
open AspisRR.Round77
attribute [local instance] Classical.propDecidable

open AspisRR.Round226 AspisRR.Round228 AspisRR.Round320 AspisRR.Round322
open AspisRR.Round323 AspisRR.Round324 AspisRR.Round325 AspisRR.Round326

/-- Position-level historical recovery is now a consequence of the residual,
not an extra known-label premise. The only additional event exclusion is the
already charged collision on the complete execution. -/
theorem indexed_residual_position (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks node tape C D (RoundKS14.decision (childrenNode node)) H =
      pre ++ KBlk.sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))))
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (residual : acceptedResidual node D (RoundKS14.decision (childrenNode node)) iv Q T coins
      (submissionObservation pre L V inp true))
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree) (event pos : Nat) (l : Leaf)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind j v)
    (built : Semantics.Instance v id t (committedRoot p kind)) (bound : pos < 22)
    (read : Semantics.LeafRead node (submissionObservation pre L V inp true) v event t l)
    (owner : l.instanceId = id) (root : l.root = committedRoot p kind)
    (address : l.address = leaf p kind pos) :
    ∃ a w m, a < (pre.flatMap KBlk.vis).length ∧ (pre.flatMap KBlk.vis)[a]? = some w ∧
      Semantics.Visible node w m ∧ m.instanceId = id ∧ m.position = l.position := by
  have known := indexed_residual_known_label node tape C D H pre post L V inp split
    iv Q T coins residual p q kind j v id t event pos l candidate built bound read owner root address
  rw [← owner] at known
  obtain ⟨a,w,m,prior,hit,visible,instanceEq,position⟩ := known_label_position node width head
    tape C D _ H pre post L V inp true split iv Q budget clean residual.2.2.2.1
    j v candidate.2.2.2.1 event t l read known
  exact ⟨a,w,m,prior,hit,visible,instanceEq.trans owner,position⟩

#print axioms indexed_residual_position
end AspisRR.Round327
end
