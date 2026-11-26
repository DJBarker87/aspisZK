import AspisRR327Recovery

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

/-- Item-29 chronological scanner consequence, retaining the explicit
coverage implication and every actual-prefix join. -/
theorem item29_indexed_residual_scanner {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks item29Node tape C D (RoundKS14.decision (RoundKS14.separatedNode)) H =
      pre ++ KBlk.sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK item29Node tape C D (RoundKS14.decision (RoundKS14.separatedNode))))).1 ≤ Q)
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (residual : acceptedResidual item29Node D (RoundKS14.decision (RoundKS14.separatedNode)) iv Q T coins
      (submissionObservation pre L V inp true))
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (candidate : Semantics.Candidate item29Node D (submissionObservation pre L V inp true) p q kind j v)
    (d : Fin 8) (before after : List (Bytes × State)) (answer : State)
    (cut : (submissionObservation pre L V inp true).1 = before ++
      (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val,answer)::after) :
    ∀ S : Finset (Fin 262144), Round96.rawChoice q ⊆ S →
      ChainInside item29Node (Semantics.oracle (submissionObservation pre L V inp true)) before
        (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val) d.val S :=
  indexed_residual_scanner item29Node tape C D H pre post L V inp split iv Q budget
    T coins residual p q kind j v candidate d before after answer cut

/-- Item 29 discharges the width and head conditions in position recovery. -/
theorem item29_indexed_residual_position
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks item29Node tape C D (RoundKS14.decision (RoundKS14.separatedNode)) H =
      pre ++ KBlk.sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK item29Node tape C D (RoundKS14.decision (RoundKS14.separatedNode))))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (genNK item29Node tape C D (RoundKS14.decision (RoundKS14.separatedNode))))))
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (residual : acceptedResidual item29Node D (RoundKS14.decision (RoundKS14.separatedNode)) iv Q T coins
      (submissionObservation pre L V inp true))
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree) (event pos : Nat) (l : Leaf)
    (candidate : Semantics.Candidate item29Node D (submissionObservation pre L V inp true) p q kind j v)
    (built : Semantics.Instance v id t (committedRoot p kind)) (bound : pos < 22)
    (read : Semantics.LeafRead item29Node (submissionObservation pre L V inp true) v event t l)
    (owner : l.instanceId = id) (root : l.root = committedRoot p kind)
    (address : l.address = leaf p kind pos) :
    ∃ a w m, a < (pre.flatMap KBlk.vis).length ∧ (pre.flatMap KBlk.vis)[a]? = some w ∧
      Semantics.Visible item29Node w m ∧ m.instanceId = id ∧ m.position = l.position :=
  indexed_residual_position item29Node item29_node_length Round321.item29_head
    tape C D H pre post L V inp split iv Q budget clean T coins residual p q kind j v
    id t event pos l candidate built bound read owner root address

#print axioms item29_indexed_residual_scanner
#print axioms item29_indexed_residual_position
end AspisRR.Round327
end
