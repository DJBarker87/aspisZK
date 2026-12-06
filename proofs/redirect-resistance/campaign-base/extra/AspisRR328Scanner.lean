import AspisRR328Size

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round328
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

open AspisRR.Round327

/-- Actual scanner inclusion in a bounded inventory, with the coverage antecedent
discharged. The inventory belongs to the completed owning call; its availability
to the earliest-read selector remains a separate chronological obligation. -/
theorem indexed_residual_call_scanner (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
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
    (id : CommitmentId) (t : Tree)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind j v)
    (built : Semantics.Instance v id t (committedRoot p kind))
    (d : Fin 8) (before after : List (Bytes × State)) (answer : State)
    (cut : (submissionObservation pre L V inp true).1 = before ++
      (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val,answer)::after) :
    ChainInside node (Semantics.oracle (submissionObservation pre L V inp true)) before
      (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val) d.val
      (Round70.pullback kind (openingInventory v id)) ∧
      (Round70.pullback kind (openingInventory v id)).card ≤ 264 := by
  obtain ⟨coverage,cap⟩ := indexed_residual_inventory node width head injective tape C D H
    pre post L V inp split iv Q budget clean T coins residual p q kind j v id t candidate built
  exact ⟨indexed_residual_scanner node tape C D H pre post L V inp split iv Q budget T coins residual
    p q kind j v candidate d before after answer cut _ coverage,cap⟩

theorem item29_indexed_residual_call_scanner
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode) H =
      pre ++ KBlk.sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)))))
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (residual : acceptedResidual item29Node D (RoundKS14.decision RoundKS14.separatedNode) iv Q T coins
      (submissionObservation pre L V inp true))
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree)
    (candidate : Semantics.Candidate item29Node D (submissionObservation pre L V inp true) p q kind j v)
    (built : Semantics.Instance v id t (committedRoot p kind))
    (d : Fin 8) (before after : List (Bytes × State)) (answer : State)
    (cut : (submissionObservation pre L V inp true).1 = before ++
      (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val,answer)::after) :
    ChainInside item29Node (Semantics.oracle (submissionObservation pre L V inp true)) before
      (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val) d.val
      (Round70.pullback kind (openingInventory v id)) ∧
      (Round70.pullback kind (openingInventory v id)).card ≤ 264 :=
  indexed_residual_call_scanner item29Node item29_node_length Round321.item29_head item29_children_injective
    tape C D H pre post L V inp split iv Q budget clean T coins residual p q kind j v id t candidate built
    d before after answer cut

#print axioms indexed_residual_call_scanner
#print axioms item29_indexed_residual_call_scanner
end AspisRR.Round328
end
