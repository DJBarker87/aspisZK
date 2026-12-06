import AspisRR326Terminal

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round326
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft
open OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round320 AspisRR.Round322
open AspisRR.Round324 AspisRR.Round325
attribute [local instance] Classical.propDecidable

/-- Consistency at an indexed boundary is inherited from the actual oracle execution. -/
theorem submission_consistent (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocks node tape C D d H = pre ++ KBlk.sub L inp ok V :: post) :
    ∀ av ∈ (submissionObservation pre L V inp ok).1, av.2 = H av.1 := by
  intro av member
  apply FS.eval_consistent H (erase (genNK node tape C D d)) av
  rw [← congrArg Prod.fst (run_projection H (genNK node tape C D d)),
    (blocks_run node tape C D d H).1,split]
  change av ∈ pre.flatMap KBlk.log ++ L ++ V at member
  simpa only [List.flatMap_append,List.flatMap_cons,KBlk.log,List.append_assoc] using
    (List.mem_append_left (post.flatMap KBlk.log) member)

/-- The actual indexed experiment discharges both consistency and terminal
replay acceptance in the semantic recovery step. -/
theorem indexed_information_or_terminal (node : NodeAddress) {n k : Nat}
    (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks node tape C D (RoundKS14.decision (childrenNode node)) H =
      pre ++ KBlk.sub L inp true V :: post)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree) (event pos : Nat) (l : Leaf)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind j v)
    (built : Semantics.Instance v id t (committedRoot p kind))
    (bound : pos < 22)
    (read : Semantics.LeafRead node (submissionObservation pre L V inp true) v event t l)
    (owner : l.instanceId = id) (root : l.root = committedRoot p kind)
    (address : l.address = leaf p kind pos) :
    Semantics.KnownLabel node (pre.flatMap KBlk.vis) id l.label ∨
      Semantics.TerminalArm node D (RoundKS14.decision (childrenNode node))
        (submissionObservation pre L V inp true) :=
  information_or_terminal node D (submissionObservation pre L V inp true) H
    (submission_consistent node tape C D _ H pre post L V inp true split)
    p q kind j v id t event pos l candidate built rfl
    (indexed_terminal_replay node tape C D _ H pre post L V inp split).2
    bound read owner root address

/-- In the retained acceptedResidual event every such authenticated owning-read
label is already historically known. This is a coverage statement, not a mass estimate. -/
theorem indexed_residual_known_label (node : NodeAddress) {n k : Nat}
    (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks node tape C D (RoundKS14.decision (childrenNode node)) H =
      pre ++ KBlk.sub L inp true V :: post)
    (iv : State) (Q : Nat) (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (residual : acceptedResidual node D (RoundKS14.decision (childrenNode node)) iv Q T coins
      (submissionObservation pre L V inp true))
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree) (event pos : Nat) (l : Leaf)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind j v)
    (built : Semantics.Instance v id t (committedRoot p kind))
    (bound : pos < 22)
    (read : Semantics.LeafRead node (submissionObservation pre L V inp true) v event t l)
    (owner : l.instanceId = id) (root : l.root = committedRoot p kind)
    (address : l.address = leaf p kind pos) :
    Semantics.KnownLabel node (pre.flatMap KBlk.vis) id l.label := by
  rcases indexed_information_or_terminal node tape C D H pre post L V inp split
      p q kind j v id t event pos l candidate built bound read owner root address with known | terminal
  · exact known
  · exact False.elim (residual.2.1 terminal)

#print axioms submission_consistent
#print axioms indexed_information_or_terminal
#print axioms indexed_residual_known_label
end AspisRR.Round326
end
