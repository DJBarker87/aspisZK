import AspisRR327Indexed
import AspisRR327Scanner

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

/-- The prefix read budget is inherited from the complete interleaved log. -/
theorem submission_read_budget (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocks node tape C D d H = pre ++ KBlk.sub L inp ok V :: post) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (genNK node tape C D d))).1 ≤ Q) :
    firstReads emptyTable (submissionObservation pre L V inp ok).1 ≤ Q := by
  have bound := TraceAppend.firstReads_le_append emptyTable
    (submissionObservation pre L V inp ok).1 (post.flatMap KBlk.log)
  apply bound.trans
  have full := congrArg Prod.fst (run_projection H (genNK node tape C D d))
  rw [(blocks_run node tape C D d H).1,split] at full
  rw [← full] at budget
  simpa only [List.flatMap_append,List.flatMap_cons,KBlk.log,List.append_assoc,
    submissionObservation] using budget

/-- Every actual challenge-read occurrence in an indexed residual has its
scanner producer chain in the strict chronological prefix. The bound and the
collision exclusion are derived from the existing budget and residual event.
This theorem retains the coverage implication; it does not assert that the
historical opening inventory satisfies its antecedent. -/
theorem indexed_residual_scanner (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks node tape C D (RoundKS14.decision (childrenNode node)) H =
      pre ++ KBlk.sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))).1 ≤ Q)
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (residual : acceptedResidual node D (RoundKS14.decision (childrenNode node)) iv Q T coins
      (submissionObservation pre L V inp true))
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind j v)
    (d : Fin 8) (before after : List (Bytes × State)) (answer : State)
    (cut : (submissionObservation pre L V inp true).1 = before ++
      (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val,answer)::after) :
    ∀ S : Finset (Fin 262144), Round96.rawChoice q ⊆ S →
      ChainInside node (Semantics.oracle (submissionObservation pre L V inp true)) before
        (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val) d.val S := by
  obtain ⟨P,replayed,inputEq,parsed,query⟩ :=
    indexed_candidate_prefix node tape C D H pre post L V inp split p q kind j v candidate
  have localBudget := submission_read_budget node tape C D _ H pre post L V inp true split Q budget
  have clean : ¬ BinCombinedMerkleCollision.Coll iv Q
      ((submissionObservation pre L V inp true).1,()) := residual.2.2.1
  have result := parsed_prefix_scanner node D (RoundKS14.decision (childrenNode node)) P
    (Semantics.oracle (submissionObservation pre L V inp true)) iv Q p q parsed query
    (by rw [replayed]; exact localBudget) (by rw [replayed]; exact clean)
    d.val d.isLt before after answer (by rw [replayed,inputEq]; exact cut)
  simpa only [inputEq] using result

#print axioms submission_read_budget
#print axioms indexed_residual_scanner
end AspisRR.Round327
end
