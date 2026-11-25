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

/-- Each canonical submission boundary is an actual prefix-prover experiment,
with its input and verdict, for arbitrary node and terminal decision. -/
theorem submission_prefix_prover (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocks node tape C D d H = pre ++ KBlk.sub L inp ok V :: post) :
    ∃ P : Prover, eval H (HitMass.original D d P) =
      ((submissionObservation pre L V inp ok).1,(inp,ok)) := by
  let i := (pre.filter KBlk.isSub).length
  have count := (blocks_run node tape C D d H).2.2.2
  rw [split,List.filter_append,fs_sub,List.length_append,List.length_cons] at count
  have bound : i < k := by dsimp only [i]; omega
  let A := prodNK node tape C D d inp
  let P := RoundKS2.pre D d A i [] []
  have entry := RoundKS2.camp_get D d A H k [] [] i bound
  have boundary := campaign_entry_blocks node tape C D d inp H i bound
  rw [split,Round311.blockBoundary_selected] at boundary
  have same := Option.some.inj (entry.symm.trans boundary)
  refine ⟨P,?_⟩
  change ((eval H (HitMass.original D d P)).1,(eval H (HitMass.original D d P)).2) =
    (pre.flatMap KBlk.log ++ L ++ V,(inp,ok))
  simpa only [List.nil_append] using same

/-- The same prefix experiment replays from its own observed log. This keeps
earlier verifier reads in their original order. -/
theorem submission_prefix_replay (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocks node tape C D d H = pre ++ KBlk.sub L inp ok V :: post) :
    ∃ P : Prover, eval (Semantics.oracle (submissionObservation pre L V inp ok))
      (HitMass.original D d P) = ((submissionObservation pre L V inp ok).1,(inp,ok)) := by
  obtain ⟨P,actual⟩ := submission_prefix_prover node tape C D d H pre post L V inp ok split
  refine ⟨P,?_⟩
  calc
    _ = eval H (HitMass.original D d P) := by
      apply OracleProgramReplay.eval_eq_of_agrees
      intro a member
      rw [actual] at member
      exact OracleProgramReplay.oracleOf_eq H _
        (submission_consistent node tape C D d H pre post L V inp ok split) a member
    _ = _ := actual

/-- The candidate's parser and query vector are those of the same replayed
prefix prover, with no exchange of experiment laws. -/
theorem indexed_candidate_prefix (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks node tape C D (RoundKS14.decision (childrenNode node)) H =
      pre ++ KBlk.sub L inp true V :: post)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind j v) :
    let J := Semantics.oracle (submissionObservation pre L V inp true)
    ∃ P : Prover, eval J (HitMass.original D (RoundKS14.decision (childrenNode node)) P) =
        ((submissionObservation pre L V inp true).1,(inp,true)) ∧
      input P J = inp ∧ parseReachedS (input P J).stored (reached40 D P J) = some p ∧
      queries (take33 (reached40 D P J)) = some q := by
  intro J
  obtain ⟨P,replayed⟩ := submission_prefix_replay node tape C D _ H pre post L V inp true split
  have inputEq : input P J = inp := by
    have out := congrArg (fun r => r.2.1) replayed
    simpa only [HitMass.original_eval] using out
  obtain ⟨p',q',_,_,parsed,query,_,_⟩ := RoundKS22.accepted_parts (childrenNode node) D P J
    (by rw [replayed])
  have parsedInput := (parsedS _ _ p' parsed).1
  rw [inputEq] at parsedInput
  have candidateParse : parseSummed inp.stored = some p := candidate.1
  have samep : p' = p := Option.some.inj (parsedInput.symm.trans candidateParse)
  subst p'
  have candidateQuery : queries (take33 (reached40 D P J)) = some q := by
    unfold reached40
    rw [inputEq]
    exact candidate.2.1
  have sameq : q' = q := Option.some.inj (query.symm.trans candidateQuery)
  subst q'
  exact ⟨P,replayed,inputEq,parsed,query⟩

#print axioms submission_prefix_prover
#print axioms submission_prefix_replay
#print axioms indexed_candidate_prefix
end AspisRR.Round327
end
