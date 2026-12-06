import AspisRR335Source

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round335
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

open AspisRR.Round226 AspisRR.Round228 AspisRR.Round318 AspisRR.Round320
open AspisRR.Round322 AspisRR.Round324 AspisRR.Round325 AspisRR.Round326
open AspisRR.Round98

open AspisRR.Round331

open AspisRR.Round334

/-- The selected prefix replays under its own observed oracle, with arbitrary source code. -/
theorem selected_replay {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    {n k : Nat} (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample code nc pc D decision H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp ok V :: post) :
    ∃ P : Prover, eval (Semantics.oracle (submissionObservation pre L V inp ok))
      (HitMass.original D decision P) = ((submissionObservation pre L V inp ok).1,(inp,ok)) := by
  obtain ⟨P,actual⟩ := Round333.selected_prefix_prover sample code nc pc D decision C H
    pre post L V inp ok split
  have consistent : ∀ av ∈ (submissionObservation pre L V inp ok).1, av.2 = H av.1 := by
    rw [← show (eval H (HitMass.original D decision P)).1 = _ from congrArg Prod.fst actual]
    exact FS.eval_consistent H _
  refine ⟨P,?_⟩
  calc
    _ = eval H (HitMass.original D decision P) := by
      apply OracleProgramReplay.eval_eq_of_agrees
      intro a member
      rw [actual] at member
      exact OracleProgramReplay.oracleOf_eq H _ consistent a member
    _ = _ := actual

/-- Same-boundary reuse constructs its own candidate. No candidate or owner premise remains. -/
theorem selected_residual_candidate {s n k : Nat} (node : NodeAddress)
    (sample : Nat → Fin s → Program Bytes State Public)
    (code : Fin s → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Fin s) (D : LiteralByteProtocol.Decoder) (fallback : Input)
    (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample code nc pc D (RoundKS14.decision (childrenNode node)) H C 0
      Round168.Fixed.initial = pre ++ .sub L inp true V :: post)
    (iv : State) (Q : Nat) (coins : HonestIdeal.Coins)
    (residual : acceptedResidual node D (RoundKS14.decision (childrenNode node)) iv Q
      (submissionTraceAt sample code nc pc D (RoundKS14.decision (childrenNode node)) fallback C
        0 [] [] 0 Round168.Fixed.initial (pre.filter KBlk.isSub).length) coins
      (submissionObservation pre L V inp true)) :
    NewStatement (Semantics.view (submissionObservation pre L V inp true)) ∧
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind owner : Nat) (v : Invocation SRun),
      Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind owner v := by
  have reused := (selected_submission_reused_iff node sample code nc pc D _ fallback C H
    pre post L V inp true split coins).mp residual.1
  have fresh := reused.2.1
  have roots := (Round329.entry_root_union node (submissionObservation pre L V inp true)).mp reused.2.2
  obtain ⟨p,parsed,kind,bound,v,member,owns⟩ := roots
  obtain ⟨owner,atOwner⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨P,replayed⟩ := selected_replay sample code nc pc D _ C H pre post L V inp true split
  let J := Semantics.oracle (submissionObservation pre L V inp true)
  have inputEq : input P J = inp := by
    simpa only [HitMass.original_eval] using congrArg (fun r => r.2.1) replayed
  obtain ⟨p',q,data,parsed',query,matching⟩ := decision_receiptAligned (childrenNode node) D P J
    (by rw [replayed])
  have parsedInput : parseSummed inp.stored = some p' := by
    simpa only [inputEq] using (parsedS _ _ p' parsed').1
  have same : p' = p := Option.some.inj (parsedInput.symm.trans parsed)
  subst p'
  refine ⟨fresh,p,q,kind,owner,v,parsed,?_,bound,atOwner,owns⟩
  unfold reached40 at query
  rw [inputEq] at query
  exact query

/-- The candidate's parser and query vector are those of the same replayed
prefix prover, with no exchange of experiment laws. -/
theorem selected_candidate_prefix (node : NodeAddress) {s n k : Nat}
    (sample : Nat → Fin s → Program Bytes State Public)
    (code : Fin s → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Fin s)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample code nc pc D (RoundKS14.decision (childrenNode node)) H C 0 Round168.Fixed.initial =
      pre ++ KBlk.sub L inp true V :: post)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind j v) :
    let J := Semantics.oracle (submissionObservation pre L V inp true)
    ∃ P : Prover, eval J (HitMass.original D (RoundKS14.decision (childrenNode node)) P) =
        ((submissionObservation pre L V inp true).1,(inp,true)) ∧
      input P J = inp ∧ parseReachedS (input P J).stored (reached40 D P J) = some p ∧
      queries (take33 (reached40 D P J)) = some q := by
  intro J
  obtain ⟨P,replayed⟩ := selected_replay sample code nc pc D _ C H pre post L V inp true split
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

/-- Every challenge address is actually read at this selected boundary. -/
theorem selected_query_reads (node : NodeAddress) {s n k : Nat} (sample : Nat → Fin s → Program Bytes State Public)
    (code : Fin s → Public → History → Program Bytes State (JointCall SRun)) (nc pc : Nat → Fin s)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample code nc pc D (RoundKS14.decision (childrenNode node)) H C 0 Round168.Fixed.initial =
      pre ++ KBlk.sub L inp true V :: post)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind index : Nat) (v : Invocation SRun)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind index v) :
    ∀ d : Fin 8, Read (submissionObservation pre L V inp true).1
      (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val) := by
  obtain ⟨P,replayed,inputEq,parsed,query⟩ :=
    selected_candidate_prefix node sample code nc pc C D H pre post L V inp split p q kind index v candidate
  obtain ⟨c,word,b,initial,payload,recorded⟩ := Round327.parsed_prefix D
    (RoundKS14.decision (childrenNode node)) P
    (Semantics.oracle (submissionObservation pre L V inp true)) p parsed
  intro d
  have queryRead := Round98.query_squeeze_read D
    (Semantics.oracle (submissionObservation pre L V inp true)) (input P (Semantics.oracle (submissionObservation pre L V inp true))).statement
    (input P (Semantics.oracle (submissionObservation pre L V inp true))).proof (b 31) (payload 31 (by omega) (by omega)) d.val d.isLt
  have mem := Round327.row_inclusion D (RoundKS14.decision (childrenNode node)) P
    (Semantics.oracle (submissionObservation pre L V inp true)) 31 (by omega) _ queryRead
  rw [replayed] at mem
  have payloadEq : queryPayload (input P (Semantics.oracle (submissionObservation pre L V inp true))).proof = b 31 := by
    simp only [queryPayload,payload 31 (by omega) (by omega)]
  refine List.mem_map.mpr ⟨_,mem,?_⟩
  have samePayload : queryPayload inp.proof = b 31 := by
    simpa only [inputEq] using payloadEq
  simp only [actualQueryInput,inputEq,samePayload]

#print axioms selected_replay
#print axioms selected_residual_candidate
#print axioms selected_candidate_prefix
#print axioms selected_query_reads
end AspisRR.Round335
end
