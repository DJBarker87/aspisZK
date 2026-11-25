import AspisRR329Cuts

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round329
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

/-- A family already read at a submission prefix has its earliest full-run
cut within that prefix. The full-run origin and actual beforeCalls are kept. -/
theorem earliest_in_prefix {O Block : Type} [Nonempty Block]
    (H : Bytes → State) (T : Trace SRun O) (address : Block → Bytes)
    (prefix tail : List (Bytes × State)) (whole : (run H T).1 = prefix ++ tail)
    (recorded : ∀ b, Read prefix (address b)) :
    ∃ (d : Block) (j : Nat) (f : Round72.QueryCut),
      (Round72.cuts H T [] [])[j]? = some f ∧
      f.address = address d ∧ f.beforeLog.length = j ∧
      (run H T).2.2.1[j]? = some f.origin ∧
      (∀ b i, i < j → ∀ value, prefix[i]? ≠ some (address b,value)) ∧
      (eval H (Round105.prefixProgram j T [] [])).2 = some (Round105.prefixOfCut f) ∧
      (∃ later, prefix = f.beforeLog ++ (f.address,f.answer)::later) := by
  have globalRead (b : Block) : Read (run H T).1 (address b) := by
    obtain ⟨av,mem,addr⟩ := List.mem_map.mp (recorded b)
    rw [whole]
    exact List.mem_map.mpr ⟨av,List.mem_append_left _ mem,addr⟩
  obtain ⟨d,j,f,atCut,addr,answer,len,origin,earliest,program,cutLog,calls⟩ :=
    earliest_cut H T address globalRead
  have localToGlobal (i : Nat) (av : Bytes × State) (hit : prefix[i]? = some av) :
      (run H T).1[i]? = some av := by
    rw [whole,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1]
    exact hit
  obtain ⟨value,localRead⟩ := Round95.firstIdx_read prefix (address d) (recorded d)
  have jBound : j < prefix.length := by
    have le : j ≤ firstIdx (address d) prefix := by
      by_contra no
      exact earliest d _ (by omega) value (localToGlobal _ _ localRead)
    have lt := (List.getElem?_eq_some_iff.mp localRead).1
    omega
  have localHit : prefix[j]? = some (f.address,f.answer) := by
    have hit := (Round73.indexed_cut H T [] [] j f atCut).2.2.1
    rw [whole,List.getElem?_append_left jBound] at hit
    exact hit
  have before : prefix.take j = f.beforeLog := by
    obtain ⟨after,split⟩ := cutLog
    have eq := congrArg (List.take j) (whole.symm.trans split)
    simpa only [List.take_append,Nat.sub_eq_zero_of_le (Nat.le_of_lt jBound),
      List.take_zero,List.append_nil,← len,List.take_length,Nat.sub_self] using eq
  refine ⟨d,j,f,atCut,addr,len,origin,?_,program,⟨prefix.drop (j+1),?_⟩⟩
  · intro b i hi value hit
    exact earliest b i hi value (localToGlobal i _ hit)
  · have drop := List.drop_eq_getElem_cons jBound
    have val : prefix[j] = (f.address,f.answer) := by
      exact Option.some.inj ((List.getElem?_eq_getElem jBound).symm.trans localHit)
    have split := List.take_append_drop j prefix
    rw [drop,val,before] at split
    exact split.symm

/-- Acceptance supplies all eight real query reads on the selected prefix.
The node and decision are the same as in that prefix experiment. -/
theorem indexed_query_reads (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks node tape C D (RoundKS14.decision (childrenNode node)) H =
      pre ++ KBlk.sub L inp true V :: post)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind index : Nat) (v : Invocation SRun)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind index v) :
    ∀ d : Fin 8, Read (submissionObservation pre L V inp true).1
      (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val) := by
  obtain ⟨P,replayed,inputEq,parsed,query⟩ :=
    indexed_candidate_prefix node tape C D H pre post L V inp split p q kind index v candidate
  obtain ⟨c,word,b,initial,payload,recorded⟩ := parsed_prefix D
    (RoundKS14.decision (childrenNode node)) P
    (Semantics.oracle (submissionObservation pre L V inp true)) p parsed
  intro d
  have queryRead := Round98.query_squeeze_read D
    (Semantics.oracle (submissionObservation pre L V inp true)) (input P _).statement
    (input P _).proof (b 31) (payload 31 (by omega) (by omega)) d.val d.isLt
  have mem := row_inclusion D (RoundKS14.decision (childrenNode node)) P
    (Semantics.oracle (submissionObservation pre L V inp true)) 31 (by omega) _ queryRead
  rw [replayed] at mem
  have payloadEq : queryPayload (input P (Semantics.oracle (submissionObservation pre L V inp true))).proof = b 31 := by
    simp only [queryPayload,payload 31 (by omega) (by omega)]
  refine List.mem_map.mpr ⟨_,mem,?_⟩
  rw [← inputEq]
  simp only [actualQueryInput,payloadEq]

/-- The earliest selected read is a real full-genNK cut. Its origin is not
filtered and all eight challenge addresses are absent from the strict prefix.
No owner or inventory availability is asserted here. -/
theorem indexed_earliest_cut (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks node tape C D (RoundKS14.decision (childrenNode node)) H =
      pre ++ KBlk.sub L inp true V :: post)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind index : Nat) (v : Invocation SRun)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind index v) :
    ∃ (d : Fin 8) (j : Nat) (f : Round72.QueryCut),
      (Round72.cuts H (genNK node tape C D (RoundKS14.decision (childrenNode node))) [] [])[j]? = some f ∧
      f.address = actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val ∧
      f.beforeLog.length = j ∧
      (run H (genNK node tape C D (RoundKS14.decision (childrenNode node)))).2.2.1[j]? = some f.origin ∧
      (∀ block : Fin 8, ∀ i, i < j → ∀ value,
        (submissionObservation pre L V inp true).1[i]? ≠
          some (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp block.val,value)) ∧
      (eval H (Round105.prefixProgram j
        (genNK node tape C D (RoundKS14.decision (childrenNode node))) [] [])).2 =
          some (Round105.prefixOfCut f) ∧
      (∃ later, (submissionObservation pre L V inp true).1 =
        f.beforeLog ++ (f.address,f.answer)::later) := by
  apply earliest_in_prefix H (genNK node tape C D (RoundKS14.decision (childrenNode node)))
    (fun d : Fin 8 => actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val)
    (submissionObservation pre L V inp true).1 (post.flatMap KBlk.log)
  · rw [(blocks_run node tape C D _ H).1,split]
    simp only [submissionObservation,List.flatMap_append,List.flatMap_cons,KBlk.log,List.append_assoc]
  · exact indexed_query_reads node tape C D H pre post L V inp split p q kind index v candidate

#print axioms earliest_in_prefix
#print axioms indexed_query_reads
#print axioms indexed_earliest_cut
end AspisRR.Round329
end
