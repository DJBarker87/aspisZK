import AspisRR334Receipts

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round334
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

/-- At an actual selected challenge cut, every committed-root target and
canonical producer is in that cut's strict prefix under the full oracle. -/
theorem selected_candidate_cut_receipts {s n k : Nat} (node : NodeAddress)
    (sample : Nat → Fin s → Program Bytes State Public)
    (code : Fin s → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Fin s) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (aligned : ReceiptAligned decision) (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample code nc pc D decision H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (campaign sample code nc pc D decision C))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (campaign sample code nc pc D decision C))))
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind j v)
    (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H (campaign sample code nc pc D decision C) [] [])[i]? = some f)
    (d : Fin 8)
    (address : f.address = actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val) :
    ∃ (c : State) (pay : Nat → Bytes),
      BuildRecorded H f.beforeLog inp.statement c pay (64+d.val) ∧
      f.address = Fixed.challengeInput (buildState H inp.statement c pay (64+d.val)) ∧
      (∀ kind : Fin 3, ∃ (target : Fin 5) (a : Bytes) (answer : State),
        (a,answer) ∈ f.beforeLog ∧ BinRawByteCollisionTargets.pred target a = some (committedRoot p kind.val)) := by
  let T := campaign sample code nc pc D decision C
  have projection := congrArg Prod.fst (run_projection H T)
  have full := (blocksAt_run sample code nc pc D decision H C 0 Round168.Fixed.initial [] [] 0 []).1
  rw [split] at full
  have included : ∀ av ∈ (submissionObservation pre L V inp true).1, av ∈ (run H T).1 := by
    intro av member
    rw [full]
    simpa only [submissionObservation,List.flatMap_append,List.flatMap_cons,KBlk.log,List.append_assoc] using
      List.mem_append_left (post.flatMap KBlk.log) member
  obtain ⟨c,pay,queries,targets⟩ := selected_candidate_receipt_join node sample code nc pc D decision aligned
    C H pre post L V inp split p q kind j v candidate
  have recorded : BuildRecorded H (run H T).1 inp.statement c pay (64+d.val) :=
    fun av mem => included av ((queries d).1 av mem)
  obtain ⟨tail,whole⟩ := (Round72.cut_prefix H T [] [] f (List.mem_of_getElem? cut)).1
  simp only [List.nil_append] at whole
  have canonical := address.trans (queries d).2
  have prefixRecorded : BuildRecorded H f.beforeLog inp.statement c pay (64+d.val) := by
    apply recorded_prefix H iv Q (run H T).1 f.beforeLog tail f.address f.answer whole
      (by rw [projection]; exact FS.eval_consistent H _) (by rw [projection]; exact budget)
      (by change ¬ hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q) emptyTable (run H T).1;
          rw [projection]; exact clean)
      inp.statement c pay (64+d.val) recorded
    refine ⟨4,?_⟩
    rw [canonical,BinRawByteCollisionTargets.pred_prefix]
    apply BinRawByteCollisionTargets.prefix_of_take
    simp [Fixed.challengeInput,List.take_append,bytes_length]
  refine ⟨c,pay,prefixRecorded,canonical,?_⟩
  intro kind
  obtain ⟨target,parsed⟩ := targets kind
  have phase : rootPhase kind.val ≤ 64+d.val := by unfold rootPhase; split <;> (try split) <;> omega
  have receipt := Round110.recorded_le H f.beforeLog inp.statement c pay (rootPhase kind.val)
    (64+d.val) phase prefixRecorded
  exact ⟨target,buildAddress H inp.statement c pay (rootPhase kind.val),
    buildState H inp.statement c pay (rootPhase kind.val),receipt _ (buildAddress_mem H _ _ _ _),parsed⟩

/-- The owner interval split needs only the named chronological provider.
Completion gives an actually available call; the other intervals retain exact offsets. -/
theorem campaign_owner_interval {s n k : Nat} (c : Nat)
    (sample : Nat → Fin s → Program Bytes State Public)
    (code : Fin s → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed s c code)
    (nc pc : Nat → Fin s) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (C : CampNK n k) (H : Bytes → State) (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H (campaign sample code nc pc D decision C) [] [])[i]? = some f)
    (v : Invocation SRun) (member : v ∈ (run H (campaign sample code nc pc D decision C)).2.2.2) :
    (v ∈ f.beforeCalls ∧ v.history.log.length + v.call.log.length ≤ i) ∨
    (v.history.log.length ≤ i ∧ i < v.history.log.length + v.call.log.length) ∨
    i < v.history.log.length := by
  have length := congrArg List.length
    (campaign_visit_decomposition c sample code provider nc pc D decision C H v member)
  simp only [List.length_append] at length
  by_cases completed : v.history.log.length + v.call.log.length ≤ i
  · exact Or.inl ⟨Round330.completed_at_cut H _ [] [] i f cut v member (by omega),completed⟩
  · by_cases started : v.history.log.length ≤ i
    · exact Or.inr (Or.inl ⟨started,by omega⟩)
    · exact Or.inr (Or.inr (by omega))

#print axioms selected_candidate_cut_receipts
#print axioms campaign_owner_interval
end AspisRR.Round334
end
