import AspisRR334Alignment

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

/-- A symbolic producer inventory transfers to any oracle consistent with
its recorded answers. No normalization of a concrete recurrence is needed. -/
theorem recorded_transfer (J H : Bytes → State) (log : List (Bytes × State))
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (x : Public) (root : State) (pay : Nat → Bytes) (n : Nat)
    (recorded : BuildRecorded J log x root pay n) :
    buildState J x root pay n = buildState H x root pay n ∧
    buildAddress J x root pay n = buildAddress H x root pay n ∧
    BuildRecorded H log x root pay n := by
  induction n with
  | zero =>
    have last := recorded _ (buildAddress_mem J x root pay 0)
    have state : buildState J x root pay 0 = buildState H x root pay 0 := consistent _ last
    refine ⟨state,rfl,?_⟩
    simpa only [BuildRecorded,buildLog,← state] using recorded
  | succ n ih =>
    obtain ⟨prev,_,rec⟩ := ih (recorded_previous J log x root pay n recorded)
    have last := recorded _ (buildAddress_mem J x root pay (n+1))
    have address : buildAddress J x root pay (n+1) = buildAddress H x root pay (n+1) := by
      simp only [buildAddress,prev]
    have state : buildState J x root pay (n+1) = buildState H x root pay (n+1) := by
      rw [← buildAddress_state H]
      exact (consistent _ last).trans (congrArg H address)
    refine ⟨state,address,recorded_next H log x root pay n rec ?_⟩
    rw [address,state] at last
    exact last

/-- The selected accepted boundary supplies the candidate's canonical receipts
under the actual campaign oracle, including every query coordinate and root kind.
The verifier property is proved for the actual decision below. -/
theorem selected_candidate_receipt_join {Seed : Type} (node : NodeAddress)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (aligned : ReceiptAligned decision)
    {n k : Nat} (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample code nc pc D decision H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp true V :: post)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind j v) :
    ∃ (c : State) (pay : Nat → Bytes),
      (∀ d : Fin 8,
        BuildRecorded H (submissionObservation pre L V inp true).1 inp.statement c pay (64+d.val) ∧
        actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val =
          Fixed.challengeInput (buildState H inp.statement c pay (64+d.val))) ∧
      (∀ kind : Fin 3, ∃ target : Fin 5,
        BinRawByteCollisionTargets.pred target
          (buildAddress H inp.statement c pay (rootPhase kind.val)) = some (committedRoot p kind.val)) := by
  let z := submissionObservation pre L V inp true
  let J := Semantics.oracle z
  obtain ⟨P,actual⟩ := Round333.selected_prefix_prover sample code nc pc D decision C H
    pre post L V inp true split
  have consistent : ∀ av ∈ z.1, av.2 = H av.1 := by
    rw [← show (eval H (HitMass.original D decision P)).1 = z.1 from congrArg Prod.fst actual]
    exact FS.eval_consistent H _
  have replayed : eval J (HitMass.original D decision P) = (z.1,(inp,true)) := by
    calc
      _ = eval H (HitMass.original D decision P) := by
        apply OracleProgramReplay.eval_eq_of_agrees
        intro a member
        rw [actual] at member
        exact OracleProgramReplay.oracleOf_eq H z.1 consistent a member
      _ = _ := actual
  have inputEq : input P J = inp := by
    simpa only [HitMass.original_eval] using congrArg (fun r => r.2.1) replayed
  obtain ⟨p',q',data,parsed,query,matching⟩ := aligned D P J (by rw [replayed])
  have parsedInput : parseSummed inp.stored = some p' := by
    simpa only [inputEq] using (parsedS _ _ p' parsed).1
  have samep : p' = p := Option.some.inj (parsedInput.symm.trans candidate.1)
  subst p'
  have query' : queries (take33 (reached40 D P J)) = some q := by
    unfold reached40
    rw [inputEq]
    exact candidate.2.1
  have sameq : q' = q := Option.some.inj (query.symm.trans query')
  subst q'
  obtain ⟨c,word,b,initial,payload,_⟩ := Round327.parsed_prefix D decision P J p parsed
  let pay : Nat → Bytes := fun r => (b r).val
  have recs (d : Fin 8) : BuildRecorded J z.1 inp.statement c pay (64+d.val) := by
    rw [← inputEq,← show (eval J (HitMass.original D decision P)).1 = z.1 from congrArg Prod.fst replayed]
    apply canonical_recorded_queries D J _ _ c word b _ initial payload _ d.val (by omega)
    intro r hr av mem
    exact Round327.row_inclusion D decision P J r (by omega) av mem
  refine ⟨c,pay,?_,?_⟩
  · intro d
    have transfer := recorded_transfer J H z.1 consistent inp.statement c pay (64+d.val) (recs d)
    refine ⟨transfer.2.2,?_⟩
    have operand : actualQueryInput D J inp d.val =
        Fixed.challengeInput (buildState J inp.statement c pay (64+d.val)) := by
      rw [← inputEq]
      have same : queryPayload (input P J).proof = b 31 := by
        simp only [queryPayload,payload 31 (by omega) (by omega)]
      unfold actualQueryInput
      rw [same,query_state_build D J _ _ c word b initial payload d.val (by omega)]
    exact operand.trans (congrArg Fixed.challengeInput transfer.1)
  · intro kind
    have targets := parsed_matching_targets D P J p q data parsed matching kind
    rw [← canonical_root_frame D P J c word b initial payload kind,inputEq] at targets
    have phase : rootPhase kind.val ≤ 64 := by unfold rootPhase; split <;> (try split) <;> omega
    have receipt := Round110.recorded_le J z.1 inp.statement c pay (rootPhase kind.val) 64 phase (recs 0)
    have transfer := recorded_transfer J H z.1 consistent inp.statement c pay (rootPhase kind.val) receipt
    refine ⟨OraclePortReachedRootsC6.selectors kind,?_⟩
    simpa only [← transfer.2.1,pay] using targets

/-- The item-29 corollary has no verifier-alignment hypothesis and stays
generic in the honest sampler and call code. -/
theorem item29_selected_candidate_receipt_join {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder)
    {n k : Nat} (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample code nc pc D (RoundKS14.decision RoundKS14.separatedNode) H C 0
      Round168.Fixed.initial = pre ++ .sub L inp true V :: post)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (candidate : Semantics.Candidate item29Node D (submissionObservation pre L V inp true) p q kind j v) :
    ∃ (c : State) (pay : Nat → Bytes),
      (∀ d : Fin 8,
        BuildRecorded H (submissionObservation pre L V inp true).1 inp.statement c pay (64+d.val) ∧
        actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val =
          Fixed.challengeInput (buildState H inp.statement c pay (64+d.val))) ∧
      (∀ kind : Fin 3, ∃ target : Fin 5,
        BinRawByteCollisionTargets.pred target
          (buildAddress H inp.statement c pay (rootPhase kind.val)) = some (committedRoot p kind.val)) :=
  selected_candidate_receipt_join item29Node sample code nc pc D _ (decision_receiptAligned _)
    C H pre post L V inp split p q kind j v candidate

#print axioms recorded_transfer
#print axioms selected_candidate_receipt_join
#print axioms item29_selected_candidate_receipt_join
end AspisRR.Round334
end
