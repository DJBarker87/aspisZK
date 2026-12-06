import AspisR33FailureBound

/-! Accepted-event join with arbitrary prior prover queries. Model only: packed
verify_hooked, two-fold; external-certificate and one-fold variants excluded. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisR33.CleanJoin
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
attribute [local irreducible] transcriptR33 GenericNoHit.hitFrom AspisAcceptance.bad R0C.V3.hitsChain3
  ChargePrefix.charged

theorem accepted_checks40 (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) : FailureBound.AcceptedChecks40 D P Q :=
  CleanFacts.accepted_checks40 D P Q hq

theorem word_alignment40 (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) : FailureBound.WordAlignment40 D P Q := by
  intro H ha hc
  obtain ⟨c⟩ := accepted_checks40 D P Q hq H ha hc
  exact CleanFacts.word_alignment40 D P H c

theorem hit_in_prefix40 (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (hfinal : ∀ H : Bytes → State,
      firstReads emptyTable (eval H (ChargePrefix.base D P)).1 ≤ Q+1111 →
      ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
        BinRawByteCollisionTargets.pred (Q+1111)) emptyTable (eval H (ChargePrefix.base D P)).1 →
      RWireCheckedFormat.Format (eval H (ChargePrefix.base D P)).2.1.2 →
      (eval H (ChargePrefix.base D P)).2.1.1.tag = 2 →
      FinalShape.LatePayload (eval H (ChargePrefix.base D P)).2.1.2 →
      FinalDecoding.FinalDecodes D (eval H (canon P)).2.stored H (eval H (ChargePrefix.charged D P))) :
    FailureBound.HitInPrefix40 D P Q := by
  intro H ha hc hit
  obtain ⟨c⟩ := accepted_checks40 D P Q hq H ha hc
  have tag := CleanFacts.accepted_tag D P H ha
  have fmt := CleanFacts.format_of_checks D (CleanFacts.stored P H) H _ _ c
  rw [CleanFacts.same_transcript, ChargePrefix.charged_eval] at fmt
  have format := RWireCheckedFormat.format_of_enrich _ _ fmt
  have late := FinalShape.latePayload_of_checks D (CleanFacts.stored P H) H _ _ c
  rw [CleanFacts.same_transcript, ChargePrefix.charged_eval] at late
  have late' := (FinalShape.latePayload_enrich _ _).mp late
  obtain ⟨tail, ht⟩ := HitMass.chronological_prefix D dV_aspisR33 P H
  have budget : firstReads emptyTable (eval H (ChargePrefix.base D P)).1 ≤ Q+1111 := by
    have h := TraceAppend.firstReads_le_append emptyTable (eval H (ChargePrefix.charged D P)).1 tail
    rw [← ht, ChargePrefix.charged_eval] at h
    exact h.trans (projected_first_reads D P Q hq H)
  have clean : ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred (Q+1111)) emptyTable (eval H (ChargePrefix.base D P)).1 := by
    intro h
    apply hc
    change hitsBad _ emptyTable (eval H (HitMass.projected D dV_aspisR33 P)).1
    rw [ht, ChargePrefix.charged_eval]
    exact TraceAppend.hitsBad_of_prefix _ _ _ _ h
  have hd := CleanRun.decodes40_of_final D P H (Q+1111) budget clean format tag
    (hfinal H budget clean format tag late')
  change GenericNoHit.hitFrom _ _ [] (CleanFacts.rounds40 D P H (eval H (exp D P))) at hit
  unfold CleanFacts.rounds40 at hit
  rw [CleanFacts.same_transcript] at hit
  change hitsChain3 _ _ _ (HitMass.recovered D P (eval H (HitMass.projected D dV_aspisR33 P))).1
  rw [HitMass.recovered_eval]
  exact CleanRun.hit_in_prefix D P H hd hit

/-- Every charged read is issued by the actual prover or the causal verifier.
The same trace supplies tableBefore, so repeated/cached reads create no route
outside this exhaustive ownership split. -/
theorem read_owners (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (a : Bytes) :
    a ∈ (eval H (ChargePrefix.charged D P)).1.map Prod.fst ↔
      a ∈ (eval H (canon P)).1.map Prod.fst ∨
      a ∈ (eval H (Starts.verifier D (eval H (canon P)).2.stored (fun _ _ => true)
        (eval H (canon P)).2.statement (eval H (canon P)).2.proof)).1.map Prod.fst := by
  rw [ChargePrefix.charged_eval, ChargePrefix.base_trace, List.map_append, List.mem_append]

/-- The event join and its exhaustive chronological charge cover. The actual
prover trace is counted before causal verifier reads; row 33 is included once
in the unchanged verifier charge. Cached squeeze/advance answers are handled
by Decodes40/bfollow, not by a freshness premise. -/
theorem no_third_route (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    FailureBound.HitInPrefix40 D P Q ∧
    (∀ H : Bytes → State,
      AspisPerStep.WeightedFirstRead.decoderFirstWeight AspisRows40.FinalStarts.decFinal
        AspisCharge40.charge40 emptyTable (eval H (ChargePrefix.charged D P)).1 ≤
          (Q : ℚ) * AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) ∧
    AspisRowStarts40.rowCharge40 33 = AspisRowDensity.QM31.capLambda := by
  refine ⟨?_, ChargedWeight40.charged_weight40 D P Q hq, AspisRowStarts40.rowCharge40_33⟩
  exact hit_in_prefix40 D P Q hq (fun H hQ hout format tag late =>
    ChargedFinalDecoding.final_decodes D P (Q+1111) H hQ hout format tag late)

#print axioms accepted_checks40
#print axioms word_alignment40
#print axioms hit_in_prefix40
#print axioms no_third_route
#print axioms read_owners
end AspisR33.CleanJoin
end
