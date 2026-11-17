import AspisRR33PrefixAttachment

/-! Accepted, collision-clean NEW execution supplies its own Decodes40.
No caller-provided final selector or decoding premise is required. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.Round33
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33 AspisRR.FinalTranscriptClassifier AspisRR.KSSelectedScan
attribute [local irreducible] GenericNoHit.hitFrom AspisAcceptance.bad
  ChargePrefix.charged transcriptR33 FS2.Protocol.transcript

/-- Derives the existing decoding contract from acceptance, not from an
extra simulator-conformance hypothesis. B counts all pre-verifier work. -/
theorem accepted_decodes (D : LiteralByteProtocol.Decoder) (P : Prover) (B : Nat)
    (budget : ∀ H : Bytes → State, (eval H P).1.length ≤ B)
    (H : Bytes → State)
    (accept : (eval H (FailureBound.expE D P)).2.2 = true)
    (clean : ¬ RecordedBinaryExperimentBin.binaryCollision (B+1111)
      (eval H (FailureBound.expE D P))) :
    CleanRun.Decodes40 D (eval H (canon P)).2.stored H (eval H (ChargePrefix.charged D P)) := by
  obtain ⟨checks⟩ := CleanJoin.accepted_checks40 D P B budget H accept clean
  have tag := CleanFacts.accepted_tag D P H accept
  have fmt := CleanFacts.format_of_checks D (CleanFacts.stored P H) H _ _ checks
  rw [CleanFacts.same_transcript, ChargePrefix.charged_eval] at fmt
  have format := RWireCheckedFormat.format_of_enrich _ _ fmt
  have late := FinalShape.latePayload_of_checks D (CleanFacts.stored P H) H _ _ checks
  rw [CleanFacts.same_transcript, ChargePrefix.charged_eval] at late
  have late' := (FinalShape.latePayload_enrich _ _).mp late
  obtain ⟨tail, ht⟩ := HitMass.chronological_prefix D dV_aspisR33 P H
  have reads : firstReads emptyTable (eval H (ChargePrefix.base D P)).1 ≤ B+1111 := by
    have h := TraceAppend.firstReads_le_append emptyTable (eval H (ChargePrefix.charged D P)).1 tail
    rw [← ht, ChargePrefix.charged_eval] at h
    exact h.trans (projected_first_reads D P B budget H)
  have noCollision : ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred (B+1111)) emptyTable (eval H (ChargePrefix.base D P)).1 := by
    intro h
    apply clean
    change hitsBad _ emptyTable (eval H (HitMass.projected D dV_aspisR33 P)).1
    rw [ht, ChargePrefix.charged_eval]
    exact TraceAppend.hitsBad_of_prefix _ _ _ _ h
  exact CleanRun.decodes40_of_final D P H (B+1111) reads noCollision format tag
    (ChargedFinalDecoding.final_decodes D P (B+1111) H reads noCollision format tag late')

/-- Every actual bad transcript hit on an accepted clean run has a canonical
selected site on the recovered prefix, with EXACT final transcript attachment.
This still does not assert that every private-coin extractor failure is a hit. -/
theorem accepted_prefix_attached (D : LiteralByteProtocol.Decoder) (P : Prover) (B : Nat)
    (budget : ∀ H : Bytes → State, (eval H P).1.length ≤ B)
    (H : Bytes → State)
    (accept : (eval H (FailureBound.expE D P)).2.2 = true)
    (clean : ¬ RecordedBinaryExperimentBin.binaryCollision (B+1111)
      (eval H (FailureBound.expE D P)))
    (hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (ChargePrefix.charged D P)).2.1.1 []
      (transcriptR33 (pr D) (eval H (canon P)).2.stored H
        (eval H (ChargePrefix.charged D P)).2.1.1
        (eval H (ChargePrefix.charged D P)).2.1.2 40).rounds) :
    ∃ site ∈ scan AspisRows40.FinalStarts.decFinal 0 emptyTable
        (eval H (ChargePrefix.charged D P)).1,
      siteHit AspisRows40.FinalStarts.decFinal
        (attached (AspisAcceptance.bad AspisOneTx.decodePairS)
          (eval H (ChargePrefix.charged D P)).2.1.1
          (transcriptR33 (pr D) (eval H (canon P)).2.stored H
            (eval H (ChargePrefix.charged D P)).2.1.1
            (eval H (ChargePrefix.charged D P)).2.1.2 40).rounds) site :=
  prefix_attached D _ H _ (CleanRun.charged_reads D P H)
    (accepted_decodes D P B budget H accept clean) hit

#print axioms accepted_decodes
#print axioms accepted_prefix_attached
#check @accepted_prefix_attached
end AspisRR.Round33
end
