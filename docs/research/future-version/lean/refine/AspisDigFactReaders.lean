import AspisDigInputWitness
import AspisDigPreparedModelTail

/-! Native-to-reader handoff at exactly SemEndpoint's strict row expression.
EquationEndpoint and RelationInputs are the owning arithmetic lane's outputs. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4

theorem DigFact_readers
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (Contract_arrayMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Oracle) (pub : Semantic.EmittedPublic) (mpub : Semantic.ModelPublic)
    (proof : Slice U8) (parsed : Parsed) (source : verifier.View × r1_wire.Prefix)
    (sem : r1_semantic.Verified Unit)
    (scratch g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (p : verifier.Prepared)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (hpublic : ∃ decoded, SemanticPublicWire.parsePublic mpub.pubBytes = some decoded)
    (hsource : Parser.packedBufferedParsePath proof source)
    (habs : Parser.abstractPackedParsed proof source = parsed)
    (hsem : r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem))
    (h : verifier.Prepared.new (dig H) sem source.1 () scratch = .ok (.Ok p,g)) :
    let tr := transcript D E mpub (codecModelBytes proof) parsed H 40
    OraclePortAdmission.Guard (AspisOneTx.take33 tr) ∧ ∃ q i,
      queries (AspisOneTx.take33 tr) = some q ∧
      input parsed q (AspisOneTx.take33 tr) = some i ∧
      LiteralMatchingData.read ((typedRows parsed q tr).take 33) = some i.data ∧
      LiteralQueryRead.decode i.queryBytes = some q ∧
      LiteralQueryRead.decode (p.queries.val.map UScalar.val) = some q ∧
      CanonQM31 p.rho ∧ absQM31 p.rho = SelectedChallengeMap.rhoOf i.rho := by
  dsimp only
  have hp := packed_parsed Contract_sliceArrayNe proof source hsource
  rw [habs] at hp
  have tail := prepared_model_tail Contract_sliceArrayNe Contract_arrayMap D E H pub mpub
    proof source sem scratch g p hpub hsource hsem h
  dsimp only at tail
  rw [habs] at tail
  obtain ⟨hq,can,rho,q,dec⟩ := tail
  obtain ⟨decoded,hdecoded⟩ := hpublic
  obtain ⟨out,_,_,htag⟩ := SemanticTranscript.abstract_public_bytes pub mpub hpub
  have guard := transcript_guard D E mpub (codecModelBytes proof) parsed H hp decoded hdecoded htag _ hq
  obtain ⟨i,qr,hi,read,hdec,hrho⟩ := actual_input_exists D E mpub (codecModelBytes proof) parsed H
    hp decoded hdecoded _ hq q dec
  refine ⟨guard,q,i,qr,hi,read,hdec,dec,can,?_⟩
  rw [hrho]
  exact rho

#print axioms DigFact_readers
end AspisRefine.Messages
end
