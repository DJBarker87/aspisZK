import AspisSemanticPackedBegin
import AspisSemanticEquationReader
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open OraclePortCompactDraft
open AspisRefine.SemanticTranscript

/-- Row zero's challenge includes public initialization and the empty row-zero
frame, exactly as the actual msgsOf transcript does. -/
theorem readRows_zero_challenge (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Oracle)
    (q : Fin 22 → Fin 262144) (hb : ParseFact_rowBounds b parsed) :
    LiteralChallengeRead.ordinaryAt (readRows D X pub b parsed H q) 0=
      some (SelectedChallengeMap.sigma 0 (step H
        (H (RawTranscriptFrameBytes.rowZero (H (RawTranscriptFrameBytes.publicInit pub.pubBytes (rootState b)))))).1) := by
  have he := transcript_entry_value (AspisR33.protocolR33 D X) b H pub
    (msgsOf D X pub b parsed H) 40 0 (by omega)
  dsimp only at he
  have hv := causal_row_value D X pub b parsed H hb 0 (by omega)
  dsimp only at hv
  rw [hv] at he
  have he' : (transcript D X pub b parsed H 40).rounds[0]?=
      some (LiteralTranscript.erase ((AspisR33.protocolR33 D X).msg b (msgsOf D X pub b parsed H) 0
        (AspisR33.transcriptR33 (AspisR33.protocolR33 D X) b H pub (msgsOf D X pub b parsed H) 0)),
        causalStep H pub b parsed 0
          (UnifiedSampler.stateOf SelectedTranscriptParams.params (transcript D X pub b parsed H 0))) := by
    simp only [transcript,LiteralTranscript.erasePrefix,List.getElem?_map,he,Option.map_some]
  have row := readRows_entry D X pub b parsed H q 0 (by omega) _ _ he'
  simp only [LiteralChallengeRead.ordinaryAt,row,Option.bind_some,causalStep,ite_true]

/-- All fifteen carried initial values equal the semantic reader's challenges
on the exact transcript; every native begin/finish success is derived. -/
theorem packed_begin_view_values
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (H : Oracle) (pub : Semantic.EmittedPublic) (mpub : Semantic.ModelPublic)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix)
    (parsed : Parsed) (sem : r1_semantic.Verified Unit) (q : Fin 22 → Fin 262144)
    (hpub : Semantic.absPublic pub=.ok (some mpub))
    (hp : AspisOneTx.parseSummed (codecModelBytes proof)=some parsed)
    (hsource : Parser.packedBufferedParsePath proof source)
    (ha : Parser.abstractPackedParsed proof source=parsed)
    (hverify : r1_semantic.verify_unobserved (dig H) pub source.1.semantic ()=.ok (.Ok sem))
    (view : LiteralOpeningView.View)
    (hview : LiteralOpeningView.read (readRows D X mpub (codecModelBytes proof) parsed H q)=some view) :
    ∃ initial t,
      r1_wire.begin (dig H) source.2 initial=.ok (.Ok sem.challenges,t) ∧
      r1_semantic.verify_finish_unobserved (dig H) pub source.2 t sem.challenges=.ok (.Ok sem) ∧
      ∀ j : Fin 15, CanonQM31 (beginChallengeAt sem.challenges j) ∧
        Semantic.maskEmbed (absQM31 (beginChallengeAt sem.challenges j))=
          (view.semantic.map Prod.snd).getD j.val 0 := by
  obtain ⟨initial,t,hbegin,hfinish,cv⟩ := packed_begin_record_values ContractNe H pub mpub proof source sem hpub hsource hverify
  have hpp := packed_parsed ContractNe proof source hsource
  have hpp' : AspisOneTx.parseSummed (codecModelBytes proof)=some (prefixParsed (codecModelBytes proof) source.2) := hpp
  have hparsed : prefixParsed (codecModelBytes proof) source.2=parsed := ha
  obtain ⟨sv,_,_,_⟩ := opening_view_values _ view hview
  have hb := parsed_row_bounds _ _ hp
  refine ⟨initial,t,hbegin,hfinish,?_⟩
  intro j
  have vj := cv j
  refine ⟨vj.1,?_⟩
  by_cases hz : j.val=0
  · have ej : j=(0 : Fin 15) := Fin.ext hz
    rw [ej] at vj ⊢
    simp only [show (0 : Fin 15).val=0 from rfl] at vj ⊢
    have rz := parsed_zero _ _ hpp'
    simp only [prefixParsed] at rz
    have ez : recordChallenge H source.2 0
        (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes (rootState (codecModelBytes proof))))=
        (step H (H (RawTranscriptFrameBytes.rowZero
          (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes (rootState (codecModelBytes proof))))))).1 := by
      simp only [recordChallenge,recordState,rz]
      rfl
    have hc := readRows_zero_challenge D X mpub (codecModelBytes proof) parsed H q hb
    rw [SelectedChallengeMap.semantic_row _ (by omega)] at hc
    have hc' : LiteralChallengeRead.ordinaryAt
        ((readRows D X mpub (codecModelBytes proof) parsed H q).take 25) 0=
        some (R0P.SemSource.semChal (step H (H (RawTranscriptFrameBytes.rowZero
          (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes (rootState (codecModelBytes proof))))))).1) := by
      simpa only [LiteralChallengeRead.ordinaryAt,List.getElem?_take,if_pos (by omega : 0<25),if_pos (by omega : 0<33)] using hc
    have vv := semantic_read_challenge 0 _ _ sv 0 _ hc'
    rw [vj.2,ez]
    exact vv.symm
  · have hc := readRows_challenge D X mpub (codecModelBytes proof) parsed H q hb j.val (by omega) (by have := j.isLt; omega)
    rw [SelectedChallengeMap.semantic_row _ (by have := j.isLt; omega)] at hc
    have hc' : LiteralChallengeRead.ordinaryAt
        ((readRows D X mpub (codecModelBytes proof) parsed H q).take 25) j.val=
        some (R0P.SemSource.semChal (causalBlock H mpub (codecModelBytes proof) parsed j.val)) := by
      simpa only [LiteralChallengeRead.ordinaryAt,List.getElem?_take,
        if_pos (by have := j.isLt; omega : j.val<25)] using hc
    have vv := semantic_read_challenge 0 _ _ sv j.val _ hc'
    have er := recordChallenge_causal H mpub (codecModelBytes proof) source.2 hpp' j.val (by omega) (by have := j.isLt; omega)
    rw [hparsed] at er
    rw [vj.2,er]
    exact vv.symm

#print axioms readRows_zero_challenge
#print axioms packed_begin_view_values
end AspisRefine.Messages
end
