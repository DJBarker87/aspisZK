import AspisSemanticReaderPayloads
import AspisSemanticSumcheckInitial
import AspisDigOpeningViewValues
import AspisDigPackedValues
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe AspisR1
open OraclePortCompactDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

/-- The semantic reader's canonical payload witnesses retain their exact
source record bytes on the actual typed transcript. -/
theorem semantic_reader_payloads
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (mpub : Semantic.ModelPublic) (proof : Slice U8) (parsed : Parsed) (H : Oracle)
    (q : Fin 22 → Fin 262144)
    (hp : AspisOneTx.parseSummed (codecModelBytes proof)=some parsed)
    (view : LiteralOpeningView.View)
    (hview : LiteralOpeningView.read (readRows D X mpub (codecModelBytes proof) parsed H q)=some view) :
    ∃ payloads : (i : Fin 25) → SemanticRecordCodec.RowPayload i,
    ∃ challenges : Fin 25 → AspisWideTower.WideExact,
      view.semantic=SemanticPayloadView.pairs
        (fun _ => LiteralSemanticPrefix.c2Pair LiteralOpeningView.eK view.c2) payloads challenges ∧
      ∀ i : Fin 25, 0 < i.val → SemanticRecordCodec.decode i (rowBytes parsed i.val)=some (payloads i) := by
  obtain ⟨hlen,_,hc2,hs,_⟩ := LiteralOpeningPrefixFacts.read_prefix_components _ view hview
  obtain ⟨ps,cs,he,hd⟩ := SemanticReaders.read_eq_pairs_decodes LiteralOpeningView.eK _ view.semantic view.c2 hs hlen hc2
  refine ⟨ps,cs,he,?_⟩
  intro i hi
  have hb := parsed_row_bounds _ _ hp
  obtain ⟨c,hc⟩ := readRows_payload D X mpub (codecModelBytes proof) parsed H q hb i.val hi (by omega)
  have hslen : i.val < (readRows D X mpub (codecModelBytes proof) parsed H q).length := by
    rw [readRows_length]
    omega
  have ei := Option.some.inj ((List.getElem?_eq_getElem hslen).symm.trans hc)
  have hrecord := hd i
  simp only [List.getElem_take,ei,record_restore] at hrecord
  rw [parsed_storedView _ _ hp] at hrecord
  exact hrecord

/-- On the actual strict reader, source sumcheck equations use the reader's
own universally supplied claim and coefficient polynomials. The terminal is
still the native running value; its matching-data equality is a separate join. -/
theorem semantic_rounds_reader_equations
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (mpub : Semantic.ModelPublic) (proof : Slice U8) (parsed : Parsed) (H : Oracle)
    (source : verifier.View × r1_wire.Prefix) (q : Fin 22 → Fin 262144)
    (hp : AspisOneTx.parseSummed (codecModelBytes proof)=some parsed)
    (ha : Parser.abstractPackedParsed proof source=parsed)
    (t out : SemanticTranscript.T) (running : aspis_core.field.QM31)
    (alpha : Array aspis_core.field.QM31 10#usize)
    (hrounds : r1_semantic.semantic_rounds (dig H) source.2 t=.ok (.Ok (running,alpha,out)))
    (view : LiteralOpeningView.View) (claim : AspisWideTower.WideExact)
    (polys : Fin 10 → Polynomial AspisWideTower.WideExact)
    (hview : LiteralOpeningView.read (readRows D X mpub (codecModelBytes proof) parsed H q)=some view)
    (hc : R0P.Mask.claimOf (SelectedSemanticPrefixFacts.lift view.semantic)=some claim)
    (hpolys : R0P.Mask.semPolysZ (SelectedSemanticPrefixFacts.lift view.semantic)=some polys) :
    CanonQM31 running ∧ (∀ j, CanonQM31 (Semantic.arrayAt alpha j)) ∧
      R3SemanticEquationCore.Equations claim (Semantic.maskEmbed (absQM31 running))
        (fun j => Semantic.maskEmbed (absQM31 (Semantic.arrayAt alpha j))) polys := by
  obtain ⟨ps,cs,he,hd⟩ := semantic_reader_payloads D X mpub proof parsed H q hp view hview
  have liftEq : SelectedSemanticPrefixFacts.lift view.semantic=SemanticPayloadView.rounds
      (fun _ => LiteralSemanticPrefix.c2Pair LiteralOpeningView.eK view.c2) ps cs := by
    rw [he]
    rfl
  rw [liftEq,SemanticPayloadView.claimOf_rounds] at hc
  rw [liftEq,SemanticPayloadView.semPolysZ_rounds] at hpolys
  have ec : SemanticPayloadView.claimAt14 ps=claim := Option.some.inj hc
  have ep := Option.some.inj hpolys
  have recbytes (row : U8) (hr : row.val<27) :
      codecModelBytes (SemanticTranscript.recordAt source.2 row)=rowBytes parsed row.val := by
    rw [← ha]
    simp only [SemanticTranscript.recordAt_bytes,Parser.abstractPackedParsed,rowBytes,if_pos hr]
    rfl
  have h14 : SemanticRecordCodec.decode 14
      (codecModelBytes (SemanticTranscript.recordAt source.2 14#u8))=
      some ⟨.maskSum (SemanticPayloadView.claimPayloadAt14 ps),by simp [SemanticRecordCodec.validRow]⟩ := by
    rw [recbytes 14#u8 (by scalar_tac)]
    have hp14 : ps 14=⟨.maskSum (SemanticPayloadView.claimPayloadAt14 ps),by simp [SemanticRecordCodec.validRow]⟩ :=
      Subtype.ext (SemanticPayloadView.claimAt14_payload ps)
    exact (hd 14 (by decide)).trans (congrArg some hp14)
  have hxs (j : Fin 10) : SemanticRecordCodec.decode ⟨15+j.val,by omega⟩
      (codecModelBytes (SemanticTranscript.recordAt source.2 (SemanticTranscript.byteRow (15+j.val))))=
      some ⟨.polynomial (SemanticPayloadView.coeffAt ps j),by simp only [SemanticRecordCodec.validRow]; omega⟩ := by
    rw [recbytes _ (by rw [SemanticTranscript.byteRow_val _ (by omega)]; omega)]
    rw [SemanticTranscript.byteRow_val _ (by omega)]
    have hpj : ps ⟨15+j.val,by omega⟩=
        ⟨.polynomial (SemanticPayloadView.coeffAt ps j),by simp only [SemanticRecordCodec.validRow]; omega⟩ :=
      Subtype.ext (SemanticPayloadView.coeffAt_payload ps j)
    exact (hd ⟨15+j.val,by omega⟩ (by dsimp; omega)).trans (congrArg some hpj)
  have eqs := SemanticTranscript.semantic_rounds_model_equations H source.2 t out running alpha
    (SemanticPayloadView.claimPayloadAt14 ps) (SemanticPayloadView.coeffAt ps) h14 hxs hrounds
  rw [← ec,← ep]
  exact eqs

#print axioms semantic_reader_payloads
#print axioms semantic_rounds_reader_equations
end AspisRefine.Messages
end
