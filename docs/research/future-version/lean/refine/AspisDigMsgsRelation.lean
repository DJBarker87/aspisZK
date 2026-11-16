import AspisDigMsgsParser
import AspisPreparedModelBridge

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft

/-- Identify the actual returned values, rather than existential serializers.
The upstream relation theorem separately supplies both boundary identities. -/
theorem claim_after_two_rounds (b0 b1 : Slice U8)
    (c0 c1 : Fin 7 → AspisWideTower.WideExact)
    (hb0 : Relation.Coefficients b0 c0) (hb1 : Relation.Coefficients b1 c1)
    (alpha0 alpha1 initial claim0 claim1 : aspis_core.field.wide_exact.WideExact)
    (ha0 : CanonE alpha0) (ha1 : CanonE alpha1) (hc : CanonE initial)
    (h0 : verifier.finish_relation_round b0 alpha0 initial 0#usize = .ok (.Ok claim0))
    (h1 : verifier.finish_relation_round b1 alpha1 claim0 1#usize = .ok (.Ok claim1)) :
    CanonE claim1 ∧
      absE claim1 = @Polynomial.eval AspisWideTower.WideExact Relation.wideDirectSemiring
        (absE alpha1) (OpeningPolynomialView.polynomial c1) := by
  obtain ⟨v0,cv0,ev0,hr0⟩ := Relation.finish_relation_round_refines b0 c0 hb0
    alpha0 initial ha0 hc 0#usize
  have e0 : claim0 = v0 := by
    rw [hr0] at h0
    split at h0 <;> simp_all
  subst claim0
  obtain ⟨v1,cv1,ev1,hr1⟩ := Relation.finish_relation_round_refines b1 c1 hb1
    alpha1 v0 ha1 cv0 1#usize
  have e1 : claim1 = v1 := by
    rw [hr1] at h1
    split at h1 <;> simp_all
  subst claim1
  exact ⟨cv1,ev1⟩

/-- Authorized pending P1-GEOM interface: on a successful fold_sums execution,
the returned rhs2 is canonical and denotes the unchanged model's rhs2Of.
The lane lead must discharge this exact implication at merge. -/
def GeomFact_rhs2 (openings : Slice U8) (queries : Array U32 22#usize)
    (rho : aspis_core.field.QM31)
    (alpha : Array aspis_core.field.wide_exact.WideExact 2#usize)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (geometry : verifier.QueryGeometry) (hook : verifier.candidate.one_tx.Hook)
    (d : Relation.ModelData) (q : Fin 22 → Fin 262144)
    (modelRho : AspisAcceptance.KQ) : Prop :=
  ∀ sums, verifier.candidate.one_tx.fold_sums openings queries rho alpha g geometry hook =
      .ok (.Ok sums) → CanonE sums.rhs2 ∧
    absE sums.rhs2 = AspisFuture.StageD.rhs2Of LiteralOpeningView.eK modelRho
      (QueryResidualBridge.values d q)

#print axioms claim_after_two_rounds
#print axioms GeomFact_rhs2
end AspisRefine.Messages

namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft

private theorem take33_self (tr : RawCutTranscriptRun.ErasedPrefix)
    (h : tr.rounds.length ≤ 33) : AspisOneTx.take33 tr = tr := by
  cases tr
  simp only [AspisOneTx.take33]
  congr 1
  exact List.take_of_length_le h

/-- Packed row 33, composed from the landed parser/relation results and the
explicit pending geometry interface. Query/input and polynomial projections
remain caller joins; none asserts a claim or message equality. -/
theorem row33_relation_fold
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (proof : Slice U8)
    (source : verifier.View × r1_wire.Prefix)
    (hsource : Parser.packedBufferedParsePath proof source)
    (H : Bytes → State)
    (hbounds : ParseFact_rowBounds (codecModelBytes proof) (Parser.abstractPackedParsed proof source))
    (hpublic : PublicFact_valid pub) (htag : PublicFact_tag pub (codecModelBytes proof))
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (hq : OraclePortSelectedDraft.queries
      (AspisOneTx.take33 (transcript D E pub (codecModelBytes proof)
        (Parser.abstractPackedParsed proof source) H 33)) = some q)
    (hi : OraclePortStoredDecisionDraftC4.input (Parser.abstractPackedParsed proof source) q
      (AspisOneTx.take33 (transcript D E pub (codecModelBytes proof)
        (Parser.abstractPackedParsed proof source) H 33)) = some i)
    (c0 c1 : Fin 7 → AspisWideTower.WideExact)
    (hb0 : Relation.Coefficients source.1.round0 c0)
    (hb1 : Relation.Coefficients source.1.round1 c1)
    (alpha0 alpha1 initial claim0 claim1 : aspis_core.field.wide_exact.WideExact)
    (ha0 : CanonE alpha0) (ha1 : CanonE alpha1) (hc : CanonE initial)
    (h0 : verifier.finish_relation_round source.1.round0 alpha0 initial 0#usize = .ok (.Ok claim0))
    (h1 : verifier.finish_relation_round source.1.round1 alpha1 claim0 1#usize = .ok (.Ok claim1))
    (hpoly : i.data.p1 = OpeningPolynomialView.polynomial c1)
    (halpha : i.data.alpha1 = absE alpha1)
    (openings : Slice U8) (queries : Array U32 22#usize) (rho : aspis_core.field.QM31)
    (alpha : Array aspis_core.field.wide_exact.WideExact 2#usize)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (geometry : verifier.QueryGeometry) (hook : verifier.candidate.one_tx.Hook)
    (sums : verifier.candidate.one_tx.FoldSums)
    (hsums : verifier.candidate.one_tx.fold_sums openings queries rho alpha g geometry hook = .ok (.Ok sums))
    (GeomFact_rhs2 : GeomFact_rhs2 openings queries rho alpha g geometry hook i.data q
      (SelectedChallengeMap.rhoOf i.rho)) :
    absE claim1 = i.data.p1.eval i.data.alpha1 ∧
    absE sums.rhs2 = AspisFuture.StageD.rhs2Of LiteralOpeningView.eK
      (SelectedChallengeMap.rhoOf i.rho) (QueryResidualBridge.values i.data q) ∧
    msgsOf D E pub (codecModelBytes proof) (Parser.abstractPackedParsed proof source) H 33 =
      AspisR33.claimsMessage (absE claim1) (absE sums.rhs2) ∧
    ∃ raw : Array U8 64#usize,
      verifier.candidate.one_tx.claims_bytes claim1 sums.rhs2 = .ok raw ∧
      LiteralTranscript.erase (msgsOf D E pub (codecModelBytes proof)
        (Parser.abstractPackedParsed proof source) H 33) =
        .payload (AspisRows40.Protocol.finalMessage (codecModelBytes (Array.to_slice raw))
          (by have hh := raw.property; simp [codecModelBytes,Array.to_slice])) := by
  obtain ⟨cc,ec⟩ := claim_after_two_rounds source.1.round0 source.1.round1 c0 c1
    hb0 hb1 alpha0 alpha1 initial claim0 claim1 ha0 ha1 hc h0 h1
  have ec' : absE claim1 = i.data.p1.eval i.data.alpha1 := by
    rw [hpoly,halpha]
    exact ec.trans (Relation.polynomial_eval_field_agrees _ _).symm
  obtain ⟨cr,er⟩ := GeomFact_rhs2 sums hsums
  have hp := packed_parsed Contract_sliceArrayNe proof source hsource
  have hl := (packed_wire_length Contract_sliceArrayNe proof source hsource).2
  have ha := aligned33 D E pub (codecModelBytes proof)
    (Parser.abstractPackedParsed proof source) H (by omega) hbounds hpublic htag
  have hat : Aligned (Parser.abstractPackedParsed proof source)
      (AspisOneTx.take33 (transcript D E pub (codecModelBytes proof)
        (Parser.abstractPackedParsed proof source) H 33)) := by
    rw [take33_self _ (by rw [transcript_length D E pub (codecModelBytes proof)
      (Parser.abstractPackedParsed proof source) H 33])]
    exact ha
  have hr := (AspisR33.read33Bytes_typed_agreement _ _ _ q i hp hat hq hi).1
  have hm : msgsOf D E pub (codecModelBytes proof)
      (Parser.abstractPackedParsed proof source) H 33 =
      AspisR33.claimsMessage (absE claim1) (absE sums.rhs2) := by
    rw [row33_consistent]
    apply AspisR33.derived33_success
    change AspisR33.read33Bytes _ _ = _
    simpa only [ec',er] using hr
  obtain ⟨raw,hs,hmraw,_⟩ := claims_supplier claim1 sums.rhs2 cc cr
  exact ⟨ec',er,hm,raw,hs,by rw [hm]; exact hmraw⟩

#print axioms row33_relation_fold
end AspisRefine.Messages
