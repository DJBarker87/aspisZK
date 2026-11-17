import AspisDigSourceRelation
import AspisSemanticMaskModel
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe AspisR1
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

/-- The buffered source guard’s actual semantic constructor has the matching reader's first
three claim rows and extra row; its complete carried arithmetic domain is canonical. -/
theorem source_semantic_claims
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Oracle)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (source : verifier.View × r1_wire.Prefix) (sem : r1_semantic.Verified Unit)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (hp : AspisOneTx.parseSummed (codecModelBytes proof) = some parsed)
    (hsource : Parser.packedBufferedParsePath proof source)
    (ha : Parser.abstractPackedParsed proof source = parsed)
    (hverify : r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem))
    (hn : verifier.Prepared.new (dig H) sem source.1 ()
      (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO) = .ok (.Ok p,g))
    (hq : queries (AspisOneTx.take33 (transcript D X mpub (codecModelBytes proof) parsed H 40)) = some q)
    (hi : input parsed q (AspisOneTx.take33 (transcript D X mpub (codecModelBytes proof) parsed H 40)) = some i) :
    ∃ source : verifier.View × r1_wire.Prefix, ∃ sem : r1_semantic.Verified Unit,
      Parser.packedBufferedParsePath proof source ∧
      Parser.abstractPackedParsed proof source=parsed ∧
      r1_semantic.verify_unobserved (dig H) pub source.1.semantic ()=.ok (.Ok sem) ∧
      verifier.Prepared.new (dig H) sem source.1 ()
        (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO)=.ok (.Ok p,g) ∧
      Relation.CanonSem sem ∧
      (∀ (r : Fin 3) (l : Fin 29), Semantic.maskEmbed
        (absQM31 (Semantic.arrayAt (Semantic.arrayAt sem.claims r) l))=
          i.data.Y ⟨r.val,by have := r.isLt; omega⟩ l) ∧
      (∀ l : Fin 29, Semantic.maskEmbed (absQM31 (Semantic.arrayAt sem.extra l))=i.data.Y 3 l) := by
  have read := (input_fields _ _ _ _ hi).2
  obtain ⟨v,rp,hview,h25,h26,_,_,_,_,_,dy,_,_,_⟩ := matching_relation_payloads _ i.data read
  rw [typedRows_take33] at h25 h26
  rw [readRows_decode D X mpub _ parsed H q hp 25 (by omega) (by omega)] at h25
  rw [readRows_decode D X mpub _ parsed H q hp 26 (by omega) (by omega)] at h26
  obtain ⟨sp,hsp,sv⟩ := semantic_claims_values H pub source.1.semantic sem hverify
  have path := (Parser.packed_buffered_path_iff ContractNe proof source).mp hsource
  obtain ⟨_,_,encoded,compactY1,semanticOut,y1Out,semantic,y1,_,_,_,_,_,_,_,hparse⟩ := path
  rw [hparse] at hsp
  have esp : source.2=sp := core.result.Result.Ok.inj (Result.ok_injective hsp)
  rw [← esp] at sv
  have recbytes (row : U8) (hr : row.val<27) :
      codecModelBytes (SemanticTranscript.recordAt source.2 row)=rowBytes parsed row.val := by
    rw [← ha]
    simp only [SemanticTranscript.recordAt_bytes,Parser.abstractPackedParsed,rowBytes,if_pos hr]
    rfl
  obtain ⟨canon,ec,ee,_⟩ := sv rp.row25 rp.row26
    (by rw [recbytes 25#u8 (by decide)]; exact h25)
    (by rw [recbytes 26#u8 (by decide)]; exact h26)
  refine ⟨source,sem,hsource,ha,hverify,hn,canon,?_,?_⟩
  · intro r l
    fin_cases r
    · simpa [Semantic.maskEmbed,Semantic.arrayAt,Relation.arrayAt,dy,SelectedOpeningClaims.Y]
        using ec ⟨0,by decide⟩ l
    · simpa [Semantic.maskEmbed,Semantic.arrayAt,Relation.arrayAt,dy,SelectedOpeningClaims.Y]
        using ec ⟨1,by decide⟩ l
    · simpa [Semantic.maskEmbed,Semantic.arrayAt,Relation.arrayAt,dy,SelectedOpeningClaims.Y]
        using ec (2 : Fin 3) l
  · intro l
    simpa [Semantic.maskEmbed,Semantic.arrayAt,Relation.arrayAt,dy,SelectedOpeningClaims.Y] using ee l

#print axioms source_semantic_claims
end AspisRefine.Messages
end
