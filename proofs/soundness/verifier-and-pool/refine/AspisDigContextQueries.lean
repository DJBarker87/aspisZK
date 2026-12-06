import AspisDigFactReaders
import AspisJoinInterface

/-! Exact Context query identity required by P1-MERKLE. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

theorem context_prepared_source
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (h : Join.Context D X pub proof H mpub parsed p g q i) :
    ∃ source : verifier.View × r1_wire.Prefix, ∃ sem : r1_semantic.Verified Unit,
      Parser.packedBufferedParsePath proof source ∧
      Parser.abstractPackedParsed proof source = parsed ∧
      r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem) ∧
      verifier.Prepared.new (dig H) sem source.1 ()
        (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO) = .ok (.Ok p,g) := by
  have hp : AspisOneTx.parseSummed (Parser.modelBytes proof) = some parsed := h.2.1
  have checks := (Parser.parseSummed_source_checks_iff ContractNe
    Parser.codecFact_M31_accepts Parser.codecFact_QM31_accepts_prefix
    Parser.codecFact_WideExact_accepts_exact proof parsed).mp hp
  have hadmitted : Parser.PackedCallerAdmitted proof := ⟨checks.1,checks.2.1⟩
  obtain ⟨scratch,parsed',source,ha,hparse,hpath,habs,hcont⟩ :=
    (Parser.prepare_packed_ok_iff ContractNe (dig H) pub proof () .NONE _ g p hadmitted).mp h.2.2.1
  have equal : parsed' = parsed := Option.some.inj (hparse.symm.trans hp)
  have abstracted := habs.trans equal
  have buffered := Parser.allocated_cut_buffered proof scratch source hpath
  have nativePrefix := (Parser.packed_buffered_path_iff ContractNe proof source).mp buffered
  obtain ⟨sem,hs,hn⟩ := Parser.prepare_prefix_success (dig H) pub () .NONE _ g source p hcont
  refine ⟨source,sem,buffered,abstracted,?_,hn⟩
  obtain ⟨_,_,encoded,compactY1,semanticOut,y1Out,semantic,y1,
    _,_,_,_,_,_,_,hprefix⟩ := nativePrefix
  exact Parser.prefix_semantic_call (dig H) pub () source sem hprefix hs


/-- Same quantifiers and conclusion as Merkle.DigFact_queryIdentity. -/
theorem DigFact_queryIdentity
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (h : Join.Context D X pub proof H mpub parsed p g q i) :
    LiteralQueryRead.decode (p.queries.val.map UScalar.val) = some q := by
  obtain ⟨source,sem,hpath,ha,hs,hn⟩ := context_prepared_source ContractNe D X pub proof H mpub parsed p g q i h
  have tail := prepared_model_tail ContractNe ContractMap D X H pub mpub proof source sem _ g p h.1 hpath hs hn
  dsimp only at tail
  rw [ha] at tail
  have he := query_entry D X mpub (codecModelBytes proof) parsed H
    (parsed_row_bounds _ _ h.2.1) 33 (by omega)
  have qr := h.2.2.2.1
  rw [take33_transcript40] at qr
  simp only [OraclePortSelectedDraft.queries,he,tail.1] at qr
  exact qr

#print axioms context_prepared_source
#print axioms DigFact_queryIdentity
end AspisRefine.Messages
end
