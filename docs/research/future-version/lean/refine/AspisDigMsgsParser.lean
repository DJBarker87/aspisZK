import AspisDigMsgsClaims
import AspisParserBufferedPath

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft

/-- Use the landed parser equivalence at the concrete scratch-buffer cut. -/
theorem packed_parsed
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix)
    (hsource : Parser.packedBufferedParsePath proof source) :
    AspisOneTx.parseSummed (codecModelBytes proof) =
      some (Parser.abstractPackedParsed proof source) := by
  exact (Parser.packed_buffered_parse_iff Contract_sliceArrayNe proof _).mp
    ⟨source,hsource,rfl⟩

/-- Wire identity and length are consequences, rather than parser premises. -/
theorem packed_wire_length
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix)
    (hsource : Parser.packedBufferedParsePath proof source) :
    (Parser.abstractPackedParsed proof source).wire = codecModelBytes proof ∧
      (codecModelBytes proof).length = 55815 := by
  have hp := packed_parsed Contract_sliceArrayNe proof source hsource
  exact ⟨rfl, by simpa only [Parser.abstractPackedParsed, Parser.modelBytes, codecModelBytes, List.length_map] using
    AspisOneTx.parsedSummed_length _ _ hp⟩

/-- Record projections come from the returned Prefix's actual record list. -/
theorem packed_record (proof : Slice U8) (source : verifier.View × r1_wire.Prefix)
    (i : Nat) (record : Slice U8) (hrecord : source.2.records.val[i]? = some record) :
    ParseFact_record (Parser.abstractPackedParsed proof source) i record := by
  simp only [ParseFact_record,Parser.abstractPackedParsed,List.getElem?_map,hrecord,
    Option.map_some,Option.getD_some]
  rfl

/-- The whole packed proof tail supplies the certificate interval. -/
theorem packed_certificate_projection (proof : Slice U8) :
    ParseFact_certificate (codecModelBytes proof)
      (nativeSlice proof AspisOneTx.certificateStart proof.val.length) := by
  unfold ParseFact_certificate
  rw [nativeSlice_bytes]
  unfold slice
  apply List.take_of_length_le
  simp only [codecModelBytes,List.length_map,List.length_drop]
  omega

/-- The semantic supplier consumes an actual returned record; its old byte
projection premise is discharged by packed_record. The carrier-size bound
is still explicit pending the separate row-size join. -/
theorem packed_semantic_supplier
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (proof : Slice U8)
    (source : verifier.View × r1_wire.Prefix) (H : Bytes → State)
    (hbounds : ParseFact_rowBounds (codecModelBytes proof) (Parser.abstractPackedParsed proof source))
    (i : Nat) (lo : 0 < i) (hi : i < 27) (record : Slice U8)
    (hrecord : source.2.records.val[i]? = some record) :
    ∃ m, LiteralTranscript.erase (msgsOf D E pub (codecModelBytes proof)
      (Parser.abstractPackedParsed proof source) H i) = .payload m ∧
      codecModelBytes record = m.val := by
  exact semantic_supplier D E pub _ _ H hbounds i lo hi record
    (packed_record proof source i record hrecord)

#print axioms packed_certificate_projection
#print axioms packed_semantic_supplier
#print axioms packed_parsed
#print axioms packed_wire_length
#print axioms packed_record
end AspisRefine.Messages
