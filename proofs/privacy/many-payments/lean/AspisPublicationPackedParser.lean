import AspisPublicationRecord
import AspisParserPackedResults

noncomputable section
namespace ManySpend2.AspisPublication
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft
set_option autoImplicit false

/-- The existing packed parser at the pinned byte layout, with no decoder
callback. This view contains wire and expanded semantic records; it does NOT
pretend to contain the native oracle-derived queries or Merkle parent answers. -/
def packedView (p : Publication) : Option Parsed := AspisOneTx.parseSummed p.proofBytes

theorem packedView_record (p q : Publication) (bytes : p.proofBytes = q.proofBytes) :
    packedView p = packedView q := by simp only [packedView,bytes]

/-- Exact source-stage correspondence already established for this pin,
now bound to the actual publication bytes. Retains the named slice/array
comparison contract; neither parser success nor source execution is assumed
from an arbitrary Serializer8 round trip. -/
theorem packedView_source_iff
    (comparison : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (p : Publication) (proof : Slice U8) (bytes : AspisRefine.Parser.modelBytes proof = p.proofBytes)
    (parsed : Parsed) :
    packedView p = some parsed ↔
      ∃ source : verifier.View × r1_wire.Prefix,
        AspisRefine.Parser.packedParsePath proof source ∧
        AspisRefine.Parser.abstractPackedParsed proof source = parsed := by
  unfold packedView
  rw [← bytes]
  exact (AspisRefine.Parser.packed_parse_path_iff comparison proof parsed).symm

/-- Source parsing fixes the root bytes and every expanded semantic record.
These are recovered from the wire, with no private simulator inputs. -/
theorem packedView_source_fields
    (comparison : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (p : Publication) (proof : Slice U8) (bytes : AspisRefine.Parser.modelBytes proof = p.proofBytes)
    (source : verifier.View × r1_wire.Prefix)
    (path : AspisRefine.Parser.packedParsePath proof source) :
    packedView p = some (AspisRefine.Parser.abstractPackedParsed proof source) ∧
      source.2.c1_root.val.map AspisRefine.Parser.modelByte = root0 ⟨p.proofBytes,[]⟩ ∧
      (AspisRefine.Parser.abstractPackedParsed proof source).wire = p.proofBytes ∧
      (AspisRefine.Parser.abstractPackedParsed proof source).semantic =
        source.2.records.val.map AspisRefine.Parser.modelBytes := by
  refine ⟨(packedView_source_iff comparison p proof bytes _).mpr ⟨source,path,rfl⟩,?_,?_,rfl⟩
  · simpa only [bytes,root0] using AspisRefine.Parser.packed_parse_path_root comparison proof source path
  · exact bytes

theorem packedView_reject_iff
    (comparison : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (p : Publication) (proof : Slice U8) (bytes : AspisRefine.Parser.modelBytes proof = p.proofBytes) :
    packedView p = none ↔ ¬ ∃ source, AspisRefine.Parser.packedParsePath proof source := by
  unfold packedView
  rw [← bytes]
  exact AspisRefine.Parser.packed_parse_path_none_iff comparison proof

#print axioms packedView_record
#print axioms packedView_source_iff
#print axioms packedView_source_fields
#print axioms packedView_reject_iff
end ManySpend2.AspisPublication
