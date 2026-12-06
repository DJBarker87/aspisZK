import AspisParserLayout
import AspisParserControl

namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe

/-- All wrong-length inputs reject cleanly and retain the output buffer.
This does not assert success on the remaining length class. -/
theorem expand_semantic_length_reject (encoded out : Slice U8)
    (h : encoded.val.length ≠ 7015 ∨ out.val.length ≠ 13831) :
    compact.expand_semantic encoded out = .ok (.Err compact.CodecError.Length,out) := by
  by_cases he : encoded.val.length = 7015
  · have ho := h.resolve_left (by simp [he])
    simp [compact.expand_semantic, compact_semantic_bytes, logical_semantic_bytes,he,ho]
  · simp [compact.expand_semantic, compact_semantic_bytes,he]

/-- The short-root case is a clean wire Length error, not an abort. -/
theorem prefix_parse_short (bytes : Slice U8) (h : bytes.val.length < 32) :
    r1_wire.Prefix.parse bytes = .ok (.Err (r1_wire.Error.Length 0#u8)) := by
  simp [r1_wire.Prefix.parse, h]

#print axioms expand_semantic_length_reject
#print axioms prefix_parse_short
end AspisRefine.Parser
