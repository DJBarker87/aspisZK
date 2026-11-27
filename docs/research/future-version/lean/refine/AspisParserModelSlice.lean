import AspisParserModelRows
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft
noncomputable section

/-- The unchanged model operation at precisely the packed proof's semantic
record interval. The root remains in the separate preceding 32-byte interval. -/
theorem semanticRows_packed_slice_result (proof : Slice U8)
    (rows : List AspisV8R19.DuplexFrames.Bytes) (h : 7031≤proof.val.length) :
    semanticRows 27 0 (slice (modelBytes proof) 48 6983)=some rows ↔
      rows=compactFrames (byteSlice proof 16 7015) 27 0 ∧
      compactChecks (byteSlice proof 16 7015) 27 0 := by
  have he : (byteSlice proof 16 7015).val.length=7015 := byteSlice_length _ _ _ (by omega)
  have hd : (modelBytes (byteSlice proof 16 7015)).drop (semanticSrc 0)=
      slice (modelBytes proof) 48 6983 := by
    simp [modelBytes_byteSlice,semanticSrc,slice,List.drop_take,List.drop_drop]
  simpa only [hd] using semanticRows_at_result (byteSlice proof 16 7015) 27 0 rows he (by decide)

#print axioms semanticRows_packed_slice_result
end
end AspisRefine.Parser
