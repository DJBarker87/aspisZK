import AspisParserSemanticWrites
import AspisParserSemanticDomains

namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe

/-- Exact entry state of the outer loop. The root is copied verbatim and
both offsets start at 32; arbitrary initial output suffix bytes are retained.
This is not a success assertion about the remaining loop. -/
theorem expand_semantic_root (encoded out : Slice U8)
    (he : encoded.val.length = 7015) (ho : out.val.length = 13831) :
    ∃ out1,
      compact.expand_semantic encoded out =
        compact.expand_semantic_loop
          {start := 0#u8, «end» := compact.SEMANTIC_ROWS}
          encoded out1 32#usize 32#usize ∧
      out1.val = encoded.val.take 32 ++ out.val.drop 32 := by
  obtain ⟨⟨s,back⟩,hw,hsv,hsl,hback⟩ := result_of_spec _ _
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      {«end» := 32#usize} out (by simpa [ho]))
  obtain ⟨c,hr,hrv,hrl⟩ := result_of_spec _ _
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      {«end» := 32#usize} encoded (by simpa [he]))
  have hl : Slice.len s = Slice.len c := by
    apply UScalar.val_eq_imp
    change s.val.length = c.val.length
    change s.val.length = 32 at hsl
    change c.val.length = 32 at hrl
    omega
  have hc : core.slice.Slice.copy_from_slice core.marker.CopyU8 s c = .ok c := by
    simp [core.slice.Slice.copy_from_slice,hl]
  refine ⟨back c,?_,?_⟩
  · simp [compact.expand_semantic,compact_semantic_bytes,logical_semantic_bytes,
      he,ho,hw,hr,hc]
  · rw [hback]
    try simp only [Slice.setSlice!_val]
    have hcv : c.val = encoded.val.take 32 := by simpa [List.slice] using hrv
    rw [hcv,setSlice_fit _ _ _ (by simp [he,ho])]
    simp [he]

#print axioms expand_semantic_root
end AspisRefine.Parser
