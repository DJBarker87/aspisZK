import AspisParserExpandedValidation

namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe

/-- A bounded copy in the outer expansion, including mutable back propagation. -/
def copyRange (encoded out : Slice U8) (src stop dst dend : Usize) : Result (Slice U8) := do
  let (s,back) ← core.slice.index.Slice.index_mut
    (core.slice.index.SliceIndexRangeUsizeSlice U8) out {start := dst, «end» := dend}
  let c ← core.slice.index.Slice.index
    (core.slice.index.SliceIndexRangeUsizeSlice U8) encoded {start := src, «end» := stop}
  let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s c
  .ok (back s1)

theorem copyRange_result (encoded out : Slice U8) (src stop dst dend : Usize)
    (hs : src.val ≤ stop.val) (he : stop.val ≤ encoded.val.length)
    (hd : dst.val ≤ dend.val) (ho : dend.val ≤ out.val.length)
    (hn : stop.val-src.val = dend.val-dst.val) :
    ∃ v, copyRange encoded out src stop dst dend = .ok v ∧
      v.val = out.val.setSlice! dst.val (byteSlice encoded src.val (stop.val-src.val)).val := by
  obtain ⟨⟨s,back⟩,hw,hsv,hsl,hback⟩ := result_of_spec _ _
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      {start := dst, «end» := dend} out
      (by simpa only [UScalar.le_equiv] using hd) (by simpa [Slice.length] using ho))
  have hr := range_index encoded src stop hs he
  have hcl := byteSlice_length encoded src.val (stop.val-src.val) (by omega)
  have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s
      (byteSlice encoded src.val (stop.val-src.val)) =
        .ok (byteSlice encoded src.val (stop.val-src.val)) := by
    have hl : Slice.len s = Slice.len (byteSlice encoded src.val (stop.val-src.val)) := by
      apply UScalar.val_eq_imp
      change s.val.length = (byteSlice encoded src.val (stop.val-src.val)).val.length
      simpa only [Slice.length] using hsl.trans (hn.symm.trans hcl.symm)
    simp [core.slice.Slice.copy_from_slice,hl]
  refine ⟨back (byteSlice encoded src.val (stop.val-src.val)),?_,?_⟩
  · simp [copyRange,hw,hr,hcopy]
  · rw [hback]
    simp only [Slice.setSlice!_val]

/-- The compact payload write of the same outer loop. -/
def expandRange (encoded out : Slice U8) (src stop dst dend : Usize) :
    Result ((core.result.Result Unit compact.CodecError) × Slice U8) := do
  let c ← core.slice.index.Slice.index
    (core.slice.index.SliceIndexRangeUsizeSlice U8) encoded {start := src, «end» := stop}
  let (s,back) ← core.slice.index.Slice.index_mut
    (core.slice.index.SliceIndexRangeUsizeSlice U8) out {start := dst, «end» := dend}
  let (r,v) ← compact.expand_values c s
  .ok (r,back v)

/-- Symbolic output invariant for one compact row payload; canonicality is
checked by Prefix.parse later. The complete overwritten interval is explicit. -/
theorem expandRange_result (encoded out : Slice U8) (src stop dst dend : Usize)
    (blocks : Nat) (he : stop.val = src.val+16*blocks)
    (ho : dend.val = dst.val+32*blocks)
    (hb : stop.val ≤ encoded.val.length) (hd : dend.val ≤ out.val.length) :
    ∃ v, expandRange encoded out src stop dst dend = .ok (.Ok (),v) ∧
      modelBytes v = (modelBytes out).setSlice! dst.val
        (AspisR1.OraclePortCompactDraft.expand blocks
          (modelBytes (byteSlice encoded src.val (16*blocks)))) := by
  have hr := range_index encoded src stop (by omega) hb
  obtain ⟨⟨s,back⟩,hw,hsv,hsl,hback⟩ := result_of_spec _ _
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      {start := dst, «end» := dend} out
      (by simp only [UScalar.le_equiv]; omega) (by simpa [Slice.length] using hd))
  have hc : (byteSlice encoded src.val (stop.val-src.val)).val.length = 16*blocks := by
    rw [byteSlice_length _ _ _ (by omega)]; omega
  have hsl' : s.val.length = 32*blocks := by
    change s.val.length = dend.val-dst.val at hsl
    omega
  obtain ⟨v,hv,hvm⟩ := expand_values_result _ s blocks hc hsl'
  refine ⟨back v,?_,?_⟩
  · simp [expandRange,hr,hw,hv]
  · rw [hback]
    simp only [modelBytes, Slice.setSlice!_val]
    change (out.val.setSlice! dst.val v.val).map modelByte = _
    simp only [modelBytes, List.map_setSlice!]
    change (out.val.map modelByte).setSlice! dst.val (modelBytes v) = _
    rw [hvm,show stop.val-src.val = 16*blocks by omega]
    rfl

#print axioms copyRange_result
#print axioms expandRange_result
end AspisRefine.Parser
