import AspisParserCanonicalJoin
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft
noncomputable section

/-- The model scan supplies the already-proved strict inactive-value decoder. -/
theorem scan_inactive_decode (proof : Slice U8) (hp : proof.val.length=55815)
    (hs : scan (modelBytes proof)) :
    ∃ x, aspis_core.field.wide_exact.WideExact.from_le_bytes
      (byteSlice proof 7495 32)=.ok (some x) := by
  apply (codecFact_WideExact_accepts_exact _ (byteSlice_length _ _ _ (by omega))).mpr
  rw [modelBytes_byteSlice,canonical_slice_iff (modelBytes proof) 7495 8
    (by simp only [modelBytes,List.length_map,hp]; omega)]
  have hc := (canonical_slice_iff (modelBytes proof) 7495 64
    (by simp only [modelBytes,List.length_map,hp]; omega)).mp hs.2.1
  intro j hj
  exact hc j (by omega)

/-- All slicing and inactive decoding in the actual wide_view succeed after
scan, and the semantic/y1 slices are retained verbatim. -/
theorem wide_view_result (proof semantic y1 : Slice U8) (hp : proof.val.length=55815)
    (hs : scan (modelBytes proof)) :
    ∃ v, verifier.candidate.wide_view proof semantic y1=.ok (.Ok v) ∧
      v.semantic=semantic ∧ v.y1=y1 := by
  obtain ⟨x,hx⟩ := scan_inactive_decode proof hp hs
  unfold verifier.candidate.wide_view
  rw [offset_inactive,offset_round0]
  simp only [bind_ok]
  rw [range_index proof 7495#usize 7527#usize (by decide) (by simp; omega)]
  simp only [show (7495#usize).val=7495 by rfl,
    show (7527#usize).val=7527 by rfl,show 7527-7495=32 by decide,bind_ok,hx]
  rw [offset_folded_root]
  simp only [bind_ok]
  rw [range_index proof 7527#usize 7751#usize (by decide) (by simp; omega)]
  simp only [bind_ok]
  rw [offset_round1]
  simp only [bind_ok]
  rw [range_index proof 7751#usize 7783#usize (by decide) (by simp; omega)]
  simp only [show (7751#usize).val=7751 by rfl,
    show (7783#usize).val=7783 by rfl,show 7783-7751=32 by decide,bind_ok]
  have hlen : Slice.len (byteSlice proof 7751 32)=32#usize := by
    apply UScalar.val_eq_imp
    exact byteSlice_length _ _ _ (by omega)
  simp only [core.array.TryFromSharedArraySlice.try_from,hlen,↓reduceDIte,bind_ok,
    core.result.Result.unwrap]
  rw [offset_final]
  simp only [bind_ok]
  rw [range_index proof 7783#usize 8007#usize (by decide) (by simp; omega)]
  simp only [bind_ok]
  rw [offset_openings]
  simp only [bind_ok]
  rw [range_index proof 8007#usize 10055#usize (by decide) (by simp; omega)]
  simp only [bind_ok]
  exact ⟨_,rfl,rfl,rfl⟩

#print axioms scan_inactive_decode
#print axioms wide_view_result
end
end AspisRefine.Parser
