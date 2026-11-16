import AspisDigPackedSemanticState

/-! Discharge the opening supplier projections from actual packed parser
success. No field, frame or msgsOf equation is a premise. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 OraclePortCompactDraft

/-- Exact wide_view projections, retaining its actual inactive decoder. -/
theorem wide_view_suppliers (proof semantic y1 : Slice U8) (v : verifier.View)
    (hp : proof.val.length = 55815)
    (h : verifier.candidate.wide_view proof semantic y1 = .ok (.Ok v)) :
    v.y1 = y1 ∧ ∃ raw : Slice U8,
      ParseFact_inactiveBytes (codecModelBytes proof) raw ∧
      aspis_core.field.wide_exact.WideExact.from_le_bytes raw = .ok (some v.inactive) ∧
      ParseFact_round0 (codecModelBytes proof) v ∧
      ParseFact_foldedRoot (codecModelBytes proof) v ∧
      ParseFact_round1 (codecModelBytes proof) v ∧
      ParseFact_final (codecModelBytes proof) v := by
  unfold verifier.candidate.wide_view at h
  rw [Parser.offset_inactive,Parser.offset_round0] at h
  simp only [bind_ok] at h
  rw [Parser.range_index proof 7495#usize 7527#usize (by decide) (by simp; omega)] at h
  simp only [show (7495#usize).val=7495 from rfl,
    show (7527#usize).val=7527 from rfl,show 7527-7495=32 from rfl,bind_ok] at h
  obtain ⟨o,hr,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases o with
  | none => have he := Result.ok_injective h; cases he
  | some x =>
    rw [Parser.offset_folded_root] at h
    simp only [bind_ok] at h
    rw [Parser.range_index proof 7527#usize 7751#usize (by decide) (by simp; omega)] at h
    simp only [bind_ok] at h
    rw [Parser.offset_round1] at h
    simp only [bind_ok] at h
    rw [Parser.range_index proof 7751#usize 7783#usize (by decide) (by simp; omega)] at h
    simp only [show (7751#usize).val=7751 from rfl,
      show (7783#usize).val=7783 from rfl,show 7783-7751=32 from rfl,bind_ok] at h
    have hlen : Slice.len (Parser.byteSlice proof 7751 32) = 32#usize := by
      apply UScalar.val_eq_imp
      exact Parser.byteSlice_length _ _ _ (by omega)
    simp only [core.array.TryFromSharedArraySlice.try_from,hlen,↓reduceDIte,bind_ok,
      core.result.Result.unwrap] at h
    rw [Parser.offset_final] at h
    simp only [bind_ok] at h
    rw [Parser.range_index proof 7783#usize 8007#usize (by decide) (by simp; omega)] at h
    simp only [bind_ok] at h
    rw [Parser.offset_openings] at h
    simp only [bind_ok] at h
    rw [Parser.range_index proof 8007#usize 10055#usize (by decide) (by simp; omega)] at h
    simp only [bind_ok] at h
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    subst v
    refine ⟨rfl,Parser.byteSlice proof 7495 32,?_,hr,?_,?_,?_,?_⟩
    · exact Parser.modelBytes_byteSlice proof 7495 32
    · exact Parser.modelBytes_byteSlice proof 7527 224
    · simp only [ParseFact_foldedRoot,Option.map_some,Option.some.injEq]
      simp only [codecModelBytes,Aeneas.Std.Array.to_slice,Slice.from_val,Aeneas.Std.Array.from_val]
      change Parser.modelBytes (Parser.byteSlice proof 7751 32) = slice (Parser.modelBytes proof) 7751 32
      exact Parser.modelBytes_byteSlice proof 7751 32
    · exact Parser.modelBytes_byteSlice proof 7783 224
    · exact Parser.modelBytes_byteSlice proof 8007 2048

/-- All row-27..31 supplier facts are consequences of the actual buffered
packed parser, including expanded y1 and the inactive read. -/
theorem packed_view_suppliers
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix)
    (hsource : Parser.packedBufferedParsePath proof source) :
    ParseFact_y1 (codecModelBytes proof) source.1 ∧ ∃ raw : Slice U8,
      ParseFact_inactiveBytes (codecModelBytes proof) raw ∧
      aspis_core.field.wide_exact.WideExact.from_le_bytes raw = .ok (some source.1.inactive) ∧
      ParseFact_round0 (codecModelBytes proof) source.1 ∧
      ParseFact_foldedRoot (codecModelBytes proof) source.1 ∧
      ParseFact_round1 (codecModelBytes proof) source.1 ∧
      ParseFact_final (codecModelBytes proof) source.1 := by
  have hl := (packed_wire_length Contract_sliceArrayNe proof source hsource).2
  have hp : proof.val.length = 55815 := by simpa only [codecModelBytes,List.length_map] using hl
  have hpath := (Parser.packed_buffered_path_iff Contract_sliceArrayNe proof source).mp hsource
  obtain ⟨hh,hs,encoded,compactY1,semanticOut,y1Out,semantic,y1,
    hread,hyread,hso,hyo,hexp,hyexp,hview,hparse⟩ := hpath
  obtain ⟨hy,rest⟩ := wide_view_suppliers proof semantic y1 source.1 hp hview
  refine ⟨?_,rest⟩
  have hyr := (Parser.packed_reads proof (by omega)).2
  rw [hyr] at hyread
  have heq : Parser.byteSlice proof 7031 464 = compactY1 := Result.ok_injective hyread
  subst compactY1
  obtain ⟨y,he,hbytes⟩ := Parser.expand_values_result (Parser.byteSlice proof 7031 464) y1Out 29
    (by rw [Parser.byteSlice_length _ _ _ (by omega)]) hyo
  rw [hyexp] at he
  have ey : y1 = y := (Prod.mk.inj (Result.ok_injective he)).2
  rw [← ey] at hbytes
  unfold ParseFact_y1
  rw [hy]
  have hb : Parser.modelBytes y1 = codecModelBytes y1 := by rfl
  rw [hb,Parser.modelBytes_byteSlice] at hbytes
  exact hbytes

#print axioms wide_view_suppliers
#print axioms packed_view_suppliers
end AspisRefine.Messages
end
