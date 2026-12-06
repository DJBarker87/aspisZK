import AspisParserPackedPath
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft
noncomputable section

/-- All-input rejection counterpart: aborts, errors and non-success cannot
masquerade as a successful parser-stage trace. -/
theorem packed_parse_path_none_iff
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (proof : Slice U8) :
    AspisOneTx.parseSummed (modelBytes proof)=none ↔
      ¬ ∃ source, packedParsePath proof source := by
  constructor
  · rintro hn ⟨source,hs⟩
    have h := (packed_parse_path_iff Contract_sliceArrayNe proof
      (abstractPackedParsed proof source)).mp ⟨source,hs,rfl⟩
    rw [hn] at h
    contradiction
  · intro hn
    cases hp : AspisOneTx.parseSummed (modelBytes proof) with
    | none => rfl
    | some p =>
      obtain ⟨source,hs,ha⟩ := (packed_parse_path_iff Contract_sliceArrayNe proof p).mpr hp
      exact False.elim (hn ⟨source,hs⟩)

/-- The emitted Prefix root is exactly the separate root interval used by the
model, in addition to the complete row-list abstraction. -/
theorem packed_parse_path_root
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix)
    (h : packedParsePath proof source) :
    source.2.c1_root.val.map modelByte=slice (modelBytes proof) 16 32 := by
  obtain ⟨hh,hs,encoded,compactY1,semanticOut,y1Out,semantic,y1,
    hread,hyread,hso,hyo,hexp,hyexp,hview,hparse⟩ := h
  have hp := packed_header_length Contract_sliceArrayNe proof hh
  obtain ⟨hread',hyread'⟩ := packed_reads proof (by omega)
  rw [hread'] at hread
  have heq : byteSlice proof 16 7015=encoded := by simpa using hread
  subst encoded
  obtain ⟨v,hv,hvl,hroot,hrows⟩ := packed_expand_prefix_semanticRows proof semanticOut (by omega) hso
  rw [hv] at hexp
  have heq : v=semantic := by simpa using hexp
  subst semantic
  obtain ⟨view',hview',hsem,hy1⟩ := wide_view_result proof v y1 hp
    ((canonical_scan_iff codecFact_M31_accepts codecFact_QM31_accepts_prefix
      codecFact_WideExact_accepts_exact proof hp).mp hs)
  rw [hview] at hview'
  have heq : source.1=view' := by simpa using hview'
  rw [← heq] at hsem
  rw [hsem] at hparse
  have hr := ((prefix_parse_result v source.2 hvl).mp hparse).1
  calc
    _ = (modelBytes v).take 32 := by rw [hr]; simp [modelBytes,List.map_take]
    _ = _ := hroot

#print axioms packed_parse_path_none_iff
#print axioms packed_parse_path_root
end
end AspisRefine.Parser
