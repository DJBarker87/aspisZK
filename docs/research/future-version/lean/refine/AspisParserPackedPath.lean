import AspisParserSemanticRefine
import AspisParserWideView
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft
noncomputable section

/-- The two exact range reads made by prepare_packed, before expansion. -/
def packedSemanticRead (proof : Slice U8) : Result (Slice U8) := do
  let stop ← compact.OFF_Y1
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
    proof {start := compact.OFF_SEMANTIC,«end» := stop}

def packedY1Read (proof : Slice U8) : Result (Slice U8) := do
  let start ← compact.OFF_Y1
  let stop ← compact.OFF_INACTIVE
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
    proof {start,«end» := stop}

theorem packed_reads (proof : Slice U8) (hp : 7495≤proof.val.length) :
    packedSemanticRead proof=.ok (byteSlice proof 16 7015) ∧
    packedY1Read proof=.ok (byteSlice proof 7031 464) := by
  constructor
  · unfold packedSemanticRead
    rw [offset_y1]
    simp only [bind_ok,compact.OFF_SEMANTIC]
    simpa using range_index proof 16#usize 7031#usize (by decide) (by simp; omega)
  · unfold packedY1Read
    rw [offset_y1,offset_inactive]
    simp only [bind_ok]
    simpa using range_index proof 7031#usize 7495#usize (by decide) (by simp; omega)

/-- Data-only abstraction of the actual View and Prefix returned at the parser
cut. Neither carrier has a field asserting acceptance or a refinement fact. -/
def abstractPackedParsed (proof : Slice U8) (source : verifier.View × r1_wire.Prefix) : Parsed :=
  ⟨modelBytes proof,source.2.records.val.map modelBytes⟩

/-- The successful parser-stage trace used by verify_hooked / prepare_packed /
verify_unobserved: shape, scan, both exact reads, semantic and y1 expansion,
wide_view, then Prefix.parse. Buffers are the exact-length parser prestate;
allocation and the later public transcript/cryptographic checks lie outside
this cut. Every computation below is the pinned emitted function itself. -/
def packedParsePath (proof : Slice U8) (source : verifier.View × r1_wire.Prefix) : Prop :=
  verifier.candidate.one_tx.parse_packed_shape proof=.ok (.Ok ()) ∧
  verifier.candidate.canonical_scan proof=.ok (.Ok ()) ∧
  ∃ encoded compactY1 semanticOut y1Out semantic y1,
    packedSemanticRead proof=.ok encoded ∧ packedY1Read proof=.ok compactY1 ∧
    semanticOut.val.length=13831 ∧ y1Out.val.length=928 ∧
    compact.expand_semantic encoded semanticOut=.ok (.Ok (),semantic) ∧
    compact.expand_values compactY1 y1Out=.ok (.Ok (),y1) ∧
    verifier.candidate.wide_view proof semantic y1=.ok (.Ok source.1) ∧
    r1_wire.Prefix.parse source.1.semantic=.ok (.Ok source.2)

/-- Unconditional on proof bytes: all domain and validity conditions come
from source execution. The sole behavioural contract is sliceArrayNe. -/
theorem packed_parse_path_iff
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (proof : Slice U8) (p : Parsed) :
    (∃ source, packedParsePath proof source ∧ abstractPackedParsed proof source=p) ↔
      AspisOneTx.parseSummed (modelBytes proof)=some p := by
  rw [parseSummed_source_checks_codec_closed Contract_sliceArrayNe]
  constructor
  · rintro ⟨⟨view,parsed⟩,⟨hh,hs,encoded,compactY1,semanticOut,y1Out,semantic,y1,
      hread,hyread,hso,hyo,hexp,hyexp,hview,hparse⟩,habs⟩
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
    have heq : view=view' := by simpa using hview'
    subst view'
    rw [hsem] at hparse
    have hr := (hrows (parsed.records.val.map modelBytes)).mp ⟨parsed,hparse,rfl⟩
    cases habs
    exact ⟨hh,hs,hr,rfl⟩
  · rintro ⟨hh,hs,hr,hwire⟩
    have hp := packed_header_length Contract_sliceArrayNe proof hh
    obtain ⟨hread,hyread⟩ := packed_reads proof (by omega)
    let semanticOut := byteSlice proof 0 13831
    let y1Out := byteSlice proof 0 928
    have hso : semanticOut.val.length=13831 := byteSlice_length _ _ _ (by omega)
    have hyo : y1Out.val.length=928 := byteSlice_length _ _ _ (by omega)
    obtain ⟨semantic,hexp,hsl,hroot,hrows⟩ := packed_expand_prefix_semanticRows proof semanticOut (by omega) hso
    obtain ⟨y1,hyexp,hym⟩ := expand_values_result (byteSlice proof 7031 464) y1Out 29
      (byteSlice_length _ _ _ (by omega)) hyo
    obtain ⟨view,hview,hsem,hy1⟩ := wide_view_result proof semantic y1 hp
      ((canonical_scan_iff codecFact_M31_accepts codecFact_QM31_accepts_prefix
        codecFact_WideExact_accepts_exact proof hp).mp hs)
    obtain ⟨parsed,hparse,hrecords⟩ := (hrows p.semantic).mpr hr
    refine ⟨(view,parsed),⟨hh,hs,byteSlice proof 16 7015,byteSlice proof 7031 464,
      semanticOut,y1Out,semantic,y1,hread,hyread,hso,hyo,hexp,hyexp,hview,?_⟩,?_⟩
    · simpa only [hsem] using hparse
    · cases p
      simp only [abstractPackedParsed,Parsed.mk.injEq] at *
      exact ⟨hwire.symm,hrecords⟩

#print axioms packed_reads
#print axioms packed_parse_path_iff
end
end AspisRefine.Parser
