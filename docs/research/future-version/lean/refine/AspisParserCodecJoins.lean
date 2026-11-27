import AspisParserChunks
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe
open AspisR1.OraclePortCompactDraft

/-- Acceptance projection required from P1-CODEC's prefix decoder theorem.
It covers exact width and longer inputs by the same first sixteen bytes.
No claim about short inputs (which may reject before an abort) is assumed. -/
def CodecFact_QM31_accepts_prefix : Prop :=
  ∀ c : Slice U8, 16 ≤ c.val.length →
    ((∃ x, aspis_core.field.QM31.from_le_bytes c = .ok (some x)) ↔
      canonical (slice (modelBytes c) 0 16))

/-- Acceptance projection required from P1-CODEC's strict wide decoder.
WideExact checks exact length before decoding; it does not read a prefix. -/
def CodecFact_WideExact_accepts_exact : Prop :=
  ∀ c : Slice U8, c.val.length = 32 →
    ((∃ x, aspis_core.field.wide_exact.WideExact.from_le_bytes c = .ok (some x)) ↔
      canonical (modelBytes c))

private theorem mapped_chunk (c : List U8) (hc : c.length ≤ Usize.max) :
    modelBytes (Slice.from c hc) = c.map modelByte := by simp [modelBytes]

/-- All full QM31 chunks agree with model canonicality at exact region lengths. -/
theorem check_values_accepts
    (CodecFact_QM31 : CodecFact_QM31_accepts_prefix)
    (b : Slice U8) (blocks : Nat) (hl : b.val.length = 16*blocks) :
    compact.check_values b = .ok (.Ok ()) ↔ canonical (modelBytes b) := by
  unfold compact.check_values core.slice.Slice.chunks_exact
  simp only [show (16#usize).val = 16 by rfl, show (16 : Nat) > 0 by decide, ↓reduceDIte, bind_ok]
  rw [check_values_loop_accepts]
  simp only [List.forall_mem_map]
  have hc := chunksExact_canonical b 4 blocks (by decide) hl
  have hcodec (c : List U8) (hm : c ∈ (List.toChunksExact 16 (by decide) b.val).1)
      (hb : c.length ≤ Usize.max) :
      (∃ x, aspis_core.field.QM31.from_le_bytes (Slice.from c hb) = .ok (some x)) ↔
        canonical (c.map modelByte) := by
    have hlen := chunksExact_chunk_length 16 (by decide) b.val c hm
    have hs : (Slice.from c hb).val.length = 16 := by simpa using hlen
    have hh := CodecFact_QM31 (Slice.from c hb) (by omega)
    have ht : List.take 16 (c.map modelByte) = c.map modelByte :=
      List.take_of_length_le (by simp [hlen])
    simpa [slice, modelBytes, ht] using hh
  constructor
  · intro ha
    apply hc.mp
    intro c hm
    exact (hcodec c hm _).mp (ha ⟨c,hm⟩ (by simp))
  · intro ha c hm
    apply (hcodec c.val c.property _).mpr
    exact hc.mpr ha c.val c.property

/-- Every strict WideExact chunk agrees with model canonicality; remainder is empty. -/
theorem echeck_false_accepts
    (CodecFact_WideExact : CodecFact_WideExact_accepts_exact)
    (b : Slice U8) (blocks : Nat) (hl : b.val.length = 32*blocks) :
    verifier.echeck b false = .ok (.Ok ()) ↔ canonical (modelBytes b) := by
  unfold verifier.echeck core.slice.Slice.chunks_exact
  simp only [show (32#usize).val = 32 by rfl, show (32 : Nat) > 0 by decide,
    ↓reduceDIte, bind_ok]
  rw [echeck_loop_false_accepts]
  simp only [List.forall_mem_map]
  have hc := chunksExact_canonical b 8 blocks (by decide) hl
  have hcodec (c : List U8) (hm : c ∈ (List.toChunksExact 32 (by decide) b.val).1)
      (hb : c.length ≤ Usize.max) :
      (∃ x, aspis_core.field.wide_exact.WideExact.from_le_bytes (Slice.from c hb) = .ok (some x)) ↔
        canonical (c.map modelByte) := by
    have hlen := chunksExact_chunk_length 32 (by decide) b.val c hm
    have hs : (Slice.from c hb).val.length = 32 := by simpa using hlen
    simpa [modelBytes] using CodecFact_WideExact (Slice.from c hb) hs
  constructor
  · intro ha
    apply hc.mp
    intro c hm
    exact (hcodec c hm _).mp (ha ⟨c,hm⟩ (by simp))
  · intro ha c hm
    apply (hcodec c.val c.property _).mpr
    exact hc.mpr ha c.val c.property

#print axioms check_values_accepts
#print axioms echeck_false_accepts
#print axioms mapped_chunk
end AspisRefine.Parser
