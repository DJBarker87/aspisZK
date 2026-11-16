import AspisCodecComplete
import AspisParserAdmission

namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open AspisR1.RetainedFieldByteCodec
open AspisR1.OraclePortCompactDraft

theorem codec_modelBytes_eq (c : Slice U8) : codecModelBytes c = modelBytes c := rfl

theorem codec_little_word (b : WordBytes) :
    little (List.ofFn b) = (decodeWordLE b).val := by
  simp [List.ofFn_succ, little, decodeWordLE]
  omega

/-- The strict sixteen-byte decoder and compact-model canonicality test
use the same four little-endian limb bounds. -/
theorem codec_qm31_canonical (b : List (Fin 256)) (hl : b.length = 16) :
    (∃ x, decodeQM31Bytes b = some x) ↔ canonical b := by
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,rfl⟩ := codec_list_sixteen b hl
  simp only [decodeQM31Bytes, codec_fixed_sixteen, Option.bind_some]
  unfold decodeQM31LE
  split
  · rename_i h
    simp only [Option.some.injEq, exists_eq', true_iff]
    simp only [canonical, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceMod, Nat.reduceDiv, true_and, List.mem_range]
    intro j hj
    have hh := h ⟨j,hj⟩
    interval_cases j <;>
      simp [slice,little,codec_qm31_word0,codec_qm31_word1,codec_qm31_word2,
        codec_qm31_word3,decodeWordLE,m31Modulus,rawCandidateCount] at hh ⊢ <;> omega
  · rename_i h
    simp only [reduceCtorEq, exists_false, false_iff]
    intro hc
    apply h
    intro j
    have hh := hc.2 j.val (by simp)
    fin_cases j <;>
      simp [slice,little,codec_qm31_word0,codec_qm31_word1,codec_qm31_word2,
        codec_qm31_word3,decodeWordLE,m31Modulus,rawCandidateCount] at hh ⊢ <;> omega

theorem codecFact_M31_accepts : CodecFact_M31_accepts := by
  intro a
  have hl : a.val.length = 4 := by have := a.property; scalar_tac
  have hw : little (a.val.map modelByte) = (decodeWordLE (codecWordBytes a)).val := by
    rw [← codec_little_word]
    congr 1
    exact codec_array4_model_bytes a
  rw [hw]
  have hcanon : (∃ x, aspis_core.field.M31.from_le_bytes a = .ok (some x)) ↔
      (∃ x, aspis_core.field.M31.from_le_bytes a = .ok (some x) ∧ CanonM31 x) := by
    constructor
    · rintro ⟨x,hx⟩; exact ⟨x,hx,m31_from_le_bytes_canonical a x hx⟩
    · rintro ⟨x,hx,_⟩; exact ⟨x,hx⟩
  rw [hcanon, m31_from_le_bytes_accepts_iff]
  simp [decodeM31LE,m31Modulus,rawCandidateCount]

theorem codecFact_QM31_accepts_prefix : CodecFact_QM31_accepts_prefix := by
  intro c hl
  rw [qm31_from_le_bytes_prefix c hl]
  have ht : (codecTake 16 c).val.length = 16 := by
    simp [codecTake, Nat.min_eq_left hl]
  obtain ⟨r,hr,he,hc⟩ := qm31_from_le_bytes_exact (codecTake 16 c) ht
  have hh := qm31_from_le_bytes_accepts_iff (codecTake 16 c) ht
  have hcanon : (∃ x, aspis_core.field.QM31.from_le_bytes (codecTake 16 c) = .ok (some x)) ↔
      (∃ x, aspis_core.field.QM31.from_le_bytes (codecTake 16 c) = .ok (some x) ∧ CanonQM31 x) := by
    rw [hr]
    cases r <;> simp_all
  rw [hcanon, hh, codec_qm31_canonical _ (by rw [codec_modelBytes_eq]; simpa [modelBytes] using ht)]
  simp [codec_modelBytes_eq, modelBytes, codecTake, slice, List.map_take]

theorem codec_forall_two (P : Nat → Prop) : (∀ j < 2, P j) ↔ P 0 ∧ P 1 := by
  constructor
  · intro h; exact ⟨h 0 (by omega), h 1 (by omega)⟩
  · rintro ⟨h0,h1⟩ j hj
    have he : j = 0 ∨ j = 1 := by omega
    rcases he with rfl | rfl <;> assumption

/-- Strict wide decoding accepts exactly the compact model's eight bounds. -/
theorem codec_wide_canonical (c : Slice U8) (hl : c.val.length = 32) :
    (∃ x, AspisR1.FoldedLeafCodec.decodeWide (codecModelBytes c) = some x) ↔
      canonical (modelBytes c) := by
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,hs⟩ := codec_list_thirtytwo c.val hl
  have he : c = codecSlice32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 := by
    apply Slice.ext
    exact hs
  subst c
  rw [codec_model_wide_thirtytwo]
  have hc := canonical_chunks (modelBytes (codecSlice32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31)) 4 2 (by decide) (by rfl)
  rw [hc]
  rw [show (∀ j < 2, canonical (slice (modelBytes (codecSlice32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31)) (16*j) 16)) ↔
      canonical (codecModelBytes (codecSlice16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15)) ∧
      canonical (codecModelBytes (codecSlice16 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31)) by
    rw [codec_forall_two]
    rfl]
  rw [← codec_qm31_canonical _ (by rfl), ← codec_qm31_canonical _ (by rfl)]
  cases h0 : decodeQM31Bytes (codecModelBytes (codecSlice16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15)) <;>
    cases h1 : decodeQM31Bytes (codecModelBytes (codecSlice16 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31)) <;> simp

theorem codecFact_WideExact_accepts_exact : CodecFact_WideExact_accepts_exact := by
  intro c hl
  obtain ⟨r,hr,he,hc⟩ := wide_from_le_bytes_exact c hl
  have hcanon : (∃ x, aspis_core.field.wide_exact.WideExact.from_le_bytes c = .ok (some x)) ↔
      (∃ x, aspis_core.field.wide_exact.WideExact.from_le_bytes c = .ok (some x) ∧ CanonE x) := by
    rw [hr]
    cases r <;> simp_all
  rw [hcanon, wide_from_le_bytes_accepts_iff, codec_wide_canonical c hl]

#print axioms codec_forall_two
#print axioms codec_modelBytes_eq
#print axioms codec_little_word
#print axioms codec_qm31_canonical
#print axioms codec_wide_canonical
#print axioms codecFact_M31_accepts
#print axioms codecFact_QM31_accepts_prefix
#print axioms codecFact_WideExact_accepts_exact
end AspisRefine.Parser
