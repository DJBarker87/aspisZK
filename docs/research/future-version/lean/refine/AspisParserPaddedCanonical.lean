import AspisParserFieldValidation

namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft
attribute [local instance] Classical.propDecidable

/-- A single expanded value as emitted by expand_values. -/
def paddedValueSlice (c : Slice U8) (hc : c.val.length = 16) : Slice U8 :=
  Slice.from (c.val ++ List.replicate 16 0#u8) (by simp [hc]; scalar_tac)

theorem qm31_zero16 :
    aspis_core.field.QM31.from_le_bytes
      (codecSlice16 0#u8 0#u8 0#u8 0#u8 0#u8 0#u8 0#u8 0#u8
        0#u8 0#u8 0#u8 0#u8 0#u8 0#u8 0#u8 0#u8) =
      .ok (some aspis_core.field.QM31.ZERO) := by
  have h := qm31_from_le_bytes_prefix codecZero17 (by simp [codecZero17])
  rw [qm31_accepts_trailing_zero] at h
  simpa [codecTake,codecZero17,codecSlice16,List.replicate_succ] using h.symm

/-- Rebuilt high bytes decode to zero, regardless of low-byte canonicality. -/
theorem padded_wide_decode (c : Slice U8) (hc : c.val.length = 16) :
    aspis_core.field.wide_exact.WideExact.from_le_bytes (paddedValueSlice c hc) =
      (do let x ← aspis_core.field.QM31.from_le_bytes c
          .ok (x.map (fun q => ({c0 := q, c1 := aspis_core.field.QM31.ZERO} :
            aspis_core.field.wide_exact.WideExact)))) := by
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,hs⟩ :=
    codec_list_sixteen c.val hc
  have he : c = codecSlice16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 := by
    apply Slice.ext; exact hs
  subst c
  change aspis_core.field.wide_exact.WideExact.from_le_bytes
    (codecSlice32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      0#u8 0#u8 0#u8 0#u8 0#u8 0#u8 0#u8 0#u8
      0#u8 0#u8 0#u8 0#u8 0#u8 0#u8 0#u8 0#u8) = _
  rw [wide_from_le_bytes_halves]
  obtain ⟨r,hr,_,_⟩ := qm31_from_le_bytes_sixteen b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
  rw [hr]
  cases r <;> simp [qm31_zero16]

/-- Both directions of the per-value canonicality join: Prefix's strict wide
read and high-zero check accept exactly the model's compact canonical values. -/
theorem padded_value_canonical_iff (c : Slice U8) (hc : c.val.length = 16) :
    (∃ x, aspis_core.field.wide_exact.WideExact.from_le_bytes (paddedValueSlice c hc) =
        .ok (some x) ∧ x.c1 = aspis_core.field.QM31.ZERO) ↔
      canonical (modelBytes c) := by
  have hcanon := codecFact_QM31_accepts_prefix c (by omega)
  have ht : slice (modelBytes c) 0 16 = modelBytes c := by
    unfold slice
    rw [List.drop_zero, List.take_of_length_le]
    simpa only [modelBytes,List.length_map] using (le_of_eq hc)
  rw [ht] at hcanon
  rw [← hcanon, padded_wide_decode]
  obtain ⟨r,hr,_,_⟩ := qm31_from_le_bytes_exact c hc
  rw [hr]
  cases r <;> simp

/-- Symbolic chunking of the rebuilt values; no value bytes are evaluated. -/
theorem paddedChunks_chunking (cs : List (Slice U8))
    (hc : ∀ c ∈ cs, c.val.length = 16) :
    List.toChunksExact 32 (by decide) (paddedChunks cs) =
      (cs.map (fun c => c.val ++ List.replicate 16 0#u8),[]) := by
  induction cs with
  | nil => simp [paddedChunks,List.toChunksExact]
  | cons c cs ih =>
    have hc0 := hc c (by simp)
    have hcs : ∀ c ∈ cs, c.val.length = 16 := by
      intro x hx; exact hc x (by simp [hx])
    have hp : (c.val ++ List.replicate 16 0#u8).length = 32 := by simp [hc0]
    have ht : ((c.val ++ List.replicate 16 0#u8) ++ paddedChunks cs).take 32 =
        c.val ++ List.replicate 16 0#u8 := by
      rw [← hp, List.take_left]
    have hd : ((c.val ++ List.replicate 16 0#u8) ++ paddedChunks cs).drop 32 =
        paddedChunks cs := by
      rw [← hp, List.drop_left]
    change List.toChunksExact 32 _ ((c.val ++ List.replicate 16 0#u8) ++ paddedChunks cs) = _
    rw [List.toChunksExact]
    rw [dif_neg (by simp only [List.length_append,hp]; omega), ht, hd, ih hcs]
    rfl

/-- Prefix's emitted validator on the *actual expanded payload*, in both
 directions. The width bound is the ordinary Slice representability bound. -/
theorem validate_expanded_payload (cs : List (Slice U8))
    (hc : ∀ c ∈ cs, c.val.length = 16)
    (hb : (paddedChunks cs).length ≤ Usize.max) (row : U8) :
    r1_wire.validate_record_fields row (Slice.from (paddedChunks cs) hb) = .ok (.Ok ()) ↔
      ∀ c ∈ cs, canonical (modelBytes c) := by
  have hactual : List.toChunksExact (32#usize).val (by decide)
      (Slice.from (paddedChunks cs) hb).val =
      (cs.map (fun c => c.val ++ List.replicate 16 0#u8),[]) :=
    by simpa only [show (32#usize).val = 32 by rfl,Slice.from_val] using paddedChunks_chunking cs hc
  unfold r1_wire.validate_record_fields core.slice.Slice.chunks_exact
  simp only [show (32#usize).val > 0 by decide, ↓reduceDIte, hactual, bind_ok,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  rw [validate_record_fields_loop_accepts]
  · simp only [List.forall_mem_map]
    constructor
    · intro h c hm
      have hx := h ⟨c.val ++ List.replicate 16 0#u8,by rw [hactual]; exact List.mem_map.mpr ⟨c,hm,rfl⟩⟩ (by simp)
      apply (padded_value_canonical_iff c (hc c hm)).mp
      simpa only [paddedValueSlice] using hx
    · intro h c hm
      rcases c with ⟨l,hmem⟩
      rw [hactual] at hmem
      obtain ⟨v,hv,he⟩ := List.mem_map.mp hmem
      have hx := (padded_value_canonical_iff v (hc v hv)).mpr (h v hv)
      have heq : Slice.from l (by rw [← he]; simp [hc v hv]; scalar_tac) = paddedValueSlice v (hc v hv) := by
        apply Slice.ext
        simpa only [paddedValueSlice,Slice.from_val] using he.symm
      rw [heq]
      exact hx
  · simp only [List.length_map,List.length_attach, show (0#usize).val = 0 by rfl,Nat.zero_add]
    rw [hactual]
    have hs := UScalar.hBounds (Slice.len (Slice.from (paddedChunks cs) hb))
    have hl := paddedChunks_length cs hc
    simp only [Slice.len_val,Slice.length,Slice.from_val] at hs
    simp only [List.length_map, List.length_attach, show (0#usize).val = 0 by rfl, Nat.zero_add]
    rw [hl] at hs
    omega

#print axioms paddedChunks_chunking
#print axioms validate_expanded_payload
#print axioms qm31_zero16
#print axioms padded_wide_decode
#print axioms padded_value_canonical_iff
end AspisRefine.Parser
