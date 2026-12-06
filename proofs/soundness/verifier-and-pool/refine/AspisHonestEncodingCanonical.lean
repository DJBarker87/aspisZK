import AspisHonestCompactValues
import AspisHonestPackedOpenings

/-! Canonicality of typed encodings, by symbolic concatenation and fixed-width
codec identities. No concrete field array or packed opening is evaluated. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestEncodingCanonical
open AspisV8R19.DuplexFrames AspisR1 AspisR1.OraclePortCompactDraft
open RetainedFieldByteCodec ExactLeafFieldCodec MixedLeafEncoding FoldedLeafCodec

theorem append (a b : Bytes) (ha : canonical a) (hb : canonical b) : canonical (a ++ b) := by
  have ha0 := ha.1
  have hb0 := hb.1
  refine ⟨by rw [List.length_append, Nat.add_mod, ha0, hb0],?_⟩
  intro j hj
  have hjb : j < (a.length+b.length)/4 := by simpa only [List.length_append, List.mem_range] using hj
  have da : 4*(a.length/4) = a.length := by omega
  have db : 4*(b.length/4) = b.length := by omega
  by_cases h : j < a.length/4
  · rw [HonestStoredSlices.before_suffix a b (4*j) 4 (by omega)]
    exact ha.2 j (List.mem_range.mpr h)
  · have he : 4*j = a.length + 4*(j-a.length/4) := by omega
    have ht : slice (a++b) (4*j) 4 = slice b (4*(j-a.length/4)) 4 := by
      rw [he, slice, ← List.drop_drop, List.drop_left]
      rfl
    rw [ht]
    exact hb.2 _ (List.mem_range.mpr (by omega))

theorem flatMap {α : Type} (encode : α → Bytes) (hc : ∀ x, canonical (encode x))
    (xs : List α) : canonical (xs.flatMap encode) := by
  induction xs with
  | nil => simp [canonical]
  | cons x xs ih => exact append _ _ (hc x) ih

theorem m31 (x : ExactLeafFieldCodec.M31Exact) : canonical (ExactLeafFieldCodec.encodeM31 x) := by
  have hl := ExactLeafFieldCodec.encodeM31_length x
  refine ⟨by rw [hl],?_⟩
  intro j hj
  have hz : j = 0 := by have h := List.mem_range.mp hj; rw [hl] at h; omega
  subst j
  simp only [Nat.mul_zero, slice, List.drop_zero, ← hl, List.take_length]
  unfold ExactLeafFieldCodec.encodeM31 ListFieldCodec.encodeM31Bytes
  rw [Parser.codec_little_word]
  change (decodeWordLE (encodeWordLE (m31AsRawWord _))).val < _
  rw [decodeWordLE_encodeWordLE]
  exact (RetainedExactLimbCodec.m31ResidueEquiv.symm x).isLt

theorem qm31 (x : ExactLeafFieldCodec.QM31Exact) : canonical (ExactLeafFieldCodec.encodeQM31 x) := by
  apply (Parser.codec_qm31_canonical _ (ExactLeafFieldCodec.encodeQM31_length x)).mp
  exact ⟨_,ListFieldCodec.decodeQM31Bytes_encode _⟩

theorem wide (x : AspisWideTower.WideExact) : canonical (encodeWide x) := by
  unfold encodeWide StrictWideByteCodec.encodeWideLE
  rw [List.ofFn_fin_append]
  exact append _ _ (qm31 _) (qm31 _)

theorem c1 (x : C1) : canonical (encodeC1 x) := by
  apply flatMap
  intro slot
  exact append _ _ (flatMap _ m31 _) (qm31 _)

theorem c2 (x : C2) : canonical (encodeC2 x) := by
  apply flatMap
  intro slot
  exact flatMap _ qm31 _

theorem folded (x : Folded) : canonical (encodeFolded x) := flatMap _ wide _

theorem packed (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded)
    (s : Nat → Nat → AspisV8R19.SourceDuplexStep.State) (pos : Fin 22) :
    openingCanonical (HonestPackedOpenings.block c1 c2 v s pos) := by
  have h := HonestPackedOpenings.block_parts c1 c2 v s pos
  have hb : (HonestPackedOpenings.block c1 c2 v s pos).take 608 =
      encodeC1 (c1 (4*pos.val)) ++ encodeC2 (c2 (4*pos.val)) := by
    simp [HonestPackedOpenings.block, List.append_assoc, List.take_append,
      encodeC1_length, encodeC2_length]
  exact ⟨hb ▸ append _ _ (HonestEncodingCanonical.c1 _) (HonestEncodingCanonical.c2 _),
    h.2.2.2.2.1 ▸ folded _⟩

#print axioms append
#print axioms flatMap
#print axioms m31
#print axioms qm31
#print axioms wide
#print axioms c1
#print axioms c2
#print axioms folded
#print axioms packed
end AspisRefine.HonestEncodingCanonical
