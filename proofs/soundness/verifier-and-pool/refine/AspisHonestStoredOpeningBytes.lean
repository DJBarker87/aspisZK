import AspisHonestStoredAlignment
import R1SelectedOpeningData
import AspisHonestEncodingAppend
import AspisHonestStoredSlices

/-! Symbolic serialization of all opening-stage payloads in the complete stored
wire. These are model codec identities; no arithmetic or acceptance premise. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestStoredOpening
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 AspisR1.OraclePortCompactDraft SemanticCoefficientCodec
open MixedLeafEncoding FoldedLeafCodec
open HonestEncodingAppend
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


def inactive (o : SelectedOpeningData.Payloads) : Fin 8 → AspisWideTower.WideExact :=
  fun i => Fin.addCases (m := 1) (n := 7) (motive := fun _ => AspisWideTower.WideExact) (fun _ => o.row28) o.row29 i

def polynomials (o : SelectedOpeningData.Payloads) : Fin 71 → AspisWideTower.WideExact :=
  fun i => Fin.addCases (m := 7) (n := 64) (motive := fun _ => AspisWideTower.WideExact) o.row30.2 o.row31 i

theorem inactive_bytes (o : SelectedOpeningData.Payloads) :
    HonestStoredProof.wides (inactive o) =
      encodeWide o.row28 ++ SelectedFieldSequenceCodec.encodeWide o.row29 := by
  change FixedWidthDecoder.encode FoldedLeafCodec.encodeWide
    (Fin.addCases (fun _ : Fin 1 => o.row28) (o.row29 : Fin 7 → AspisWideTower.WideExact)) = _
  rw [encode_add]
  have h : FixedWidthDecoder.encode FoldedLeafCodec.encodeWide
      (fun _ : Fin 1 => o.row28) = encodeWide o.row28 := by rfl
  rw [h]
  rfl

theorem polynomial_bytes (o : SelectedOpeningData.Payloads) :
    HonestStoredProof.wides (polynomials o) =
      SelectedFieldSequenceCodec.encodeWide o.row30.2 ++ SelectedFieldSequenceCodec.encodeWide o.row31 :=
  encode_add FoldedLeafCodec.encodeWide (o.row30.2 : Fin 7 → AspisWideTower.WideExact)
    (o.row31 : Fin 64 → AspisWideTower.WideExact)

theorem front_bytes (r0 : State) (p : SemanticPrefixCodec.Full)
    (o : SelectedOpeningData.Payloads) :
    HonestStoredProof.front r0 o.row30.1 p o.row25 o.row26 o.row27 (inactive o) (polynomials o) =
      HonestStoredProof.header ++ bytes r0 ++ HonestCompactAssembly.storedSemantic p o.row25 o.row26 ++
      HonestCompactValues.compactValues o.row27 ++ encodeWide o.row28 ++
      SelectedFieldSequenceCodec.encodeWide o.row29 ++ bytes o.row30.1 ++
      SelectedFieldSequenceCodec.encodeWide o.row30.2 ++ SelectedFieldSequenceCodec.encodeWide o.row31 := by
  simp only [HonestStoredProof.front, inactive_bytes, polynomial_bytes, List.append_assoc]

/-- Every physical stage slice, with arbitrary packed/node/certificate suffix. -/
theorem stage_slices (r0 : State) (p : SemanticPrefixCodec.Full)
    (o : SelectedOpeningData.Payloads) (extra : Bytes) :
    let w := HonestStoredProof.front r0 o.row30.1 p o.row25 o.row26 o.row27 (inactive o) (polynomials o) ++ extra
    slice w 7031 464 = HonestCompactValues.compactValues o.row27 ∧
    slice w 7495 32 = encodeWide o.row28 ∧
    slice w 7527 224 = SelectedFieldSequenceCodec.encodeWide o.row29 ∧
    slice w 7751 256 = bytes o.row30.1 ++ SelectedFieldSequenceCodec.encodeWide o.row30.2 ∧
    slice w 8007 2048 = SelectedFieldSequenceCodec.encodeWide o.row31 := by
  dsimp only
  rw [front_bytes]
  refine ⟨?_,?_,?_,?_,?_⟩
  · have h := HonestStoredSlices.middle (HonestStoredProof.header ++ bytes r0 ++ HonestCompactAssembly.storedSemantic p o.row25 o.row26) (HonestCompactValues.compactValues o.row27) (encodeWide o.row28 ++ SelectedFieldSequenceCodec.encodeWide o.row29 ++ bytes o.row30.1 ++ SelectedFieldSequenceCodec.encodeWide o.row30.2 ++ SelectedFieldSequenceCodec.encodeWide o.row31 ++ extra)
    have ha : (HonestStoredProof.header ++ bytes r0 ++ HonestCompactAssembly.storedSemantic p o.row25 o.row26).length = 7031 := by
      simp only [List.length_append, HonestStoredProof.header_length, bytes_length,
        HonestCompactReadback.storedSemantic_length, HonestCompactValues.compactValues_length,
        encodeWide_length, SelectedFieldSequenceCodec.encodeWide_length]
    have hb : (HonestCompactValues.compactValues o.row27).length = 464 := by
      simp only [List.length_append, bytes_length, HonestCompactValues.compactValues_length,
        encodeWide_length, SelectedFieldSequenceCodec.encodeWide_length]
    rw [ha,hb] at h
    simpa only [List.append_assoc] using h
  · have h := HonestStoredSlices.middle (HonestStoredProof.header ++ bytes r0 ++ HonestCompactAssembly.storedSemantic p o.row25 o.row26 ++ HonestCompactValues.compactValues o.row27) (encodeWide o.row28) (SelectedFieldSequenceCodec.encodeWide o.row29 ++ bytes o.row30.1 ++ SelectedFieldSequenceCodec.encodeWide o.row30.2 ++ SelectedFieldSequenceCodec.encodeWide o.row31 ++ extra)
    have ha : (HonestStoredProof.header ++ bytes r0 ++ HonestCompactAssembly.storedSemantic p o.row25 o.row26 ++ HonestCompactValues.compactValues o.row27).length = 7495 := by
      simp only [List.length_append, HonestStoredProof.header_length, bytes_length,
        HonestCompactReadback.storedSemantic_length, HonestCompactValues.compactValues_length,
        encodeWide_length, SelectedFieldSequenceCodec.encodeWide_length]
    have hb : (encodeWide o.row28).length = 32 := by
      simp only [List.length_append, bytes_length, HonestCompactValues.compactValues_length,
        encodeWide_length, SelectedFieldSequenceCodec.encodeWide_length]
    rw [ha,hb] at h
    simpa only [List.append_assoc] using h
  · have h := HonestStoredSlices.middle (HonestStoredProof.header ++ bytes r0 ++ HonestCompactAssembly.storedSemantic p o.row25 o.row26 ++ HonestCompactValues.compactValues o.row27 ++ encodeWide o.row28) (SelectedFieldSequenceCodec.encodeWide o.row29) (bytes o.row30.1 ++ SelectedFieldSequenceCodec.encodeWide o.row30.2 ++ SelectedFieldSequenceCodec.encodeWide o.row31 ++ extra)
    have ha : (HonestStoredProof.header ++ bytes r0 ++ HonestCompactAssembly.storedSemantic p o.row25 o.row26 ++ HonestCompactValues.compactValues o.row27 ++ encodeWide o.row28).length = 7527 := by
      simp only [List.length_append, HonestStoredProof.header_length, bytes_length,
        HonestCompactReadback.storedSemantic_length, HonestCompactValues.compactValues_length,
        encodeWide_length, SelectedFieldSequenceCodec.encodeWide_length]
    have hb : (SelectedFieldSequenceCodec.encodeWide o.row29).length = 224 := by
      simp only [List.length_append, bytes_length, HonestCompactValues.compactValues_length,
        encodeWide_length, SelectedFieldSequenceCodec.encodeWide_length]
    rw [ha,hb] at h
    simpa only [List.append_assoc] using h
  · have h := HonestStoredSlices.middle (HonestStoredProof.header ++ bytes r0 ++ HonestCompactAssembly.storedSemantic p o.row25 o.row26 ++ HonestCompactValues.compactValues o.row27 ++ encodeWide o.row28 ++ SelectedFieldSequenceCodec.encodeWide o.row29) (bytes o.row30.1 ++ SelectedFieldSequenceCodec.encodeWide o.row30.2) (SelectedFieldSequenceCodec.encodeWide o.row31 ++ extra)
    have ha : (HonestStoredProof.header ++ bytes r0 ++ HonestCompactAssembly.storedSemantic p o.row25 o.row26 ++ HonestCompactValues.compactValues o.row27 ++ encodeWide o.row28 ++ SelectedFieldSequenceCodec.encodeWide o.row29).length = 7751 := by
      simp only [List.length_append, HonestStoredProof.header_length, bytes_length,
        HonestCompactReadback.storedSemantic_length, HonestCompactValues.compactValues_length,
        encodeWide_length, SelectedFieldSequenceCodec.encodeWide_length]
    have hb : (bytes o.row30.1 ++ SelectedFieldSequenceCodec.encodeWide o.row30.2).length = 256 := by
      simp only [List.length_append, bytes_length, HonestCompactValues.compactValues_length,
        encodeWide_length, SelectedFieldSequenceCodec.encodeWide_length]
    rw [ha,hb] at h
    simpa only [List.append_assoc] using h
  · have h := HonestStoredSlices.middle (HonestStoredProof.header ++ bytes r0 ++ HonestCompactAssembly.storedSemantic p o.row25 o.row26 ++ HonestCompactValues.compactValues o.row27 ++ encodeWide o.row28 ++ SelectedFieldSequenceCodec.encodeWide o.row29 ++ bytes o.row30.1 ++ SelectedFieldSequenceCodec.encodeWide o.row30.2) (SelectedFieldSequenceCodec.encodeWide o.row31) (extra)
    have ha : (HonestStoredProof.header ++ bytes r0 ++ HonestCompactAssembly.storedSemantic p o.row25 o.row26 ++ HonestCompactValues.compactValues o.row27 ++ encodeWide o.row28 ++ SelectedFieldSequenceCodec.encodeWide o.row29 ++ bytes o.row30.1 ++ SelectedFieldSequenceCodec.encodeWide o.row30.2).length = 8007 := by
      simp only [List.length_append, HonestStoredProof.header_length, bytes_length,
        HonestCompactReadback.storedSemantic_length, HonestCompactValues.compactValues_length,
        encodeWide_length, SelectedFieldSequenceCodec.encodeWide_length]
    have hb : (SelectedFieldSequenceCodec.encodeWide o.row31).length = 2048 := by
      simp only [List.length_append, bytes_length, HonestCompactValues.compactValues_length,
        encodeWide_length, SelectedFieldSequenceCodec.encodeWide_length]
    rw [ha,hb] at h
    simpa only [List.append_assoc] using h

#print axioms inactive_bytes
#print axioms polynomial_bytes
#print axioms front_bytes
#print axioms stage_slices
end AspisRefine.HonestStoredOpening
