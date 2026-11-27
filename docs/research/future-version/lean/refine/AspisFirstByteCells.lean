import AspisFirstBaseWords
import AspisFirstExtensionRead
import AspisCodecParserFacts

set_option autoImplicit false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open AspisR1

/-- The raw four-byte view is the checked slice at the same address. -/
theorem first_base_bytes_slice (q : Array U8 480#usize) (n : Nat) (hn : n+4 ≤ 480) :
    Array.to_slice (firstBaseBytes4 q n) = Parser.byteSlice (Array.to_slice q) n 4 := by
  apply Slice.ext
  have hq : q.val.length = 480 := by simp
  apply List.ext_getElem
  · simp [firstBaseBytes4,Parser.byteSlice,List.slice,hq]; omega
  · intro j hj hj'
    have hj4 : j < 4 := by simpa [firstBaseBytes4] using hj
    interval_cases j <;>
      simp [firstBaseBytes4,Parser.byteSlice,List.slice,List.getD,
        List.getElem?_eq_getElem,hq,show n < 480 by omega,
        show n+1 < 480 by omega,show n+2 < 480 by omega,show n+3 < 480 by omega]

/-- The raw sixteen-byte view is the checked slice at the same address. -/
theorem first_raw_bytes_slice (q : Array U8 608#usize) (n : Nat) (hn : n+16 ≤ 608) :
    firstRawBytes q n = Parser.byteSlice (Array.to_slice q) n 16 := by
  apply Slice.ext
  have hq : q.val.length = 608 := by simp
  apply List.ext_getElem
  · simp [firstRawBytes,Parser.byteSlice,List.slice,hq]; omega
  · intro j hj hj'
    have hj16 : j < 16 := by simpa [firstRawBytes] using hj
    interval_cases j <;>
      simp (disch := omega) [firstRawBytes,Parser.byteSlice,List.slice,List.getD,
        List.getElem?_eq_getElem,hq,Nat.add_assoc]

/-- A canonical four-byte raw view supplies both the native scan and its
strict model value. No byte value is enumerated. -/
theorem first_base_cell_model (q : Array U8 480#usize) (n : Nat)
    (hc : OraclePortCompactDraft.canonical (codecModelBytes (Array.to_slice (firstBaseBytes4 q n)))) :
    (∃ x, aspis_core.field.M31.from_le_bytes (firstBaseBytes4 q n) = .ok (some x)) ∧
    ExactLeafFieldCodec.decodeM31 (codecModelBytes (Array.to_slice (firstBaseBytes4 q n))) =
      some ((firstBaseWord64 q n).val : M31Exact) := by
  have hl : (codecModelBytes (Array.to_slice (firstBaseBytes4 q n))).length = 4 := by
    simp [codecModelBytes]
  have bound : OraclePortCompactDraft.little
      (codecModelBytes (Array.to_slice (firstBaseBytes4 q n))) < 2147483647 := by
    have h := hc.2 0 (by simp [hl])
    simpa only [OraclePortCompactDraft.slice,List.drop_zero,List.take_of_length_le hl.le,
      Nat.mul_zero] using h
  have scan := (Parser.codecFact_M31_accepts (firstBaseBytes4 q n)).mpr bound
  obtain ⟨x,hx⟩ := scan
  have he := m31_from_le_bytes_list_refines (firstBaseBytes4 q n)
  rw [hx,bind_ok] at he
  have hm := Result.ok_injective he
  have raw : x = firstBaseWord q n := by
    unfold aspis_core.field.M31.from_le_bytes at hx
    simp only [bind_lift] at hx
    split at hx
    · have hh := Result.ok_injective hx
      cases hh
    · exact (Option.some.inj (Result.ok_injective hx)).symm
  refine ⟨⟨x,hx⟩,?_⟩
  rw [first_base_word64_value,← raw]
  change (RetainedFieldByteCodec.decodeM31Bytes _).map RetainedExactLimbCodec.m31ResidueEquiv = _
  have funcs : (fun a : RetainedFieldByteCodec.M31Value => (a.val : M31Exact)) =
      RetainedExactLimbCodec.m31ResidueEquiv := by
    funext a
    exact (codec_m31_residue a).symm
  rw [funcs] at hm
  simpa only [Option.map_some,absM31] using hm.symm

/-- A canonical sixteen-byte raw view supplies the native scan and exact
QM31 model cell. The checked reader determines canonicality of the raw limbs. -/
theorem first_extension_cell_model (q : Array U8 608#usize) (n : Nat)
    (hc : OraclePortCompactDraft.canonical (codecModelBytes (firstRawBytes q n))) :
    (∃ x, aspis_core.field.QM31.from_le_bytes (firstRawBytes q n) = .ok (some x)) ∧
    ExactLeafFieldCodec.decodeQM31 (codecModelBytes (firstRawBytes q n)) =
      some (absQM31 (firstRawK q n)) := by
  classical
  have hl : (firstRawBytes q n).val.length = 16 := by simp [firstRawBytes]
  obtain ⟨v,hv⟩ := (Parser.codec_qm31_canonical _ (by simpa [codecModelBytes] using hl)).mpr hc
  obtain ⟨r,hr,he,_⟩ := qm31_from_le_bytes_exact (firstRawBytes q n) hl
  rw [hv,Option.map_some] at he
  cases r with
  | none => cases he
  | some x =>
    have eq := Result.ok_injective (hr.symm.trans (first_scanned_decoder q n))
    have cx : CanonQM31 (firstRawK q n) := by
      by_contra hn
      simp only [firstCheckedK,hn,ite_false] at eq
      cases eq
    have ex : x = firstRawK q n := by
      simpa only [firstCheckedK,cx,ite_true,Option.some.injEq] using eq
    refine ⟨⟨x,hr⟩,?_⟩
    change (RetainedFieldByteCodec.decodeQM31Bytes _).map RetainedExactLimbCodec.qm31ExactLimbEquiv = _
    rw [hv,Option.map_some,← ex]
    exact he.symm

#print axioms first_base_bytes_slice
#print axioms first_raw_bytes_slice
#print axioms first_base_cell_model
#print axioms first_extension_cell_model
end AspisRefine
