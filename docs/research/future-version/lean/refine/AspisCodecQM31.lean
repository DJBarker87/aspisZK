import AspisCodecPair
import R1RetainedExactLimbCodec

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisR1.RetainedFieldByteCodec
open AspisR1.RetainedExactLimbCodec
open AspisV8R15.ExactTowerBase

/-- Decompose the retained strict model decoder into its four word tests. -/
theorem codec_qm31_model_words (bytes : QM31Bytes) :
    decodeQM31LE bytes =
      (do let a ← decodeM31LE (qm31LimbBytes bytes 0)
          let b ← decodeM31LE (qm31LimbBytes bytes 1)
          let c ← decodeM31LE (qm31LimbBytes bytes 2)
          let d ← decodeM31LE (qm31LimbBytes bytes 3)
          some ![a,b,c,d]) := by
  have hall : (∀ i, (decodeWordLE (qm31LimbBytes bytes i)).val < m31Modulus) ↔
      (decodeWordLE (qm31LimbBytes bytes 0)).val < m31Modulus ∧
      (decodeWordLE (qm31LimbBytes bytes 1)).val < m31Modulus ∧
      (decodeWordLE (qm31LimbBytes bytes 2)).val < m31Modulus ∧
      (decodeWordLE (qm31LimbBytes bytes 3)).val < m31Modulus := by
    constructor
    · intro h; exact ⟨h 0,h 1,h 2,h 3⟩
    · rintro ⟨h0,h1,h2,h3⟩ i; fin_cases i <;> assumption
  by_cases h0 : (decodeWordLE (qm31LimbBytes bytes 0)).val < m31Modulus <;>
    by_cases h1 : (decodeWordLE (qm31LimbBytes bytes 1)).val < m31Modulus <;>
    by_cases h2 : (decodeWordLE (qm31LimbBytes bytes 2)).val < m31Modulus <;>
    by_cases h3 : (decodeWordLE (qm31LimbBytes bytes 3)).val < m31Modulus <;>
    simp [decodeQM31LE, decodeM31LE, hall, h0,h1,h2,h3]
  funext i
  fin_cases i <;> rfl

#print axioms codec_qm31_model_words

theorem codec_m31_residue (a : M31Value) : m31ResidueEquiv a = (a.val : M31Exact) := by
  apply ZMod.val_injective P
  change a.val = (a.val : ZMod P).val
  rw [ZMod.val_natCast_of_lt a.isLt]

def codecSlice16 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : U8) : Slice U8 :=
  Slice.from [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15] (by scalar_tac)

theorem codec_fixed_sixteen (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : AspisR1.RetainedFieldByteCodec.Byte) :
    fixedBytes? 16 [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15] = some ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15] := by
  unfold fixedBytes?
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, _root_.dite_true]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem codec_qm31_word0 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : AspisR1.RetainedFieldByteCodec.Byte) :
    qm31LimbBytes ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15] 0 = ![b0,b1,b2,b3] := by
  funext i
  fin_cases i <;> rfl

theorem codec_qm31_word1 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : AspisR1.RetainedFieldByteCodec.Byte) :
    qm31LimbBytes ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15] 1 = ![b4,b5,b6,b7] := by
  funext i
  fin_cases i <;> rfl

theorem codec_qm31_word2 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : AspisR1.RetainedFieldByteCodec.Byte) :
    qm31LimbBytes ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15] 2 = ![b8,b9,b10,b11] := by
  funext i
  fin_cases i <;> rfl

theorem codec_qm31_word3 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : AspisR1.RetainedFieldByteCodec.Byte) :
    qm31LimbBytes ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15] 3 = ![b12,b13,b14,b15] := by
  funext i
  fin_cases i <;> rfl

theorem qm31_from_le_bytes_halves (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : U8) :
    aspis_core.field.QM31.from_le_bytes (codecSlice16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) =
      (do let a ← aspis_core.field.CM31.from_le_bytes (codecSlice8 b0 b1 b2 b3 b4 b5 b6 b7)
          match a with
          | none => Result.ok none
          | some a =>
            let b ← aspis_core.field.CM31.from_le_bytes (codecSlice8 b8 b9 b10 b11 b12 b13 b14 b15)
            match b with
            | none => Result.ok none
            | some b => Result.ok (some { c0 := a, c1 := b })) := by
  simp [aspis_core.field.QM31.from_le_bytes, codecSlice16, codecSlice8,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index]
  rfl

theorem codec_model_qm31_sixteen (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : U8) :
    (decodeQM31Bytes (codecModelBytes (codecSlice16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15))).map qm31ExactLimbEquiv =
      (do let a ← decodeM31LE (codecWordBytes (codecArray4 b0 b1 b2 b3))
          let b ← decodeM31LE (codecWordBytes (codecArray4 b4 b5 b6 b7))
          let c ← decodeM31LE (codecWordBytes (codecArray4 b8 b9 b10 b11))
          let d ← decodeM31LE (codecWordBytes (codecArray4 b12 b13 b14 b15))
          some (⟨⟨(a.val : M31Exact),(b.val : M31Exact)⟩,
            ⟨(c.val : M31Exact),(d.val : M31Exact)⟩⟩ : QM31Exact)) := by
  simp only [codecModelBytes, codecSlice16, Slice.from_val, List.map_cons, List.map_nil,
    decodeQM31Bytes, codec_fixed_sixteen, Option.bind_some, codec_qm31_model_words,
    codec_qm31_word0,codec_qm31_word1,codec_qm31_word2,codec_qm31_word3,
    codecWordBytes_array4]
  cases h0 : decodeM31LE ![codecByte b0,codecByte b1,codecByte b2,codecByte b3] <;>
    cases h1 : decodeM31LE ![codecByte b4,codecByte b5,codecByte b6,codecByte b7] <;>
    cases h2 : decodeM31LE ![codecByte b8,codecByte b9,codecByte b10,codecByte b11] <;>
    cases h3 : decodeM31LE ![codecByte b12,codecByte b13,codecByte b14,codecByte b15] <;>
    simp only [codecByte] at h0 h1 h2 h3 <;>
    simp [h0,h1,h2,h3,qm31ExactLimbEquiv,limbsToQM31Exact,codec_m31_residue]

#print axioms codec_m31_residue
#print axioms codec_fixed_sixteen
#print axioms codec_qm31_word0
#print axioms codec_qm31_word1
#print axioms codec_qm31_word2
#print axioms codec_qm31_word3
#print axioms qm31_from_le_bytes_halves
#print axioms codec_model_qm31_sixteen

/-- Exact-width emitted QM31 refinement, with canonical outputs. -/
theorem qm31_from_le_bytes_sixteen (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : U8) :
    ∃ result : Option aspis_core.field.QM31,
      aspis_core.field.QM31.from_le_bytes (codecSlice16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) = Result.ok result ∧
      result.map absQM31 =
        (decodeQM31Bytes (codecModelBytes (codecSlice16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15))).map qm31ExactLimbEquiv ∧
      (∀ x, result = some x → CanonQM31 x) := by
  obtain ⟨a,ha,hea,hca⟩ := cm31_from_le_bytes_eight b0 b1 b2 b3 b4 b5 b6 b7
  obtain ⟨b,hb,heb,hcb⟩ := cm31_from_le_bytes_eight b8 b9 b10 b11 b12 b13 b14 b15
  let result := (do let a ← a; let b ← b; some ({ c0 := a, c1 := b } : aspis_core.field.QM31))
  refine ⟨result, ?_, ?_, ?_⟩
  · rw [qm31_from_le_bytes_halves,ha]
    cases a <;> cases b <;> simp [hb,result]
  · rw [codec_model_qm31_sixteen]
    calc
      result.map absQM31 =
          (do let a ← a.map absCM31; let b ← b.map absCM31;
              some (⟨a,b⟩ : QM31Exact)) := by
        cases a <;> cases b <;> rfl
      _ = _ := by
        rw [hea,heb]
        simp only [Bind.bind, Option.bind_assoc, Option.bind_some]

  · intro x hx
    cases a with
    | none => simp [result] at hx
    | some a =>
      cases b with
      | none => simp [result] at hx
      | some b =>
        have he : ({ c0 := a, c1 := b } : aspis_core.field.QM31) = x := by
          simpa [result] using hx
        subst x
        exact ⟨hca a rfl,hcb b rfl⟩

#print axioms qm31_from_le_bytes_sixteen

/-- Structural sixteen-byte decomposition. -/
theorem codec_list_sixteen {α : Type} (l : List α) (h : l.length = 16) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15, l = [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15] := by
  have h0 : (l.take 8).length = 8 := by simp [h]
  have h1 : (l.drop 8).length = 8 := by simp [h]
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,hs0⟩ := codec_list_eight (l.take 8) h0
  obtain ⟨b8,b9,b10,b11,b12,b13,b14,b15,hs1⟩ := codec_list_eight (l.drop 8) h1
  refine ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15, ?_⟩
  rw [← List.take_append_drop 8 l, hs0, hs1]
  rfl

/-- Strict model correspondence on every emitted input of length sixteen. -/
theorem qm31_from_le_bytes_exact (bytes : Slice U8) (h : bytes.val.length = 16) :
    ∃ result : Option aspis_core.field.QM31,
      aspis_core.field.QM31.from_le_bytes bytes = Result.ok result ∧
      result.map absQM31 = (decodeQM31Bytes (codecModelBytes bytes)).map qm31ExactLimbEquiv ∧
      (∀ x, result = some x → CanonQM31 x) := by
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,hs⟩ := codec_list_sixteen bytes.val h
  have hb : bytes = codecSlice16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 := by
    apply Slice.ext
    exact hs
  subst bytes
  exact qm31_from_le_bytes_sixteen b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15

/-- Success iff the unchanged strict model accepts; successful emitted limbs are canonical. -/
theorem qm31_from_le_bytes_accepts_iff (bytes : Slice U8) (h : bytes.val.length = 16) :
    (∃ x, aspis_core.field.QM31.from_le_bytes bytes = Result.ok (some x) ∧ CanonQM31 x) ↔
      ∃ limbs, decodeQM31Bytes (codecModelBytes bytes) = some limbs := by
  obtain ⟨result, hr, he, hc⟩ := qm31_from_le_bytes_exact bytes h
  have hp := congrArg Option.isSome he
  simp only [Option.isSome_map] at hp
  rw [hr]
  cases result <;> cases hm : decodeQM31Bytes (codecModelBytes bytes) <;> simp_all

#print axioms codec_list_sixteen
#print axioms qm31_from_le_bytes_exact
#print axioms qm31_from_le_bytes_accepts_iff
end AspisRefine
