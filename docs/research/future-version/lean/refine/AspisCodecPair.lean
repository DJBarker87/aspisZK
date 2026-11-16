import AspisCodecWord
import AspisCodecDomains

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisR1.RetainedFieldByteCodec
open AspisV8R15.ExactTowerBase

def codecArray4 (b0 b1 b2 b3 : U8) : Array U8 4#usize :=
  Array.from [b0,b1,b2,b3] (by scalar_tac)

def codecSlice8 (b0 b1 b2 b3 b4 b5 b6 b7 : U8) : Slice U8 :=
  Slice.from [b0,b1,b2,b3,b4,b5,b6,b7] (by scalar_tac)

/-- A structural list split only; it assumes no decoding fact. -/
theorem codec_list_eight {α : Type} (l : List α) (h : l.length = 8) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7, l = [b0,b1,b2,b3,b4,b5,b6,b7] := by
  have h0 : (l.take 4).length = 4 := by simp [h]
  have h1 : (l.drop 4).length = 4 := by simp [h]
  obtain ⟨b0,b1,b2,b3,hs0⟩ := List.length_eq_four.mp h0
  obtain ⟨b4,b5,b6,b7,hs1⟩ := List.length_eq_four.mp h1
  refine ⟨b0,b1,b2,b3,b4,b5,b6,b7, ?_⟩
  rw [← List.take_append_drop 4 l, hs0, hs1]
  rfl

/-- Expose only the two word reads, without reducing symbolic word arithmetic. -/
theorem cm31_from_le_bytes_words (b0 b1 b2 b3 b4 b5 b6 b7 : U8) :
    aspis_core.field.CM31.from_le_bytes (codecSlice8 b0 b1 b2 b3 b4 b5 b6 b7) =
      (do let a ← aspis_core.field.M31.from_le_bytes (codecArray4 b0 b1 b2 b3)
          match a with
          | none => Result.ok none
          | some a =>
            let b ← aspis_core.field.M31.from_le_bytes (codecArray4 b4 b5 b6 b7)
            match b with
            | none => Result.ok none
            | some b => Result.ok (some { a := a, b := b })) := by
  simp [aspis_core.field.CM31.from_le_bytes, codecSlice8, codecArray4,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
    core.array.TryFromArrayCopySlice.try_from]
  rfl

/-- Exact CM31 refinement in terms of the retained model's two M31 decoders.
There is no retained standalone CM31 byte decoder. -/
theorem cm31_from_le_bytes_eight (b0 b1 b2 b3 b4 b5 b6 b7 : U8) :
    ∃ result : Option aspis_core.field.CM31,
      aspis_core.field.CM31.from_le_bytes (codecSlice8 b0 b1 b2 b3 b4 b5 b6 b7) = Result.ok result ∧
      result.map absCM31 =
        (do let a ← decodeM31LE (codecWordBytes (codecArray4 b0 b1 b2 b3))
            let b ← decodeM31LE (codecWordBytes (codecArray4 b4 b5 b6 b7))
            some (⟨(a.val : M31Exact), (b.val : M31Exact)⟩ : CM31Exact)) ∧
      (∀ x, result = some x → CanonCM31 x) := by
  obtain ⟨a,ha,hea,hca⟩ := m31_from_le_bytes_exact (codecArray4 b0 b1 b2 b3)
  obtain ⟨b,hb,heb,hcb⟩ := m31_from_le_bytes_exact (codecArray4 b4 b5 b6 b7)
  rw [cm31_from_le_bytes_words, ha]
  cases a with
  | none =>
    refine ⟨none, by simp, ?_, by simp⟩
    cases hm : decodeM31LE (codecWordBytes (codecArray4 b0 b1 b2 b3)) <;> simp_all
  | some a =>
    cases b with
    | none =>
      refine ⟨none, by simp [hb], ?_, by simp⟩
      cases hm : decodeM31LE (codecWordBytes (codecArray4 b4 b5 b6 b7)) <;> simp_all
    | some b =>
      refine ⟨some { a := a, b := b }, by simp [hb], ?_, ?_⟩
      · cases hm0 : decodeM31LE (codecWordBytes (codecArray4 b0 b1 b2 b3)) <;>
          cases hm1 : decodeM31LE (codecWordBytes (codecArray4 b4 b5 b6 b7)) <;>
          simp_all [absCM31]
      · intro x hx
        cases Option.some.inj hx
        exact ⟨hca a rfl, hcb b rfl⟩

#print axioms codec_list_eight
#print axioms cm31_from_le_bytes_words
#print axioms cm31_from_le_bytes_eight
end AspisRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisR1.RetainedFieldByteCodec
open AspisV8R15.ExactTowerBase

theorem codecWordBytes_array4 (b0 b1 b2 b3 : U8) :
    codecWordBytes (codecArray4 b0 b1 b2 b3) = ![codecByte b0,codecByte b1,codecByte b2,codecByte b3] := by
  funext i
  fin_cases i <;> rfl

theorem codec_fixed_four (b0 b1 b2 b3 : AspisR1.RetainedFieldByteCodec.Byte) :
    fixedBytes? 4 [b0,b1,b2,b3] = some ![b0,b1,b2,b3] := by
  unfold fixedBytes?
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, _root_.dite_true]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The exact eight-byte slice domain; no canonical-input assumption. -/
theorem cm31_from_le_bytes_exact (bytes : Slice U8) (h : bytes.val.length = 8) :
    ∃ result : Option aspis_core.field.CM31,
      aspis_core.field.CM31.from_le_bytes bytes = Result.ok result ∧
      result.map absCM31 =
        (do let a ← decodeM31Bytes ((codecModelBytes bytes).take 4)
            let b ← decodeM31Bytes (((codecModelBytes bytes).drop 4).take 4)
            some (⟨(a.val : M31Exact), (b.val : M31Exact)⟩ : CM31Exact)) ∧
      (∀ x, result = some x → CanonCM31 x) := by
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,hs⟩ := codec_list_eight bytes.val h
  have hb : bytes = codecSlice8 b0 b1 b2 b3 b4 b5 b6 b7 := by
    apply Slice.ext
    exact hs
  subst bytes
  simpa [codecModelBytes, codecSlice8, decodeM31Bytes, codec_fixed_four,
    codecWordBytes_array4, codecByte] using
    cm31_from_le_bytes_eight b0 b1 b2 b3 b4 b5 b6 b7

#print axioms codec_fixed_four
#print axioms codecWordBytes_array4
#print axioms cm31_from_le_bytes_exact
end AspisRefine
