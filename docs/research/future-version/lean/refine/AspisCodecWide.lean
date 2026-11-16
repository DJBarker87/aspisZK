import AspisCodecWideWords
import R1FoldedLeafCodec

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisR1.RetainedFieldByteCodec
open AspisR1.RetainedExactLimbCodec
open AspisR1.StrictWideByteCodec
open AspisR1.WideExactLimbCodec
open AspisV8R15.ExactTowerBase

/-- On exactly thirty-two bytes, the two implementations test the same eight
words in the same order. No concrete word is normalized. -/
theorem wide_from_le_bytes_halves (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : U8) :
    aspis_core.field.wide_exact.WideExact.from_le_bytes (codecSlice32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31) =
      (do let a ← aspis_core.field.QM31.from_le_bytes (codecSlice16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15)
          match a with
          | none => Result.ok none
          | some a =>
            let b ← aspis_core.field.QM31.from_le_bytes (codecSlice16 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31)
            match b with
            | none => Result.ok none
            | some b => Result.ok (some { c0 := a, c1 := b })) := by
  rw [wide_from_le_bytes_words,wide_from_limbs_words]
  simp only [qm31_from_le_bytes_halves,cm31_from_le_bytes_words,
    aspis_core.field.M31.from_le_bytes,Aeneas.Std.lift]
  simp only [codecArray4,Aeneas.Std.Array.make]
  all_goals first | rfl | (split_ifs <;> simp_all only [bind_ok, _root_.ite_true, _root_.ite_false])
  all_goals first | rfl | (split_ifs <;> simp_all only [bind_ok, _root_.ite_true, _root_.ite_false])
  all_goals first | rfl | (split_ifs <;> simp_all only [bind_ok, _root_.ite_true, _root_.ite_false])
  all_goals first | rfl | (split_ifs <;> simp_all only [bind_ok, _root_.ite_true, _root_.ite_false])
  all_goals first | rfl | (split_ifs <;> simp_all only [bind_ok, _root_.ite_true, _root_.ite_false])
  all_goals first | rfl | (split_ifs <;> simp_all only [bind_ok, _root_.ite_true, _root_.ite_false])
  all_goals first | rfl | (split_ifs <;> simp_all only [bind_ok, _root_.ite_true, _root_.ite_false])
  all_goals first | rfl | (split_ifs <;> simp_all only [bind_ok, _root_.ite_true, _root_.ite_false])
  all_goals rfl

#print axioms wide_from_le_bytes_halves
theorem codec_fixed_thirtytwo (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : AspisR1.RetainedFieldByteCodec.Byte) :
    fixedBytes? 32 [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31] = some ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31] := by
  unfold fixedBytes?
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, _root_.dite_true]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem codec_wide_low (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : AspisR1.RetainedFieldByteCodec.Byte) :
    lowBytes ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31] = ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15] := by
  funext i
  fin_cases i <;> rfl

theorem codec_wide_high (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : AspisR1.RetainedFieldByteCodec.Byte) :
    highBytes ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31] = ![b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31] := by
  funext i
  fin_cases i <;> rfl

/-- Reuse the existing strict wide decoder and its existing tower equivalence. -/
theorem codec_model_wide_thirtytwo (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : U8) :
    AspisR1.FoldedLeafCodec.decodeWide (codecModelBytes (codecSlice32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31)) =
      (do let a ← (decodeQM31Bytes (codecModelBytes (codecSlice16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15))).map qm31ExactLimbEquiv
          let b ← (decodeQM31Bytes (codecModelBytes (codecSlice16 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31))).map qm31ExactLimbEquiv
          some (⟨a,b⟩ : AspisWideTower.WideExact)) := by
  simp only [AspisR1.FoldedLeafCodec.decodeWide, codecModelBytes, codecSlice32,codecSlice16,
    Slice.from_val,List.map_cons,List.map_nil,codec_fixed_thirtytwo,
    decodeQM31Bytes,codec_fixed_sixteen,Option.bind_some,decodeWideLE,
    codec_wide_low,codec_wide_high]
  simp only [Bind.bind, Option.map_bind, Option.bind_map, Function.comp_def,Option.map_some]
  rfl

/-- The emitted wide reader returns with the same optional model value and
canonical limbs on every thirty-two-byte input. -/
theorem wide_from_le_bytes_thirtytwo (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : U8) :
    ∃ result : Option aspis_core.field.wide_exact.WideExact,
      aspis_core.field.wide_exact.WideExact.from_le_bytes (codecSlice32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31) = Result.ok result ∧
      result.map absE = AspisR1.FoldedLeafCodec.decodeWide (codecModelBytes (codecSlice32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31)) ∧
      (∀ x, result = some x → CanonE x) := by
  obtain ⟨a,ha,hea,hca⟩ := qm31_from_le_bytes_sixteen b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
  obtain ⟨b,hb,heb,hcb⟩ := qm31_from_le_bytes_sixteen b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
  let result := (do let a ← a; let b ← b; some ({ c0 := a, c1 := b } : aspis_core.field.wide_exact.WideExact))
  refine ⟨result, ?_, ?_, ?_⟩
  · rw [wide_from_le_bytes_halves,ha]
    cases a <;> cases b <;> simp [hb,result]
  · rw [codec_model_wide_thirtytwo, ← hea, ← heb]
    cases a <;> cases b <;> rfl
  · intro x hx
    cases a with
    | none => simp [result] at hx
    | some a =>
      cases b with
      | none => simp [result] at hx
      | some b =>
        have he : ({ c0 := a, c1 := b } : aspis_core.field.wide_exact.WideExact) = x := by
          simpa [result] using hx
        subst x
        exact ⟨hca a rfl,hcb b rfl⟩

theorem codec_list_thirtytwo {α : Type} (l : List α) (h : l.length = 32) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31, l = [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31] := by
  have h0 : (l.take 16).length = 16 := by simp [h]
  have h1 : (l.drop 16).length = 16 := by simp [h]
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,hs0⟩ := codec_list_sixteen (l.take 16) h0
  obtain ⟨b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,hs1⟩ := codec_list_sixteen (l.drop 16) h1
  refine ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31, ?_⟩
  rw [← List.take_append_drop 16 l, hs0, hs1]
  rfl

/-- Exact-width wide decoder refinement. The length condition is a caller obligation. -/
theorem wide_from_le_bytes_exact (bytes : Slice U8) (h : bytes.val.length = 32) :
    ∃ result : Option aspis_core.field.wide_exact.WideExact,
      aspis_core.field.wide_exact.WideExact.from_le_bytes bytes = Result.ok result ∧
      result.map absE = AspisR1.FoldedLeafCodec.decodeWide (codecModelBytes bytes) ∧
      (∀ x, result = some x → CanonE x) := by
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,hs⟩ := codec_list_thirtytwo bytes.val h
  have hb : bytes = codecSlice32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 := by
    apply Slice.ext
    exact hs
  subst bytes
  exact wide_from_le_bytes_thirtytwo b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31

/-- Whole-domain wide refinement: every non-32 length is a clean rejection. -/
theorem wide_from_le_bytes_refines (bytes : Slice U8) :
    ∃ result : Option aspis_core.field.wide_exact.WideExact,
      aspis_core.field.wide_exact.WideExact.from_le_bytes bytes = Result.ok result ∧
      result.map absE = AspisR1.FoldedLeafCodec.decodeWide (codecModelBytes bytes) ∧
      (∀ x, result = some x → CanonE x) := by
  by_cases h : bytes.val.length = 32
  · exact wide_from_le_bytes_exact bytes h
  · refine ⟨none, wide_from_le_bytes_wrong_length bytes h, ?_, by simp⟩
    simp [AspisR1.FoldedLeafCodec.decodeWide, fixedBytes?,codecModelBytes,h]

theorem wide_from_le_bytes_accepts_iff (bytes : Slice U8) :
    (∃ x, aspis_core.field.wide_exact.WideExact.from_le_bytes bytes = Result.ok (some x) ∧ CanonE x) ↔
      ∃ x, AspisR1.FoldedLeafCodec.decodeWide (codecModelBytes bytes) = some x := by
  obtain ⟨result, hr, he, hc⟩ := wide_from_le_bytes_refines bytes
  have hp := congrArg Option.isSome he
  simp only [Option.isSome_map] at hp
  rw [hr]
  cases result <;> cases hm : AspisR1.FoldedLeafCodec.decodeWide (codecModelBytes bytes) <;> simp_all

#print axioms codec_fixed_thirtytwo
#print axioms codec_wide_low
#print axioms codec_wide_high
#print axioms codec_model_wide_thirtytwo
#print axioms wide_from_le_bytes_thirtytwo
#print axioms codec_list_thirtytwo
#print axioms wide_from_le_bytes_exact
#print axioms wide_from_le_bytes_refines
#print axioms wide_from_le_bytes_accepts_iff
end AspisRefine
