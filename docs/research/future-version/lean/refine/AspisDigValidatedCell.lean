import AspisDigRelationRead
import AspisCodecWide

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisR1

def validatedCell (s : Slice U8) : Result aspis_core.field.QM31 := do
  let a ← r1_wire.validated_limb s 0#usize
  let b ← r1_wire.validated_limb s 4#usize
  let c ← r1_wire.validated_limb s 8#usize
  let d ← r1_wire.validated_limb s 12#usize
  .ok ⟨⟨a,b⟩,⟨c,d⟩⟩

theorem validated_cell_native (s : Slice U8) (hs : s.val.length = 32)
    (z : aspis_core.field.wide_exact.WideExact)
    (hz : aspis_core.field.wide_exact.WideExact.from_le_bytes s = .ok (some z)) :
    validatedCell s = .ok z.c0 := by
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,he⟩ := codec_list_thirtytwo s.val hs
  have se : s = codecSlice32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 := by
    apply Slice.ext
    exact he
  subst s
  rw [wide_from_le_bytes_words,wide_from_limbs_words] at hz
  all_goals try (split_ifs at hz <;> simp_all only [_root_.ite_true,_root_.ite_false])
  all_goals try (split_ifs at hz <;> simp_all only [_root_.ite_true,_root_.ite_false])
  all_goals try (split_ifs at hz <;> simp_all only [_root_.ite_true,_root_.ite_false])
  all_goals try (split_ifs at hz <;> simp_all only [_root_.ite_true,_root_.ite_false])
  all_goals try (split_ifs at hz <;> simp_all only [_root_.ite_true,_root_.ite_false])
  all_goals try (split_ifs at hz <;> simp_all only [_root_.ite_true,_root_.ite_false])
  all_goals try (split_ifs at hz <;> simp_all only [_root_.ite_true,_root_.ite_false])
  all_goals try (split_ifs at hz <;> simp_all only [_root_.ite_true,_root_.ite_false])
  all_goals
    have he := Result.ok_injective hz
    cases he
  all_goals
    have hsize : 16 < Usize.size := by
      simp only [Usize.size,Usize.numBits,UScalarTy.Usize_numBits_eq]
      cases System.Platform.numBits_eq <;> simp_all
    have hmod (n : Nat) (hn : n ≤ 15) : n % Usize.size = n := Nat.mod_eq_of_lt (by omega)
    simp [validatedCell,r1_wire.validated_limb,codecSlice32,Slice.index_usize,codecWideWords,lift,Usize.wrapping_add,hmod 1 (by omega),hmod 2 (by omega),hmod 3 (by omega),hmod 5 (by omega),hmod 6 (by omega),hmod 7 (by omega),hmod 9 (by omega),hmod 10 (by omega),hmod 11 (by omega),hmod 13 (by omega),hmod 14 (by omega),hmod 15 (by omega)]

theorem validated_cell_low (s : Slice U8) (x : SemanticCoefficientCodec.LowWide)
    (hx : SemanticCoefficientCodec.decodeLow (codecModelBytes s) = some x) :
    ∃ z, validatedCell s = .ok z ∧ CanonQM31 z ∧
      algebraMap AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact (absQM31 z) = x.val := by
  have hw : FoldedLeafCodec.decodeWide (codecModelBytes s) = some x.val := by
    unfold SemanticCoefficientCodec.decodeLow at hx
    obtain ⟨w,hw,hx⟩ := Option.bind_eq_some_iff.mp hx
    split at hx
    · cases hx
      exact hw
    · cases hx
  obtain ⟨r,hr,er,cr⟩ := wide_from_le_bytes_refines s
  rw [hw] at er
  cases r with
  | none => simp at er
  | some z =>
    have ez : absE z = x.val := Option.some.inj er
    have hl : s.val.length = 32 := by
      have hh := congrArg List.length (FoldedLeafCodec.encodeWide_of_decode _ _ hw)
      simpa only [FoldedLeafCodec.encodeWide_length,codecModelBytes,List.length_map] using hh.symm
    refine ⟨z.c0,validated_cell_native s hl z hr,(cr z rfl).1,?_⟩
    have hi : absQM31 z.c1 = 0 := by
      change (absE z).im = 0
      rw [ez]
      exact x.property
    rw [← ez]
    ext <;> simp [absE,hi]

#print axioms validated_cell_native
#print axioms validated_cell_low
end AspisRefine.Messages
end
