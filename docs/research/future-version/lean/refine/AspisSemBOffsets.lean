import AspisSemBWindow
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1

/-- Small tensor-table additions are exact on both supported machine widths. -/
theorem semB_add_table (a b : Usize) (h : a.val+b.val≤65536) :
    (Usize.wrapping_add a b).val=a.val+b.val := by
  have hw : 65536 < UScalar.size UScalarTy.Usize := by
    rw [UScalar.size_def]
    change 65536 < 2^System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  rw [Usize.wrapping_add_val_eq]
  exact Nat.mod_eq_of_lt (by omega)

/-- S1 verifier:21558,21569,21587,21593. The endpoint's side/slot bound is
exactly the generated-call precondition from the S1 row. Every u8 local is
covered, including the table sentinel; no successful table lookup is assumed. -/
theorem semB_endpoint_offsets (side : Usize) (slot groupLocal patternLocal : U8)
    (hs : side.val≤2) (ht : slot.val≤1) :
    (Usize.wrapping_add side (core.convert.num.FromUsizeU8.from slot)).val=side.val+slot.val ∧
    (Usize.wrapping_add 30#usize (core.convert.num.FromUsizeU8.from groupLocal)).val=30+groupLocal.val ∧
    (Usize.wrapping_add 60#usize (core.convert.num.FromUsizeU8.from patternLocal)).val=60+patternLocal.val := by
  have hg : groupLocal.val≤255 := U8.le_max groupLocal
  have hp : patternLocal.val≤255 := U8.le_max patternLocal
  constructor
  · simpa only [core.convert.num.FromUsizeU8.from_val_eq] using
      semB_add_table side (core.convert.num.FromUsizeU8.from slot) (by
        rw [core.convert.num.FromUsizeU8.from_val_eq]; omega)
  · constructor
    · simpa only [core.convert.num.FromUsizeU8.from_val_eq,
        show (30#usize).val=30 from by scalar_tac] using
        semB_add_table 30#usize (core.convert.num.FromUsizeU8.from groupLocal) (by
          rw [core.convert.num.FromUsizeU8.from_val_eq]; scalar_tac)
    · simpa only [core.convert.num.FromUsizeU8.from_val_eq,
        show (60#usize).val=60 from by scalar_tac] using
        semB_add_table 60#usize (core.convert.num.FromUsizeU8.from patternLocal) (by
          rw [core.convert.num.FromUsizeU8.from_val_eq]; scalar_tac)

/-- S1 verifier:17073,17094,17475, without assumptions about selector values. -/
theorem semB_public_offsets (level carryIndex : Usize)
    (hl : level.val<20) (hc : carryIndex.val≤19) :
    (Usize.wrapping_add 34#usize level).val=34+level.val ∧
    (Usize.wrapping_add level 1#usize).val=level.val+1 ∧
    (Usize.wrapping_add 33#usize carryIndex).val=33+carryIndex.val := by
  exact ⟨by simpa only [show (34#usize).val=34 from by scalar_tac] using
      semB_add 34#usize level (by scalar_tac),
    by simpa only [show (1#usize).val=1 from by scalar_tac] using
      semB_add level 1#usize (by scalar_tac),
    by simpa only [show (33#usize).val=33 from by scalar_tac] using
      semB_add 33#usize carryIndex (by scalar_tac)⟩

/-- No masked shift on the append-level domain (S1 verifier:16932). -/
theorem semB_u64_shift (index : U64) (amount : U32) (h : amount.val<64) :
    (U64.wrapping_shr index amount).val=index.val >>> amount.val := by
  change (index.bv.ushiftRight (amount.val%64)).toNat=_
  rw [Nat.mod_eq_of_lt h]
  change (index.bv >>> amount.val).toNat=_
  rw [BitVec.toNat_ushiftRight,UScalar.bv_toNat]

#print axioms semB_add_table
#print axioms semB_endpoint_offsets
#print axioms semB_public_offsets
#print axioms semB_u64_shift
end AspisRefine.Semantic
