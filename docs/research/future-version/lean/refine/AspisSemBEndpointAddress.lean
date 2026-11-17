import AspisSemBCopyTables
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_copy_terminal
attribute [local irreducible] semBNativeLink semBEndpointGroup semBEndpointPattern semBGroupKey semBPatternKey

def semBSide (side : Bool) : Usize := if side then 2#usize else 0#usize

def semBEndpointHigh (i : Fin 136) (side : Bool) : Fin 64 :=
  ⟨(semBNativeEndpoint i side).row.val/16,by
    have h := semB_copy_link_bounds i
    cases side <;> simp only [semBNativeEndpoint,Bool.false_eq_true,ite_false,ite_true] <;> omega⟩

/-- All endpoint addresses are width-generic, with no wrapping or masked shift. -/
theorem semB_endpoint_address (i : Fin 136) (side : Bool) :
    let e := semBNativeEndpoint i side
    let group := Usize.wrapping_add (semBSide side) (core.convert.num.FromUsizeU8.from e.slot)
    let row := core.convert.num.FromUsizeU16.from e.row
    group.val=(semBGroupKey (semBEndpointGroup i side)).1.val ∧
    (row &&& 15#usize).val=(semBGroupKey (semBEndpointGroup i side)).2.val ∧
    (Usize.wrapping_shr row 4#u32).val=(semBEndpointHigh i side).val ∧
    (core.convert.num.FromUsizeU8.from e.pattern).val=(semBPatternKey (semBEndpointPattern i side)).2.1.val ∧
    (semBGroupKey (semBEndpointGroup i side)).1=(semBPatternKey (semBEndpointPattern i side)).1 ∧
    (semBGroupKey (semBEndpointGroup i side)).2=(semBPatternKey (semBEndpointPattern i side)).2.2 := by
  dsimp only
  have hb := semB_copy_link_bounds i
  have bs : (semBNativeEndpoint i side).slot.val≤1 := by
    cases side <;> simp only [semBNativeEndpoint,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have es : (semBSide side).val=(if side then 2 else 0) := by cases side <;> simp [semBSide]
  have eg := semB_endpoint_group_key i side
  have ep := semB_endpoint_pattern_key i side
  have er : (core.convert.num.FromUsizeU16.from (semBNativeEndpoint i side).row).val=(semBNativeEndpoint i side).row.val := by
    rw [core.convert.num.FromUsizeU16.from_val_eq]
  refine ⟨?_,?_,?_,?_,Fin.ext (eg.1.trans ep.1.symm),Fin.ext (eg.2.trans ep.2.2.symm)⟩
  · rw [(semB_endpoint_offsets (semBSide side) (semBNativeEndpoint i side).slot 0#u8 0#u8 (by rw [es]; split <;> omega) bs).1,es,eg.1]
  · rw [UScalar.val_and,er,show (15#usize).val=15 from by scalar_tac,eg.2]
    exact Nat.and_two_pow_sub_one_eq_mod _ 4
  · change ((core.convert.num.FromUsizeU16.from (semBNativeEndpoint i side).row).bv.ushiftRight (4%UScalarTy.Usize.numBits)).toNat=_
    have hw : 4%UScalarTy.Usize.numBits=4 := by
      change 4%System.Platform.numBits=4
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
    rw [hw]
    change ((core.convert.num.FromUsizeU16.from (semBNativeEndpoint i side).row).bv >>> 4).toNat=_
    rw [BitVec.toNat_ushiftRight,UScalar.bv_toNat,er]
    rw [Nat.shiftRight_eq_div_pow]
    rfl
  · rw [core.convert.num.FromUsizeU8.from_val_eq,ep.2.1]

#check semB_endpoint_address
#print axioms semB_endpoint_address
end AspisRefine.Semantic
