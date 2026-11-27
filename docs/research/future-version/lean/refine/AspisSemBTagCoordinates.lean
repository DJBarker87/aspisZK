import AspisSemBEndpointAddress
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_copy_terminal
attribute [local irreducible] semBNativeLink semBNativeEndpoint semBEndpointGroup semBGroupKey

theorem semB_cast_u8_usize (x : U8) : UScalar.cast .Usize x=core.convert.num.FromUsizeU8.from x := by
  apply UScalar.val_eq_imp
  rw [UScalar.cast_val_eq,core.convert.num.FromUsizeU8.from_val_eq]
  exact Nat.mod_eq_of_lt (by have := U8.le_max x; scalar_tac)

theorem semB_cast_u16_usize (x : U16) : UScalar.cast .Usize x=core.convert.num.FromUsizeU16.from x := by
  apply UScalar.val_eq_imp
  rw [UScalar.cast_val_eq,core.convert.num.FromUsizeU16.from_val_eq]
  exact Nat.mod_eq_of_lt (by have := U16.le_max x; scalar_tac)

def semBTagGroup (i : Fin 136) (side : Bool) : Usize :=
  if side then Usize.wrapping_add 2#usize (UScalar.cast .Usize (semBNativeLink i).consumer.slot)
  else UScalar.cast .Usize (semBNativeLink i).producer.slot

def semBTagLocal (i : Fin 136) (side : Bool) : Usize :=
  UScalar.cast .Usize (semBNativeEndpoint i side).row &&& 15#usize

def semBTagCoord (i : Fin 136) (side : Bool) : Usize :=
  Usize.ofNat (semBEndpointGroup i side).val (by have := (semBEndpointGroup i side).isLt; scalar_tac)

/-- The exact table reads used by the offset counter, using casts rather than
From at the same bounded registry endpoints. -/
theorem semB_tag_coordinate_reads :
    ∃ groups, COPY_GROUP_LOCAL_COORDINATES=.ok groups ∧
      ∀ (i : Fin 136) (side : Bool),
      let g := (semBGroupKey (semBEndpointGroup i side)).1
      Array.index_usize groups (semBTagGroup i side)=.ok (arrayAt groups g) ∧
      Array.index_usize (arrayAt groups g) (semBTagLocal i side)=.ok (semBIndexByte (semBEndpointGroup i side).val) ∧
      UScalar.cast .Usize (semBIndexByte (semBEndpointGroup i side).val)=semBTagCoord i side := by
  obtain ⟨groups,patterns,hg,hp,ecg,ecp⟩ := SemBFact_copy_coordinate_tables
  refine ⟨groups,hg,?_⟩
  intro i side
  dsimp only
  let g := (semBGroupKey (semBEndpointGroup i side)).1
  let l := (semBGroupKey (semBEndpointGroup i side)).2
  have ea := semB_endpoint_address i side
  have ez (x : Usize) : Usize.wrapping_add 0#usize x=x := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_add_val_eq]
    simp only [show (0#usize).val=0 from by scalar_tac,Nat.zero_add]
    exact Nat.mod_eq_of_lt (by
      rw [UScalar.size_def,←UScalar.bv_toNat]
      exact x.bv.isLt)
  have eg : (semBTagGroup i side).val=g.val := by
    cases side
    · simpa only [semBTagGroup,semBSide,semBNativeEndpoint,Bool.false_eq_true,ite_false,semB_cast_u8_usize,ez] using ea.1
    · simpa only [semBTagGroup,semBSide,semBNativeEndpoint,ite_true,semB_cast_u8_usize] using ea.1
  have el : (semBTagLocal i side).val=l.val := by
    simpa only [semBTagLocal,semB_cast_u16_usize] using ea.2.1
  refine ⟨?_,?_,?_⟩
  · convert array_index_at groups (semBTagGroup i side) (by rw [eg]; have := g.isLt; scalar_tac) using 1
    congr 2
    exact Fin.ext eg.symm
  · convert array_index_at (arrayAt groups g) (semBTagLocal i side) (by rw [el]; have := l.isLt; scalar_tac) using 1
    rw [show (⟨(semBTagLocal i side).val,by rw [el]; have := l.isLt; scalar_tac⟩ : Fin (16#usize).val)=l from Fin.ext el]
    exact congrArg Result.ok (ecg i side).symm
  · apply UScalar.val_eq_imp
    rw [UScalar.cast_val_eq]
    change ((semBEndpointGroup i side).val%256)%(2^UScalarTy.Usize.numBits)=(semBEndpointGroup i side).val
    rw [Nat.mod_eq_of_lt (show (semBEndpointGroup i side).val<256 from by have := (semBEndpointGroup i side).isLt; omega)]
    exact Nat.mod_eq_of_lt (by have := (semBEndpointGroup i side).isLt; scalar_tac)

#check semB_cast_u8_usize
#print axioms semB_cast_u8_usize
#check semB_cast_u16_usize
#print axioms semB_cast_u16_usize
#check semB_tag_coordinate_reads
#print axioms semB_tag_coordinate_reads
end AspisRefine.Semantic
