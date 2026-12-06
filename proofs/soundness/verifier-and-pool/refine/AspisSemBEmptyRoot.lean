import AspisSemBLeftDigest
import contracts.CoreArraySliceOps_arrayMap
import R0P.EmptyRoots
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- The emitted constructor map is the identity on the underlying words. -/
theorem semB_m31_map (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    {n : Usize} (a : Array U32 n) :
    core.array.Array.map P.Insts.CoreOpsFunctionFnMutTupleU32M31 a
      aspis_core.field.M31.constructor = .ok a := by
  have rhs : ∀ xs : List U32, AspisContracts.CoreArraySliceOps.mapList
      P.Insts.CoreOpsFunctionFnMutTupleU32M31 xs aspis_core.field.M31.constructor =
      .ok (xs,aspis_core.field.M31.constructor) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp [AspisContracts.CoreArraySliceOps.mapList,
        P.Insts.CoreOpsFunctionFnMutTupleU32M31,
        P.Insts.CoreOpsFunctionFnMutTupleU32M31.call_mut,
        aspis_core.field.M31.constructor,bind_tc_eq] at *
      rw [ih]
      simp only [bind_ok]
      rfl
  have hm := contract P.Insts.CoreOpsFunctionFnMutTupleU32M31 a aspis_core.field.M31.constructor
  rw [rhs] at hm
  simp only [uncurry,bind_ok] at hm
  cases he : core.array.Array.map P.Insts.CoreOpsFunctionFnMutTupleU32M31 a
      aspis_core.field.M31.constructor with
  | ret b =>
    simp [he,bind_tc_eq] at hm
    congr 1
    exact Aeneas.Std.Array.ext _ _ hm
  | vis e k => simp [he] at hm
  | div => simp [he] at hm

/-- Each frozen literal is canonical and agrees with the unchanged model table.
Only finite table lookup is reduced; no hash/field recurrence is evaluated. -/
theorem semB_empty_table (level : Fin 21) (j : Fin 8) :
    let a := arrayAt constants.POOL_V1_PAIR_EMPTY_ROOTS_V1
      ⟨level.val,by have := level.isLt; scalar_tac⟩
    CanonM31 (arrayAt a ⟨j.val,by have := j.isLt; scalar_tac⟩) ∧
    (arrayAt a ⟨j.val,by have := j.isLt; scalar_tac⟩).val=R0P.emptyRootsNat level j := by
  fin_cases level <;> fin_cases j <;>
    constructor <;> (try unfold CanonM31) <;> decide +kernel

/-- The native map/lookup, including the complementary out-of-bounds domain. -/
theorem SemBFact_empty_root (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (level : Usize) :
    if h : level.val<21 then
      ∃ out, empty_root level=.ok out ∧ (∀ j, CanonM31 (arrayAt out j)) ∧
        (∀ j : Fin 8, (arrayAt out ⟨j.val,by have := j.isLt; scalar_tac⟩).val=
          R0P.emptyRootsNat ⟨level.val,h⟩ j)
    else empty_root level=.fail .arrayOutOfBounds := by
  split_ifs with h
  · let a := arrayAt constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 ⟨level.val,by scalar_tac⟩
    refine ⟨a,?_,?_,?_⟩
    · simp only [empty_root,array_index_at constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 level (by scalar_tac),bind_ok]
      exact semB_m31_map contract a
    · intro j
      exact (semB_empty_table ⟨level.val,h⟩ ⟨j.val,by have := j.isLt; scalar_tac⟩).1
    · intro j
      exact (semB_empty_table ⟨level.val,h⟩ j).2
  · have hx : Array.index_usize constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 level =
        .fail .arrayOutOfBounds := by
      simp only [Array.index_usize,Array.getElem?_Usize_eq]
      rw [List.getElem?_eq_none (by simpa [constants.POOL_V1_PAIR_EMPTY_ROOTS_V1] using Nat.le_of_not_gt h)]
    simp only [empty_root,hx,bind_tc_eq,bind_fail]

#check semB_m31_map
#check semB_empty_table
#check SemBFact_empty_root
#print axioms semB_m31_map
#print axioms semB_empty_table
#print axioms SemBFact_empty_root
end AspisRefine.Semantic
