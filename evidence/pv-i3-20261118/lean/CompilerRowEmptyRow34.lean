import I3EmptyRootEquality
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

/-- DRAFT ROW, NOT ADOPTED, for the owner (23 November 2026).  The one remaining call site of the generic row
`StdArrayMapPointwise19` in the I3 chain is `aspis_statement::pool_v1::pair_forest_semantic_terminal::empty_root`
(crates/aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs:193-195):
`constants::POOL_V1_PAIR_EMPTY_ROOTS_V1[level].map(M31)` on a `[u32; 8]` with the tuple-struct constructor `M31`
(emitted `aspis_core.field.M31.constructor`).  Projection form: a returned `Array::map` of that callback is the identity
on every index (the callback is `M31`, a transparent one-field wrapper, and `Array::map` applies it to each element in
order).  It is the instance of the generic row at this one callback and this one width. -/
def StdArrayMapEmptyRoot34 : Prop :=
  ∀ (a output : Array U32 8#usize),
    core.array.Array.map P.Insts.CoreOpsFunctionFnMutTupleU32M31 a aspis_core.field.M31.constructor = ok output →
    ∀ i : Fin 8, output[i.val]! = a[i.val]!

/-- The draft row is an instance of the generic row, so it adds no strength beyond it. -/
theorem empty_root_row_of_generic34 (row : StdArrayMapPointwise19) : StdArrayMapEmptyRoot34 := by
  intro a output h i
  have e := row _ a aspis_core.field.M31.constructor aspis_core.field.M31.constructor (by intro x; rfl) output h i
  exact (Result.ok_injective e).symm

/-- `empty_root_readback` from the specific row alone (the only consumer of the generic row in that lemma). -/
theorem empty_root_readback_specific34 (row : StdArrayMapEmptyRoot34) (level : Usize)
    (output : Array aspis_core.field.M31 8#usize)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root level=ok output) :
    (∀ q ∈ output.val, CanonM31 q) ∧ ∀ i : Fin 8, output[i.val]! =(publicEmptyTable[level.val]!)[i.val]! := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root at success
  obtain ⟨raw,hraw,success⟩ := I1.bind_returns _ _ _ success
  have cr := I1.array_index_preserves (fun r => ∀ q ∈ r.val, CanonM31 q)
    publicEmptyTable public_empty_words_canonical level raw hraw
  have er := I2.index_read publicEmptyTable level raw hraw
  have mapped : ∀ i : Fin 8, output[i.val]! =raw[i.val]! := fun i => row raw output success i
  refine ⟨array_all_from_read output CanonM31 (fun i => ?_),?_⟩
  · rw [mapped i]
    simpa only [Array.getElem!_Nat_eq] using list_get_preserves CanonM31 _ cr i.val (by rw [raw.property]; exact i.isLt)
  · intro i
    rw [mapped i,er]

#print axioms empty_root_row_of_generic34
#print axioms empty_root_readback_specific34
end I3
