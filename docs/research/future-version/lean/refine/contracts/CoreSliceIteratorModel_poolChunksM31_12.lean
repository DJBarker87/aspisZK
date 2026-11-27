import AspisX2.Funs

/-! CoreSliceIteratorModel, field-word Chunks projection. The adopted row
says these items behave as pinned Rust core. Positive chunk sizes construct
an iterator; next is total on its positive-size logical states. This is a
contract proposition, not a proof or an Aspis success assumption. -/
set_option autoImplicit false
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.CoreSliceIteratorModel.poolChunksM31_12 : Prop :=
  ∃ view : core.slice.iter.Chunks aspis_core.field.M31 → List aspis_core.field.M31 × Nat,
    (∀ bytes size, 0 < size.val → ∃ iter,
      core.slice.Slice.chunks bytes size = .ok iter ∧ view iter = (bytes.val,size.val)) ∧
    (∀ iter, 0 < (view iter).2 → ∃ answer next,
      core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next iter = .ok (answer,next) ∧
      (view next).1 = (view iter).1.drop (view iter).2 ∧
      (view next).2 = (view iter).2 ∧
      match answer with
      | none => (view iter).1 = []
      | some part => (view iter).1 ≠ [] ∧ part.val = (view iter).1.take (view iter).2)

#print axioms AspisContracts.CoreSliceIteratorModel.poolChunksM31_12
end AspisX2
