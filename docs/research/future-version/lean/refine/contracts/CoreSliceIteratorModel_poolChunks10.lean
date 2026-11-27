import AspisX2.Funs

/-! Adopted CoreSliceIteratorModel, successful U8 chunks/next projection.
The opaque iterator has a FIXED logical view (remaining bytes, chunk size).
Rust core slice::chunks rejects size zero; next takes min(size,remaining),
advances by that many bytes, and returns None when empty. No success of an
opaque call or Aspis computation is asserted. -/
set_option autoImplicit false
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.CoreSliceIteratorModel.poolChunks10 : Prop :=
  ∃ view : core.slice.iter.Chunks U8 → List U8 × Nat,
    (∀ bytes size iter, 0 < size.val →
      core.slice.Slice.chunks bytes size = .ok iter → view iter = (bytes.val,size.val)) ∧
    (∀ iter answer next, 0 < (view iter).2 →
      core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next iter = .ok (answer,next) →
      (view next).1 = (view iter).1.drop (view iter).2 ∧
      (view next).2 = (view iter).2 ∧
      match answer with
      | none => (view iter).1 = []
      | some part => (view iter).1 ≠ [] ∧ part.val = (view iter).1.take (view iter).2)

#print axioms AspisContracts.CoreSliceIteratorModel.poolChunks10
end AspisX2
