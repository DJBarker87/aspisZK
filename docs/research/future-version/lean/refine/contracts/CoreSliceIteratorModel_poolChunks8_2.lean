import contracts.CoreSliceIteratorModel_poolChunksM31_12

/-! Propositions about the opaque field-word iterator only. Both totality
forms are unadopted. Projection and totality are separate conjuncts. -/
set_option autoImplicit false
namespace AspisX2
open Aeneas Aeneas.Std

abbrev _root_.AspisContracts.CoreSliceIteratorModel.FieldView2 := core.slice.iter.Chunks aspis_core.field.M31 → List aspis_core.field.M31 × Nat

open AspisContracts.CoreSliceIteratorModel

def _root_.AspisContracts.CoreSliceIteratorModel.FieldProjection2 (view : FieldView2) : Prop :=
  (∀ bytes size iter, 0 < size.val →
    core.slice.Slice.chunks bytes size = .ok iter → view iter = (bytes.val,size.val)) ∧
  (∀ iter answer next, 0 < (view iter).2 →
    core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next iter = .ok (answer,next) →
    (view next).1 = (view iter).1.drop (view iter).2 ∧
    (view next).2 = (view iter).2 ∧
    match answer with
    | none => (view iter).1 = []
    | some part => (view iter).1 ≠ [] ∧ part.val = (view iter).1.take (view iter).2)

/-- Only RATE=8 and canonical field slices below the hash's length bound.
Next totality is restricted by the same view conditions; it is not asserted
on arbitrary positive-size iterators. -/
def _root_.AspisContracts.CoreSliceIteratorModel.FieldTotal8_2 (view : FieldView2) : Prop :=
  (∀ bytes : Slice aspis_core.field.M31,
    bytes.val ≠ [] → bytes.val.length < 2147483647 →
    (∀ x ∈ bytes.val, x.val < 2147483647) →
    ∃ iter, core.slice.Slice.chunks bytes (8#usize) = .ok iter) ∧
  (∀ iter, (view iter).2 = 8 → (view iter).1.length < 2147483647 →
    (∀ x ∈ (view iter).1, x.val < 2147483647) →
    ∃ answer next,
      core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next iter = .ok (answer,next))

/-- A weaker unadopted proposition sufficient for hash success. -/
def _root_.AspisContracts.CoreSliceIteratorModel.poolChunks8_2 : Prop := ∃ view, FieldProjection2 view ∧ FieldTotal8_2 view

theorem _root_.AspisContracts.CoreSliceIteratorModel.full_implies_eight2 (h : poolChunksM31_12) : poolChunks8_2 := by
  obtain ⟨view,hchunks,hnext⟩ := h
  refine ⟨view,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro bytes size iter hp he
    obtain ⟨other,ho,hv⟩ := hchunks bytes size hp
    have hi : other = iter := by rw [he] at ho; exact Result.ok.inj ho.symm
    simpa only [hi] using hv
  · intro iter answer next hp he
    obtain ⟨a,n,hn,hv⟩ := hnext iter hp
    have heq : (a,n) = (answer,next) := by rw [he] at hn; exact Result.ok.inj hn.symm
    cases heq
    exact hv
  · intro bytes _ _ _
    obtain ⟨iter,he,_⟩ := hchunks bytes 8#usize (by scalar_tac)
    exact ⟨iter,he⟩
  · intro iter hs _ _
    obtain ⟨answer,next,he,_⟩ := hnext iter (by omega)
    exact ⟨answer,next,he⟩

#print axioms FieldProjection2
#print axioms FieldTotal8_2
#print axioms poolChunks8_2
#print axioms full_implies_eight2
end AspisX2
