import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic

namespace V1Close

theorem member_dependent_image {I : Type} [Fintype I] {P : I → Type}
    [∀ i, Fintype (P i)] {Z : Type} [DecidableEq Z]
    (f : ∀ i, P i → Z) (i : I) (p : P i) :
    f i p ∈ (Finset.univ : Finset I).biUnion (fun j => (Finset.univ : Finset (P j)).image (f j)) :=
  Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩

#print axioms member_dependent_image
end V1Close
