import AspisMerkleLeafBodyModel

/-! Extracting an exact returning value from the Aeneas total specification.
This is a generic semantic lemma, with no Merkle/source conclusion assumed. -/
set_option autoImplicit false
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std Aeneas.Std.WP Aeneas.Data.Coinductive

unseal Result in
theorem result_of_total {α : Type} (m : Result α) (post : α → Prop)
    (total : WP.spec m post) : ∃ out, m = .ok out ∧ post out := by
  change DWP effectWP m (fun value _ => post value) () at total
  apply DWP.induction (P := fun t _ => ∃ out, t = .ret out ∧ post out) ?_ ?_ total
  · intro value state hpost
    exact ⟨value, rfl, hpost⟩
  · intro effect k state hwp
    cases effect
    exact False.elim hwp

#print axioms result_of_total
end AspisRefine.Merkle
