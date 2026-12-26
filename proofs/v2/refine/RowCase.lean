import BranchBind
namespace V2.Refine
theorem erase_dite {α : Type} (p : Prop) [Decidable p] (a : p → Plan α) (b : ¬p → Plan α) :
    (dite p a b).erase = dite p (fun h => (a h).erase) (fun h => (b h).erase) := by
  split <;> rfl
#print axioms erase_dite
end V2.Refine
