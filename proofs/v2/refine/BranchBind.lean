import Branches
namespace V2.Refine
open Aeneas Aeneas.Std
theorem branch_bind {α β : Type} (p : Prop) [Decidable p] (a b : Result α) (f : α → Result β) :
    Aeneas.Std.bind (if p then a else b) f =
    if p then Aeneas.Std.bind a f else Aeneas.Std.bind b f := by split <;> rfl
#print axioms branch_bind
end V2.Refine
