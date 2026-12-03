import RplOrderedCore

/-! Reindex the pure dependency condition without changing task order. -/
namespace ManySpend.RplOrdered
set_option autoImplicit false

theorem Triangular.reindex {T U Q C A : Type} (target : T → C)
    (address : T → (C → A) → Q) (f : U → T) (xs : List U)
    (ordered : Triangular target address (xs.map f)) :
    Triangular (fun u => target (f u)) (fun u => address (f u)) xs := by
  induction xs with
  | nil => trivial
  | cons u xs ih =>
    refine ⟨?_, ih ordered.2⟩
    intro current original outside
    apply ordered.1 current original
    simpa only [AgreesOutside, List.map_cons, List.map_map, Function.comp_def] using outside

end ManySpend.RplOrdered
#print axioms ManySpend.RplOrdered.Triangular.reindex
