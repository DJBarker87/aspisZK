import I3MLEPolynomial
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase Polynomial
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem list_get_preserves {α : Type} [Inhabited α] (P : α → Prop) (v : List α)
    (hv : ∀ y ∈ v, P y) (i : Nat) (hi : i<v.length) : P v[i]! := by
  rw [getElem!_pos v i hi]
  exact hv _ (List.getElem_mem hi)

theorem lane_cell_polynomial (platform : I1.PlatformWord64)
    (v : alloc.vec.Vec aspis_core.field.QM31) (point : Array aspis_core.field.QM31 10#usize)
    (value : aspis_core.field.QM31)
    (hv : v.length=1024) (hc : ∀ y ∈ v.val, CanonQM31 y)
    (hpoint : ∀ y ∈ point.val, CanonQM31 y)
    (p : Fin 10 → Polynomial QM31Exact) (x : QM31Exact)
    (hp : ∀ i : Fin 10, (p i).eval x=absQM31 point[i.val]!)
    (success : aspis_statement.constraints_v4.multilinear_evaluate_qm31 (alloc.vec.Vec.deref v) point=
      ok (some value)) :
    CanonQM31 value ∧ absQM31 value=(mlePolynomial (fun r => absQM31 v.val[r]!) p).eval x := by
  have hderef : (alloc.vec.Vec.deref v).val=v.val := by
    simp [alloc.vec.Vec.deref,Slice.from,Slice.val,Data.ListN.ListN.from_to_inverse]
  have hsize : Slice.len (alloc.vec.Vec.deref v)=1024#usize := by
    apply UScalar.eq_of_val_eq
    simpa [hderef] using hv
  have hc' : ∀ i, i<(alloc.vec.Vec.deref v).length → CanonQM31 (alloc.vec.Vec.deref v).val[i]! := by
    intro i hi
    have hi' : i<v.val.length := by simpa [hderef] using hi
    simpa only [hderef] using list_get_preserves CanonQM31 v.val hc i hi'
  have hpoint' : ∀ i, i<10 → CanonQM31 point.val[i]! := by
    intro i hi
    apply list_get_preserves CanonQM31 point.val hpoint i
    simpa only [Array.property,show (10#usize).val=10 from rfl] using hi
  have hp' : ∀ i : Fin 10, (p i).eval x=absQM31 point.val[i.val]! := by
    simpa only [Array.getElem!_Nat_eq] using hp
  obtain ⟨out,he,co,po⟩ := multilinear_polynomial platform _ point hsize hc' hpoint' p x hp'
  have hev : out=value := by
    have hs : some out=some value := Result.ok_injective (he.symm.trans success)
    exact Option.some.inj hs
  subst out
  exact ⟨co,by simpa only [hderef] using po⟩

#print axioms list_get_preserves
#print axioms lane_cell_polynomial
end I3
