import I3StdInternalMaps
import I3DotSevenReadback
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem array_all_from_read {T : Type} [Inhabited T] {n : Usize} (a : Array T n)
    (pred : T → Prop) (h : ∀ i : Fin n.val, pred a[i.val]!) : ∀ v ∈ a.val, pred v := by
  intro v hv
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp hv
  have hn : a.val.length=n.val := a.property
  have hit : i < n.val := by omega
  have er : a[i]! = v := by
    simpa only [Array.getElem!_Nat_eq,getElem!_pos a.val i hi] using ei
  simpa only [er] using h ⟨i,hit⟩

theorem internal_table_canonical : ∀ q ∈ aspis_statement.poseidon2.INTERNAL.val, CanonM31 q := by
  simp [aspis_statement.poseidon2.INTERNAL,Array.make_val,CanonM31,P]

theorem internal_table_cell_canonical (k : Fin 7) (parity : Nat) (hp : parity ≤ 1) :
    CanonM31 aspis_statement.poseidon2.INTERNAL[2*k.val+parity]! := by
  have hk := k.isLt
  have hi : 2*k.val+parity < aspis_statement.poseidon2.INTERNAL.val.length := by
    simp only [Array.property,show (14#usize).val=14 from rfl]
    omega
  simpa only [Array.getElem!_Nat_eq] using list_get_preserves CanonM31 _ internal_table_canonical (2*k.val+parity) hi

#print axioms array_all_from_read
#print axioms internal_table_canonical
#print axioms internal_table_cell_canonical
end I3
