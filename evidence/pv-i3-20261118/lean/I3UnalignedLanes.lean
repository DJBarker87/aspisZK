import I3UnalignedPackCell
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem unaligned_lanes_polynomial (platform : I1.PlatformWord64) {N : Usize}
    (values : Array aspis_core.field.QM31 N) (start group : Usize) (lanes : FourQ)
    (hg : group.val < 24) (hsize : start.val+N.val ≤ 96)
    (cv : ∀ q ∈ values.val, CanonQM31 q) (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ j, j < N.val → (p j).eval x=absQM31 values[j]!)
    (success : core.array.from_fn 4#usize
      (aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 N)
      (group,start,values)=ok lanes) :
    (∀ q ∈ lanes.val, CanonQM31 q) ∧ ∀ slot : Fin 4, absQM31 lanes[slot.val]! =
      (unalignedValuePolynomial p start.val N.val group.val slot.val).eval x := by
  have read := I2.from_fn_indexed 4#usize
    (aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 N)
    (fun slot q => CanonQM31 q ∧ absQM31 q=(unalignedValuePolynomial p start.val N.val group.val slot).eval x)
    (fun c => c=(group,start,values)) (group,start,values) lanes rfl (by
      intro c i q c' hc hi hcall
      subst c
      obtain ⟨hc',cq,eq⟩ := unaligned_pack_cell_polynomial platform values start group i hg hi hsize cv p x ep q c' hcall
      exact ⟨⟨cq,eq⟩,hc'⟩) success
  refine ⟨?_,fun slot => (read slot.val slot.isLt).2⟩
  apply array_all_from_read lanes CanonQM31
  exact fun slot => (read slot.val slot.isLt).1

theorem unaligned_group_polynomial (platform : I1.PlatformWord64) {N : Usize}
    (values : Array aspis_core.field.QM31 N) (start group : Usize) (lanes : FourQ) (out : aspis_core.field.QM31)
    (hg : group.val < 24) (hsize : start.val+N.val ≤ 96)
    (cv : ∀ q ∈ values.val, CanonQM31 q) (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ j, j < N.val → (p j).eval x=absQM31 values[j]!)
    (lanesCall : core.array.from_fn 4#usize
      (aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 N)
      (group,start,values)=ok lanes)
    (packCall : aspis_core.field.qm31_pack_base4 lanes.to_slice=ok out) :
    CanonQM31 out ∧ absQM31 out=(unalignedPackedPolynomial p start.val N.val group.val).eval x := by
  obtain ⟨cl,el⟩ := unaligned_lanes_polynomial platform values start group lanes hg hsize cv p x ep lanesCall
  obtain ⟨co,eo⟩ := qm31_pack_four lanes.to_slice out
    (by simp [Array.to_slice,Slice.from_val,Array.property])
    (by simpa only [Array.to_slice,Slice.from_val] using cl) packCall
  refine ⟨co,?_⟩
  simp only [Array.to_slice,Slice.from_val] at eo
  simp only [Array.getElem!_Nat_eq] at el
  rw [eo]
  unfold unalignedPackedPolynomial
  rw [towerPackPolynomial_eval]
  congr 1
  · exact el 0
  · exact el 1
  · exact el 2
  · exact el 3

#print axioms unaligned_lanes_polynomial
#print axioms unaligned_group_polynomial
end I3
