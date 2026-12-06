import I3UnalignedPackModel
import I3ArrayIndexPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem unaligned_pack_cell_polynomial (platform : I1.PlatformWord64) {N : Usize}
    (values : Array aspis_core.field.QM31 N) (start group slot : Usize)
    (hg : group.val < 24) (hs : slot.val < 4) (hsize : start.val+N.val ≤ 96)
    (cv : ∀ q ∈ values.val, CanonQM31 q) (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ j, j < N.val → (p j).eval x=absQM31 values[j]!)
    (out : aspis_core.field.QM31)
    (capture : aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure N)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
      (group,start,values) slot=ok (out,capture)) :
    capture=(group,start,values) ∧ CanonQM31 out ∧
      absQM31 out=(unalignedValuePolynomial p start.val N.val group.val slot.val).eval x := by
  let source := Usize.wrapping_add (Usize.wrapping_mul 4#usize group) slot
  let stop := Usize.wrapping_add start N
  have esource : source.val=4*group.val+slot.val := by
    have em : (Usize.wrapping_mul 4#usize group).val=4*group.val := by
      simpa only [show (4#usize).val=4 from rfl] using I2.wrap_mul_small platform 4#usize group (by simp; omega)
    rw [I2.wrap_add_small platform _ slot (by rw [em]; omega),em]
  have estop : stop.val=start.val+N.val := I2.wrap_add_small platform start N (by omega)
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut at success
  simp only [uncurry_apply_pair,lift,bind_ok] at success
  change (if source ≥ start then
    (if source < stop then (do
      let q ← Array.index_usize values (Usize.wrapping_sub source start)
      ok (q,(group,start,values))) else ok (aspis_core.field.QM31.ZERO,(group,start,values)))
    else ok (aspis_core.field.QM31.ZERO,(group,start,values)))=ok (out,capture) at success
  by_cases hlo : source ≥ start
  · simp only [hlo,ite_true] at success
    by_cases hhi : source < stop
    · simp only [hhi,ite_true] at success
      obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
      cases Result.ok_injective success
      have hlov : start.val ≤ source.val := hlo
      have hhiv : source.val < stop.val := hhi
      have eidx : (Usize.wrapping_sub source start).val=4*group.val+slot.val-start.val := by
        rw [I2.wrap_sub_small platform source start hlov,esource]
      obtain ⟨cq,eq⟩ := array_index_polynomial values cv p x ep _ (by rw [eidx]; rw [esource] at hlov hhiv; rw [estop] at hhiv; omega) out hq
      refine ⟨rfl,cq,?_⟩
      rw [eq,eidx]
      unfold unalignedValuePolynomial
      rw [if_pos (by rw [esource] at hlov hhiv; rw [estop] at hhiv; exact ⟨hlov,hhiv⟩)]
    · simp only [hhi,ite_false] at success
      cases Result.ok_injective success
      refine ⟨rfl,qm31_zero_canon,?_⟩
      have hhiv : ¬source.val < stop.val := hhi
      rw [esource,estop] at hhiv
      simp [unalignedValuePolynomial,hhiv,absQM31_zero]
  · simp only [hlo,ite_false] at success
    cases Result.ok_injective success
    refine ⟨rfl,qm31_zero_canon,?_⟩
    have hlov : ¬start.val ≤ source.val := hlo
    rw [esource] at hlov
    simp [unalignedValuePolynomial,hlov,absQM31_zero]

#print axioms unaligned_pack_cell_polynomial
end I3
