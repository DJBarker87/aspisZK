import AspisWeightsFactoredLibra
import AspisWeightsLibraAt

set_option autoImplicit false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisWideTower AspisRefine.Relation
open scoped BigOperators
noncomputable section

/-- Source powers, both factored sides and libra_at, with all arithmetic and
four-term dot obligations discharged internally. -/
theorem weights_libra_component_refines
    (a0 a1 : aspis_core.field.wide_exact.WideExact) (h0 : CanonE a0) (h1 : CanonE a1)
    (extra : Array aspis_core.field.QM31 2#usize) (hx : ∀ j, CanonQM31 (arrayAt extra j))
    (eq : Array aspis_core.field.QM31 64#usize) (he : ∀ j, CanonQM31 (arrayAt eq j)) :
    ∃ z, (do
        let p0 ← weights.powers 4#usize a0
        let p1 ← weights.powers 4#usize a1
        let w ← weights.factored_s2_libra_weights p0 p1 extra
        weights.libra_at w eq) = .ok (.Ok z) ∧ CanonE z ∧
      absE z = ∑ j : Fin 4,
        algebraMap QM31Exact WideExact (absQM31 (arrayAt eq ⟨j.val,by scalar_tac⟩)) *
        AspisWeightsLibra.factored (absE a0) (absE a1)
          (algebraMap QM31Exact WideExact (absQM31 (arrayAt extra ⟨0,by scalar_tac⟩)))
          (algebraMap QM31Exact WideExact (absQM31 (arrayAt extra ⟨1,by scalar_tac⟩))) j := by
  obtain ⟨p0,hp0,cp0⟩ := powers_refines 4#usize (by scalar_tac) a0 h0
  obtain ⟨p1,hp1,cp1⟩ := powers_refines 4#usize (by scalar_tac) a1 h1
  obtain ⟨w,hw,cw,ew⟩ := weights_factored_s2_libra_refines p0 p1
    (fun j => (cp0 j).1) (fun j => (cp1 j).1) (absE a0) (absE a1)
    (fun j => (cp0 j).2) (fun j => (cp1 j).2) extra hx
  obtain ⟨z,hz,cz,ez⟩ := weights_libra_at_refines w eq cw he
  refine ⟨z,by simp [Bind.bind,hp0,hp1,hw,hz],cz,?_⟩
  rw [ez]
  apply Finset.sum_congr rfl
  intro j _
  rw [ew]
  exact mul_comm _ _

#print axioms weights_libra_component_refines
end
end AspisRefine
