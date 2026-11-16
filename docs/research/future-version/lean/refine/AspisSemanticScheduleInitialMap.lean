import AspisSemanticAbsorptionKernel
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Exact selected prepared multiplier in the schedule's initial closure. -/
theorem initial_cell_refines
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (p0 p1 : aspis_core.field.PreparedQm31Multiplier) (x0 x1 : aspis_core.field.QM31)
    (hp0 : PreparedInv p0 x0) (hp1 : PreparedInv p1 x1)
    (hc : ∀ j, CanonQM31 (arrayAt o.z j)) (i : Usize) (hi : i.val<16) :
    ∃ out, semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        (p0,o,p1) i = .ok (out,(p0,o,p1)) ∧ CanonQM31 out ∧
      absQM31 out=(if i.val<8 then absQM31 x0 else absQM31 x1)*
        absQM31 (arrayAt o.z ⟨i.val,by scalar_tac⟩) := by
  let j : Fin (16#usize).val := ⟨i.val,by scalar_tac⟩
  by_cases h8 : i.val<8
  · obtain ⟨r,hr,cr,er⟩ := prepared_mul_invariant_refines p0 x0 (arrayAt o.z j) hp0 (hc j)
    dsimp only [j] at hr
    refine ⟨r,?_,cr,?_⟩
    · simp only [semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,
        aspis_statement.poseidon2.RATE,uncurry,show i<8#usize from h8,ite_true,
        array_index_at o.z i (by scalar_tac),hr,bind_ok]
    · simpa only [if_pos h8] using er
  · obtain ⟨r,hr,cr,er⟩ := prepared_mul_invariant_refines p1 x1 (arrayAt o.z j) hp1 (hc j)
    dsimp only [j] at hr
    refine ⟨r,?_,cr,?_⟩
    · simp only [semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,
        aspis_statement.poseidon2.RATE,uncurry,show ¬i<8#usize from h8,ite_false,
        array_index_at o.z i (by scalar_tac),hr,bind_ok]
    · simpa only [if_neg h8] using er

private theorem result_of_spec {α : Type} (m : Result α) (p : α → Prop)
    (hm : WP.spec m p) : ∃ a, m = .ok a ∧ p a := by
  cases h : m with
  | ret a => exact ⟨a,rfl,by simpa [h] using hm⟩
  | vis e k => simp [h] at hm
  | div => simp [h] at hm

/-- The actual initial-state map, before the two domain/length corrections. -/
theorem initial_map_refines
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (p0 p1 : aspis_core.field.PreparedQm31Multiplier) (x0 x1 : aspis_core.field.QM31)
    (hp0 : PreparedInv p0 x0) (hp1 : PreparedInv p1 x1)
    (hc : ∀ j, CanonQM31 (arrayAt o.z j)) :
    ∃ out : Array aspis_core.field.QM31 16#usize, core.array.from_fn 16#usize
        semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        (p0,o,p1) = .ok out ∧ (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=(if j.val<8 then absQM31 x0 else absQM31 x1)*
        absQM31 (arrayAt o.z j)) := by
  have hs := core.array.from_fn.spec 16#usize
    semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    (p0,o,p1) (fun _ c => c=(p0,o,p1))
    (fun k (r : aspis_core.field.QM31) => ∃ hk : k<16, CanonQM31 r ∧
      absQM31 r=(if k<8 then absQM31 x0 else absQM31 x1)*
        absQM31 (arrayAt o.z ⟨k,by scalar_tac⟩)) rfl
    (by
      intro i c hi he
      subst c
      obtain ⟨r,hr,cr,er⟩ := initial_cell_refines o p0 p1 x0 x1 hp0 hp1 hc i hi
      simp only [hr,WP.spec_ok,WP.uncurry']
      exact ⟨⟨hi,cr,er⟩,True.intro⟩)
  obtain ⟨out,ho,eo⟩ := result_of_spec _ _ hs
  refine ⟨out,ho,?_,?_⟩
  · intro j
    exact (eo j.val (by have := out.property; have := j.isLt; omega)).2.1
  · intro j
    exact (eo j.val (by have := out.property; have := j.isLt; omega)).2.2

#print axioms initial_cell_refines
#print axioms initial_map_refines
end AspisRefine.Semantic
