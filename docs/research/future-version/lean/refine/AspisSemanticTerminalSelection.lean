import AspisSemanticTerminalCall
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_semantic_terminal

private theorem terminal_result_of_spec {A : Type} (m : Result A) (p : A → Prop)
    (hm : WP.spec m p) : ∃ a, m=.ok a ∧ p a := by
  cases h : m with
  | ret a => exact ⟨a,rfl,by simpa [h] using hm⟩
  | vis e k => simp [h] at hm
  | div => simp [h] at hm

/-- The wrapper selects columns 0..27 from each physical 29-column row.
The division and remainder have constant nonzero divisor 28. -/
theorem terminal_selected_read
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize) :
    ∃ selected : Array aspis_core.field.QM31 84#usize,
      core.array.from_fn 84#usize
        r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 claims=.ok selected ∧
      ∀ r : Fin 3, ∀ c : Fin 28,
        arrayAt selected ⟨28*r.val+c.val,by have := r.isLt; have := c.isLt; scalar_tac⟩=
          arrayAt (arrayAt claims r) ⟨c.val,by have := c.isLt; scalar_tac⟩ := by
  let value := fun n => if hn : n<84 then
    arrayAt (arrayAt claims ⟨n/28,by scalar_tac⟩) ⟨n%28,by scalar_tac⟩ else aspis_core.field.QM31.ZERO
  obtain ⟨selected,hs,es⟩ := composition_array_cells (N:=84#usize)
    r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 claims value (by
      intro i hi
      obtain ⟨q,hq,eq⟩ := UScalar.div_spec i (y:=28#usize) (by scalar_tac)
      obtain ⟨r,hr,er⟩ := terminal_result_of_spec _ _
        (UScalar.rem_spec i (y:=28#usize) (by scalar_tac))
      have hqv : q.val=i.val/28 := by simpa only [show (28#usize).val=28 from rfl] using eq
      have hrv : r.val=i.val%28 := by simpa only [show (28#usize).val=28 from rfl] using er
      have hi84 : i.val<84 := hi
      simp only [r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,
        hq,hr,bind_ok,array_index_at claims q (by scalar_tac)]
      rw [array_index_at _ r (by scalar_tac)]
      simp only [bind_ok,hqv,hrv,value,dif_pos hi84])
  refine ⟨selected,hs,?_⟩
  intro r c
  rw [es]
  simp only [value,dif_pos (by have := r.isLt; have := c.isLt; omega : 28*r.val+c.val<84)]
  have hq : (28*r.val+c.val)/28=r.val := by have := c.isLt; omega
  have hr : (28*r.val+c.val)%28=c.val := by have := c.isLt; omega
  simp only [hq,hr]
  rfl

#print axioms terminal_selected_read
end AspisRefine.Semantic
