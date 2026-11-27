import AspisWeightsSuccessor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisRefine.Relation
attribute [local irreducible] absQM31
noncomputable section

/-- The pinned constructor's point computation equals SemanticTransport.points. -/
theorem weights_statement_points_refines
    (p : Array aspis_core.field.QM31 10#usize)
    (hp : ∀ j, CanonQM31 (arrayAt p j)) :
    ∃ out, aspis_core.state_only_prefix.r0.statement_points p = .ok out ∧
      (∀ k j, CanonQM31 (arrayAt (arrayAt out k) j)) ∧
      ∀ k j, absQM31 (arrayAt (arrayAt out k) j) =
        AspisR1.SemanticTransport.points (fun j => absQM31 (arrayAt p j)) k j := by
  obtain ⟨s,hs,cs,es⟩ := weights_successor_refines p hp
  obtain ⟨q7,hq7,cq7,eq7⟩ := qm31_sub_refines aspis_core.field.QM31.ONE
    (arrayAt p ⟨7,by scalar_tac⟩) qm31_one_canon (hp _)
  obtain ⟨q6,hq6,cq6,eq6⟩ := qm31_sub_refines aspis_core.field.QM31.ONE
    (arrayAt p ⟨6,by scalar_tac⟩) qm31_one_canon (hp _)
  let a := Aeneas.Std.Array.set p 7#usize q7
  let b := Aeneas.Std.Array.set a 6#usize q6
  have cab : ∀ j, CanonQM31 (arrayAt b j) := by
    intro j
    dsimp [b,a]
    simp only [arrayAt_set]
    split
    · exact cq6
    · split <;> first | exact cq7 | exact hp j
  have eab : ∀ j : Fin 10, absQM31 (arrayAt b j) =
      R0P.SemSource.xor12Point (fun j => absQM31 (arrayAt p j)) j := by
    intro j
    fin_cases j <;> simp [b,a,arrayAt_set,R0P.SemSource.xor12Point,eq6,eq7,absQM31_one] <;> rfl
  refine ⟨Array.make 3#usize [p,s,b],?_,?_,?_⟩
  · have hlen : Slice.len (Array.to_slice p) = 10#usize := by
      apply UScalar.val_eq_imp
      simp [Slice.len,Array.to_slice,p.property]
    have hread6 : Array.index_usize a 6#usize = .ok (arrayAt p ⟨6,by scalar_tac⟩) := by
      rw [array_index_at a 6#usize (by scalar_tac)]
      simp [a,arrayAt_set]
    simp only [aspis_core.state_only_prefix.r0.statement_points,
      aspis_core.state_only_prefix.state_only_statement_points,bind_lift,hlen,hs,bind_ok,
      array_index_at p 7#usize (by scalar_tac),hq7,
      weights_array_update p 7#usize (by scalar_tac) q7]
    simp only [show (7#usize).val = 7 from by scalar_tac,hq7,bind_ok,
      weights_array_update p 7#usize (by scalar_tac) q7]
    change (do
      let q2 ← Array.index_usize a 6#usize
      let q3 ← aspis_core.field.QM31.sub aspis_core.field.QM31.ONE q2
      let b ← Array.update a 6#usize q3
      .ok (Array.make 3#usize [p,s,b])) = _
    simp [Bind.bind,hread6,hq6,weights_array_update a 6#usize (by scalar_tac) q6]
    rfl
  · intro k j
    fin_cases k
    · exact hp j
    · exact cs j
    · exact cab j
  · intro k j
    fin_cases k
    · rfl
    · exact es j
    · exact eab j

#print axioms weights_statement_points_refines
end
end AspisRefine
