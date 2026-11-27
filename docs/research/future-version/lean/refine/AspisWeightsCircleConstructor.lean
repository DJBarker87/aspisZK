import AspisWeightsLineConstructor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisRefine.Relation AspisCircleTensorBinding
attribute [local irreducible] absQM31
noncomputable section

def weightsCircleFactor (x y : QM31Exact) (d : Fin 5) : Fin 4 → QM31Exact :=
  (AspisWeightsFactors.circleFactors x y)[d.val]'(by rw [AspisWeightsFactors.circleFactors_length]; exact d.isLt)

theorem weights_circle_fill (x y : QM31Exact) (k : Fin 5) (f : WeightsFactorModel) :
    weightsLineFill k 4 1 (doubledFactor x 1)
      (Function.update f k (Function.update (f k) 0 (AspisWeightsFactors.circleFactor x y))) =
      Function.update f k (weightsCircleFactor x y) := by
  funext a d m
  by_cases ha : a = k
  · subst a
    fin_cases d <;> simp [weightsLineFill,weightsCircleFactor,
      AspisWeightsFactors.circleFactors,AspisWeightsFactors.lineFactors]
  · simp [weightsLineFill,ha]

/-- One circle side fills exactly one complete five-factor row. -/
theorem weights_new_circle_body_refines
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (hz : ∀ k, CanonQM31 (arrayAt z k).x ∧ CanonQM31 (arrayAt z k).y)
    (k : Usize) (hk : k.val < 2) (f : WeightsFactorArray) (hf : weightsFactorCanon f) :
    ∃ out, weights.Weights.new_loop1.body z {start := k, «end» := 2#usize} f =
      .ok (.cont ({start := Usize.wrapping_add k 1#usize, «end» := 2#usize},out)) ∧
      weightsFactorCanon out ∧ weightsFactorAbs out =
        Function.update (weightsFactorAbs f) ⟨3+k.val,by omega⟩
          (weightsCircleFactor (absQM31 (arrayAt z ⟨k.val,hk⟩).x)
            (absQM31 (arrayAt z ⟨k.val,hk⟩).y)) := by
  let p := arrayAt z ⟨k.val,hk⟩
  let row := Usize.wrapping_add 3#usize k
  have hr : row.val = 3+k.val := weights_circle_row_index k hk
  have hrow : row.val < 5 := by omega
  obtain ⟨q,hq,cq,eq⟩ := qm31_mul_refines p.x p.y (hz _).1 (hz _).2
  obtain ⟨x,hx,cx,ex⟩ := weights_double_refines p.x (hz _).1
  let v := Array.make 4#usize [aspis_core.field.QM31.ONE,p.y,p.x,q]
  have cv : ∀ m, CanonQM31 (arrayAt v m) := by
    intro m
    fin_cases m
    · exact qm31_one_canon
    · exact (hz ⟨k.val,hk⟩).2
    · exact (hz ⟨k.val,hk⟩).1
    · exact cq
  have ev : (fun m => absQM31 (arrayAt v m)) = AspisWeightsFactors.circleFactor (absQM31 p.x) (absQM31 p.y) := by
    funext m
    fin_cases m <;> simp [v,arrayAt,AspisWeightsFactors.circleFactor,absQM31_one,eq]
  let f1 := weightsSetFactor f row 0#usize hrow v
  have cf1 := weights_set_factor_canon f hf row 0#usize hrow v cv
  obtain ⟨out,hout,cout,eout⟩ := weights_new_line_loop_refines k hk 4 1#usize (by scalar_tac) f1 cf1 x cx
  refine ⟨out,?_,cout,?_⟩
  · have hn := small_range_next k 2#usize (by scalar_tac) (by scalar_tac)
    simp only [weights.Weights.new_loop1.body,hn,bind_ok,uncurry,
      array_index_at z k hk,bind_lift]
    change (do
      let q ← aspis_core.field.QM31.mul p.x p.y
      let (r,back) ← Array.index_mut_usize f row
      let r1 ← Array.update r 0#usize (Array.make 4#usize [aspis_core.field.QM31.ONE,p.y,p.x,q])
      let x ← weights.double p.x
      let out ← weights.Weights.new_loop1_loop0 {start := 1#usize, «end» := 5#usize} (back r1) k x
      .ok (ControlFlow.cont (β := WeightsFactorArray)
        (({start := Usize.wrapping_add k 1#usize, «end» := 2#usize} : core.ops.range.Range Usize),out))) = _
    simp [Bind.bind,hq,array_mut_at f row (by scalar_tac),
      weights_array_update (arrayAt f ⟨row.val,hrow⟩) 0#usize (by scalar_tac)
        (Array.make 4#usize [aspis_core.field.QM31.ONE,p.y,p.x,q]),hx]
    dsimp only [f1,weightsSetFactor,v] at hout
    rw [hout]
    simp [Bind.bind]
  · rw [eout,ex]
    have hset := weights_set_factor_abs f row 0#usize hrow (by scalar_tac) v
    have hfin : (⟨row.val,hrow⟩ : Fin 5) = ⟨3+k.val,by omega⟩ := Fin.ext hr
    rw [hfin] at hset
    change weightsFactorAbs f1 = _ at hset
    have hset' : weightsFactorAbs f1 = Function.update (weightsFactorAbs f) ⟨3+k.val,by omega⟩
        (Function.update (weightsFactorAbs f ⟨3+k.val,by omega⟩) 0
          (AspisWeightsFactors.circleFactor (absQM31 p.x) (absQM31 p.y))) := by
      rw [hset]
      apply congrArg (Function.update (weightsFactorAbs f) ⟨3+k.val,by omega⟩)
      apply congrArg (Function.update (weightsFactorAbs f ⟨3+k.val,by omega⟩) 0)
      exact ev
    rw [hset']
    exact weights_circle_fill _ _ _ _

#print axioms weights_circle_fill
#print axioms weights_new_circle_body_refines
end
end AspisRefine
