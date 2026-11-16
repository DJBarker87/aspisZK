import AspisWeightsPointRows
import AspisWeightsCircleRows

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisRefine.Relation
noncomputable section

/-- Symbolic lookup avoids expanding a concrete repeated table. -/
theorem weights_array_repeat_at {α : Type} (n : Usize) (v : α) (j : Fin n.val) :
    arrayAt (Array.repeat n v) j = v := by
  simp [arrayAt,Array.repeat]

/-- Independent model of the constructor coefficient table, using existing
pointFactor and circleFactors without changing either model. -/
def weightsConstructorFactor
    (alpha : Fin 10 → QM31Exact) (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (k d : Fin 5) (m : Fin 4) : QM31Exact :=
  if h : k.val < 3 then AspisWeightsFactors.pointFactor
    (AspisR1.SemanticTransport.points alpha ⟨k.val,h⟩) d m
  else weightsCircleFactor (absQM31 (arrayAt z ⟨k.val-3,by scalar_tac⟩).x)
    (absQM31 (arrayAt z ⟨k.val-3,by scalar_tac⟩).y) d m

/-- Complete emitted constructor: points, all 25 factor vectors, extra entries,
and canonicality are computed rather than assumed. Circle membership is not
needed by this arithmetic constructor; both coordinates must be canonical. -/
theorem weights_new_refines
    (variant : transport.Variant)
    (alpha : Array aspis_core.field.QM31 10#usize) (ha : ∀ j, CanonQM31 (arrayAt alpha j))
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (hz : ∀ k, CanonQM31 (arrayAt z k).x ∧ CanonQM31 (arrayAt z k).y) :
    ∃ w, weights.Weights.new variant alpha z = .ok (.Ok w) ∧
      w.variant = variant ∧ weightsFactorCanon w.factors ∧
      (∀ j, CanonQM31 (arrayAt w.extra j)) ∧
      w.extra = Array.make 2#usize [arrayAt alpha ⟨8,by scalar_tac⟩,arrayAt alpha ⟨9,by scalar_tac⟩] ∧
      (∀ k j, CanonQM31 (arrayAt (arrayAt w.points k) j)) ∧
      (∀ k j, absQM31 (arrayAt (arrayAt w.points k) j) =
        AspisR1.SemanticTransport.points (fun j => absQM31 (arrayAt alpha j)) k j) ∧
      weightsFactorAbs w.factors = weightsConstructorFactor (fun j => absQM31 (arrayAt alpha j)) z := by
  obtain ⟨points,hp,cp,ep⟩ := weights_statement_points_refines alpha ha
  let f : WeightsFactorArray := Array.repeat 5#usize (Array.repeat 5#usize
    (Array.repeat 4#usize aspis_core.field.QM31.ZERO))
  have cf : weightsFactorCanon f := by
    intro k d m
    simp only [f,weights_array_repeat_at]
    exact qm31_zero_canon
  obtain ⟨f1,hf1,cf1,ef1⟩ := weights_new_point_rows_refines points cp f cf
  obtain ⟨f2,hf2,cf2,ef2⟩ := weights_new_circle_rows_refines z hz f1 cf1
  let extra := Array.make 2#usize [arrayAt alpha ⟨8,by scalar_tac⟩,arrayAt alpha ⟨9,by scalar_tac⟩]
  let w : weights.Weights := {variant := variant, factors := f2, points := points, extra := extra}
  refine ⟨w,?_,rfl,cf2,?_,rfl,cp,ep,?_⟩
  · simp only [weights.Weights.new,hp,bind_ok,
      array_index_at alpha 8#usize (by scalar_tac),array_index_at alpha 9#usize (by scalar_tac)]
    simp only [show (8#usize).val = 8 from by scalar_tac,show (9#usize).val = 9 from by scalar_tac]
    change (do
      let f1 ← weights.Weights.new_loop0 {start := 0#usize, «end» := 3#usize} points f
      let f2 ← weights.Weights.new_loop1 {start := 0#usize, «end» := 2#usize} z f1
      let w ← weights.Weights.box_from_parts variant f2 points extra
      .ok (core.result.Result.Ok w)) = _
    simp [Bind.bind,hf1,hf2,weights.Weights.box_from_parts]
    rfl
  · intro j
    fin_cases j <;> first | exact ha ⟨8,by scalar_tac⟩ | exact ha ⟨9,by scalar_tac⟩
  · funext k d m
    change weightsFactorAbs f2 k d m = _
    rw [ef2]
    unfold weightsConstructorFactor
    by_cases hk : k.val < 3
    · simp only [dite_eq_left hk]
      rw [ef1]
      simp only [dite_eq_left hk]
      apply congrArg (fun p => AspisWeightsFactors.pointFactor p d m)
      funext j
      exact ep _ j
    · simp only [dite_eq_right hk]

#print axioms weights_array_repeat_at
#print axioms weights_new_refines
end
end AspisRefine
