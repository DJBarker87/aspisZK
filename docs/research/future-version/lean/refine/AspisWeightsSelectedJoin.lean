import AspisWeightsRowJoin

set_option autoImplicit false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisWideTower AspisRefine.Relation AspisFuture.StageD
open AspisWeightsFactors AspisR1.SelectedOpeningFunctionals
open scoped BigOperators
noncomputable section
local instance : NeZero (2 : WideExact) := ⟨AspisWeightsModel.selected_two_ne_zero⟩

def weightsSelectedFactor (cs : List WideExact) (z : Fin 2 → AspisR0.ChordGeometry.Point WideExact)
    (k d : Fin 5) (m : Fin 4) : WideExact :=
  if h : k.val < 3 then pointFactor (AspisR1.SemanticTransport.points (alpha cs) ⟨k.val,h⟩) d m
  else weightsCircleCoeff (z ⟨k.val-3,by omega⟩).val.1 (z ⟨k.val-3,by omega⟩).val.2 d m

theorem weights_constructor_embedding
    (a : Fin 10 → QM31Exact) (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (cs : List WideExact) (zs : Fin 2 → AspisR0.ChordGeometry.Point WideExact)
    (ha : ∀ j, algebraMap QM31Exact WideExact (a j) = alpha cs j)
    (hz : ∀ k, algebraMap QM31Exact WideExact (absQM31 (arrayAt z k).x) = (zs k).val.1 ∧
      algebraMap QM31Exact WideExact (absQM31 (arrayAt z k).y) = (zs k).val.2)
    (k d : Fin 5) (m : Fin 4) :
    algebraMap QM31Exact WideExact (weightsConstructorFactor a z k d m) = weightsSelectedFactor cs zs k d m := by
  unfold weightsConstructorFactor weightsSelectedFactor
  split
  next hk =>
    rw [weights_point_factor_map]
    apply congrArg (fun p => pointFactor p d m)
    funext j
    rw [weights_semantic_points_map]
    have hfun : (fun j => algebraMap QM31Exact WideExact (a j)) = alpha cs := funext ha
    rw [hfun]
  next hk =>
    change algebraMap QM31Exact WideExact (weightsCircleCoeff _ _ d m) = _
    rw [weights_circle_coeff_map,(hz _).1,(hz _).2]

/-- Pure finite-update shape, keeping each component opaque. -/
theorem weights_rows_five_shape (f : Fin 5 → WideExact) (v : Fin 7 → WideExact) :
    weightsRowsTail f 5 0 v = ![v 0,f 0,f 1,f 2,v 4,f 3,f 4] := by
  funext h
  fin_cases h <;> rfl

theorem weights_parts_shape (f : Fin 5 → WideExact) (v0 v4 : WideExact) :
    Function.update (Function.update (weightsRowsTail f 5 0 (fun _ => 0)) 0 v0) 4 v4 =
      ![v0,f 0,f 1,f 2,v4,f 3,f 4] := by
  rw [weights_rows_five_shape]
  funext h
  fin_cases h <;> rfl

/-- Generic model shape prevents concrete tower normalization during projection. -/
theorem weights_optimized_parts_shape {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod AspisCircleGroupOrder.P) F]
    (cs : List F) (zs : Fin 2 → AspisR0.ChordGeometry.Point F)
    (a0 a1 r0 r1 r2 r3 r4 r5 : F) :
    AspisWeightsModel.optimizedParts cs zs a0 a1 r0 r1 r2 r3 r4 r5 =
      ![AspisWeightsInactive.groupedInactiveTensor a0 a1
          (fun j => eqw (RingHom.id F) [r0,r1,r2,r3,r4,r5] j.val),
        pointMle (RingHom.id F) a0 a1 (AspisR1.SemanticTransport.points (alpha cs) 0) r0 r1 r2 r3 r4 r5,
        pointMle (RingHom.id F) a0 a1 (AspisR1.SemanticTransport.points (alpha cs) 1) r0 r1 r2 r3 r4 r5,
        pointMle (RingHom.id F) a0 a1 (AspisR1.SemanticTransport.points (alpha cs) 2) r0 r1 r2 r3 r4 r5,
        AspisWeightsLibra.factoredAt [r0,r1,r2,r3,r4,r5] (alpha cs) a0 a1,
        circleMle (RingHom.id F) a0 a1 (zs 0).val.1 (zs 0).val.2 r0 r1 r2 r3 r4 r5,
        circleMle (RingHom.id F) a0 a1 (zs 1).val.1 (zs 1).val.2 r0 r1 r2 r3 r4 r5] := by
  funext h
  fin_cases h <;> rfl

theorem weights_seven_congr {E : Type} (a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : E)
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3)
    (h4 : a4 = b4) (h5 : a5 = b5) (h6 : a6 = b6) :
    (![a0,a1,a2,a3,a4,a5,a6] : Fin 7 → E) = ![b0,b1,b2,b3,b4,b5,b6] := by
  rw [h0,h1,h2,h3,h4,h5,h6]

attribute [local irreducible] weightsFiveMle pointMle circleMle weightsRowContraction
  pointFactor AspisR1.SemanticTransport.points weightsCircleCoeff AspisCircleTensorBinding.doubledFactor

theorem weights_computed_parts_selected
    (self : weights.Weights) (a0 a1 r0 r1 r2 r3 r4 r5 : WideExact)
    (cs : List WideExact) (zs : Fin 2 → AspisR0.ChordGeometry.Point WideExact)
    (eq : Array aspis_core.field.QM31 64#usize)
    (digits : Array (Array aspis_core.field.QM31 4#usize) 3#usize)
    (hf : ∀ k d m, algebraMap QM31Exact WideExact (weightsFactorAbs self.factors k d m) =
      weightsSelectedFactor cs zs k d m)
    (hx0 : algebraMap QM31Exact WideExact (absQM31 (arrayAt self.extra ⟨0,by scalar_tac⟩)) = alpha cs 8)
    (hx1 : algebraMap QM31Exact WideExact (absQM31 (arrayAt self.extra ⟨1,by scalar_tac⟩)) = alpha cs 9)
    (he : ∀ j : Fin 64, algebraMap QM31Exact WideExact (absQM31 (arrayAt eq j)) =
      eqw (RingHom.id WideExact) [r0,r1,r2,r3,r4,r5] j.val)
    (hd : ∀ d m, algebraMap QM31Exact WideExact (absQM31 (arrayAt (arrayAt digits d) m)) =
      weightsDigitWeights r0 r1 r2 r3 r4 r5 d m) :
    weightsComputedParts self a0 a1 eq digits =
      AspisWeightsModel.optimizedParts cs zs a0 a1 r0 r1 r2 r3 r4 r5 := by
  rw [weightsComputedParts,weights_parts_shape,weights_optimized_parts_shape]
  apply weights_seven_congr
  · change AspisWeightsInactive.groupedInactiveTensor a0 a1 _ = AspisWeightsInactive.groupedInactiveTensor a0 a1 _
    apply congrArg (AspisWeightsInactive.groupedInactiveTensor a0 a1)
    exact funext he
  · trans weightsFiveMle a0 a1 (pointFactor (AspisR1.SemanticTransport.points (alpha cs) 0)) r0 r1 r2 r3 r4 r5
    · apply weights_row_contraction_join self 0 a0 a1 digits (pointFactor (AspisR1.SemanticTransport.points (alpha cs) 0)) r0 r1 r2 r3 r4 r5 _ hd
      intro d m
      simpa [weightsSelectedFactor] using hf 0 d m
    · exact weights_five_point _ _ _ _ _ _ _ _ _
  · trans weightsFiveMle a0 a1 (pointFactor (AspisR1.SemanticTransport.points (alpha cs) 1)) r0 r1 r2 r3 r4 r5
    · apply weights_row_contraction_join self 1 a0 a1 digits (pointFactor (AspisR1.SemanticTransport.points (alpha cs) 1)) r0 r1 r2 r3 r4 r5 _ hd
      intro d m
      simpa [weightsSelectedFactor] using hf 1 d m
    · exact weights_five_point _ _ _ _ _ _ _ _ _
  · trans weightsFiveMle a0 a1 (pointFactor (AspisR1.SemanticTransport.points (alpha cs) 2)) r0 r1 r2 r3 r4 r5
    · apply weights_row_contraction_join self 2 a0 a1 digits (pointFactor (AspisR1.SemanticTransport.points (alpha cs) 2)) r0 r1 r2 r3 r4 r5 _ hd
      intro d m
      simpa [weightsSelectedFactor] using hf 2 d m
    · exact weights_five_point _ _ _ _ _ _ _ _ _
  · unfold weightsLibraSum AspisWeightsLibra.factoredAt
    apply Finset.sum_congr rfl
    intro j _
    rw [he,hx0,hx1]
  · trans weightsFiveMle a0 a1 (weightsCircleCoeff (zs 0).val.1 (zs 0).val.2) r0 r1 r2 r3 r4 r5
    · apply weights_row_contraction_join self 3 a0 a1 digits (weightsCircleCoeff (zs 0).val.1 (zs 0).val.2) r0 r1 r2 r3 r4 r5 _ hd
      intro d m
      simpa [weightsSelectedFactor] using hf 3 d m
    · exact weights_five_circle _ _ _ _ _ _ _ _ _ _
  · trans weightsFiveMle a0 a1 (weightsCircleCoeff (zs 1).val.1 (zs 1).val.2) r0 r1 r2 r3 r4 r5
    · apply weights_row_contraction_join self 4 a0 a1 digits (weightsCircleCoeff (zs 1).val.1 (zs 1).val.2) r0 r1 r2 r3 r4 r5 _ hd
      intro d m
      simpa [weightsSelectedFactor] using hf 4 d m
    · exact weights_five_circle _ _ _ _ _ _ _ _ _ _

#print axioms weights_constructor_embedding
#print axioms weights_rows_five_shape
#print axioms weights_parts_shape
#print axioms weights_optimized_parts_shape
#print axioms weights_seven_congr
#print axioms weights_computed_parts_selected
end
end AspisRefine
