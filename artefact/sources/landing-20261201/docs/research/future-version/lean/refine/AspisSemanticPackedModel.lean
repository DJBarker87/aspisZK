import AspisSemanticPacked
import AspisSemanticScheduleModel
import AspisSemanticWindowPacking
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.SemSource.selAt packedWindow R0P.pathLanes R0P.valueRange
  R0P.occupancyLanesLiteral R0P.assetScalarLanes R0P.publicDigestLanes
  R0P.scheduleInitial R0P.scheduleAbsorption

/-- Identity of the complete native tensor expression with the existing model
scalar-lane packing, at the actual constructed point selectors. -/
theorem semanticPackedValue_model (p : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (point : Array aspis_core.field.QM31 10#usize) (s : Selectors)
    (cp : ∀ j, CanonQM31 (arrayAt point j))
    (hs : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.boxed_at_point point=.ok s)
    (g : Nat) :
    semanticPackedValue p o s g =
      R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
        (fun k => R0P.SemSource.scalarLaneAt (semanticPublic p) (semanticOpenings o)
          (R0P.SemSource.selAt (fun j => absQM31 (arrayAt point j))) (4*g+k.val)) := by
  obtain ⟨s1,h1,_,_,ht,hr⟩ := point_selectors_model point cp
  have es : s1=s := Result.ok_injective (h1.symm.trans hs)
  subst s1
  obtain ⟨ei,ea⟩ := point_schedule_model p o point s cp hs
  let sel := R0P.SemSource.selAt (fun j => absQM31 (arrayAt point j))
  have high (j : Fin 64) : absQM31 (arrayAt s.high j)=R0P.g2High sel j :=
    congrFun (congrArg R0P.CopySelectors.high ht) j
  have low (j : Fin 16) : absQM31 (arrayAt s.low j)=R0P.g2Low sel j :=
    congrFun (congrArg R0P.CopySelectors.low ht) j
  have ep : highSum s 57 6 *
      (((absQM31 (arrayAt s.low ⟨1,by scalar_tac⟩)+absQM31 (arrayAt s.low ⟨5,by scalar_tac⟩))+
        absQM31 (arrayAt s.low ⟨9,by scalar_tac⟩))+absQM31 (arrayAt s.low ⟨13,by scalar_tac⟩)) =
      R0P.pathSelector sel := by
    rw [high_sum_model s sel high 57 6 (by omega)]
    simp only [low,R0P.pathSelector]
    rfl
  have ei' : scheduleInitialValues p.variant o s=R0P.scheduleInitial (absVariant p.variant) (semanticOpenings o) sel := funext ei
  have ea' : scheduleAbsorptionValues p.variant o s=R0P.scheduleAbsorption (absVariant p.variant) (semanticOpenings o) sel := funext ea
  rw [scalarLaneAt_packed_windows]
  simp only [R0P.scheduleFamily,R0P.pathFamily,R0P.valueFamily,R0P.occupancyFamily,
    R0P.digestFamily,R0P.assetFamily,semanticPublic,packedWindow_append,List.length_ofFn,
    List.length_map,List.length_cons,List.length_nil]
  rw [packedWindow_ofFn_combine 33 _ _ (R0P.valueRange_length _)
    (by rw [R0P.feePartialRange_length]; omega),packedWindow_digest]
  dsimp only [semanticPackedValue,semanticDigestGroup]
  rw [ei',ea',ep,hr]
  dsimp only [semanticOpenings]
  cases hw : p.withdrawal_amount <;>
    simp only [hw,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
      Option.isSome_none,Option.isSome_some,core.option.Option.unwrap_or,
      core.option.Option.is_some,semanticBase,absM31_zero]
  all_goals
    have lv : (R0P.valueRange (semanticOpenings o)).length=33 := by
      simp only [R0P.valueRange,List.length_append,List.length_ofFn,List.length_cons,List.length_nil]
    have f0 : (16*63+0 : Fin 1024)=1008 := by decide
    have f2 : (16*63+2 : Fin 1024)=1010 := by decide
    have f4 : (16*63+4 : Fin 1024)=1012 := by decide
    have f6 : (16*63+6 : Fin 1024)=1014 := by decide
    have f9 : (63*16+9 : Fin 1024)=1017 := by decide
    have f10 : (63*16+10 : Fin 1024)=1018 := by decide
    have f44 : (2*16+12 : Fin 1024)=44 := by decide
    have f508 : (31*16+12 : Fin 1024)=508 := by decide
    have f460 : (28*16+12 : Fin 1024)=460 := by decide
    dsimp only [semanticOpenings] at lv
    simp only [lv,f0,f2,f4,f6,f9,f10,f44,f508,f460,semanticPublic,hw,
      Fin.val_zero,Fin.val_one,Nat.reduceMul,Nat.reduceAdd,Nat.zero_add,Nat.one_mul,
      sel,Option.map_none,Option.map_some,semanticBase]
    simp only [add_assoc,zero_add]
    rfl

#print axioms semanticPackedValue_model
end AspisRefine.Semantic
