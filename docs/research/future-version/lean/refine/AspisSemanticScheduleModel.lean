import AspisSemanticSelectorModel
import AspisSemanticScheduleValues
import AspisSemanticModelInputs
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open R0P.SemSource
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.scheduleNodes
  R0P.scheduleAbsorptionLiteral

/-- Symbolic high sums agree with the existing model marginal sums. -/
theorem high_sum_model (s : Selectors) (sel : R0P.Sel QM31Exact)
    (hhigh : ∀ j : Fin 64, absQM31 (arrayAt s.high j)=R0P.g2High sel j)
    (start count : Nat) (hb : start+count≤64) :
    highSum s start count=R0P.g2SumHigh sel start count hb := by
  simp only [highSum,R0P.g2SumHigh,R0P.g2_fold_add,zero_add]
  apply congrArg List.sum
  apply congrArg List.ofFn
  funext j
  rw [highValue,dif_pos (show start+j.val<64 by have := j.isLt; omega)]
  exact hhigh _

/-- At the actual native point selectors, both source schedule arrays equal
the existing R0P schedule arrays. No Booleanity or normalized-sum premise. -/
theorem point_schedule_model (p : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (point : Array aspis_core.field.QM31 10#usize) (s : Selectors)
    (cp : ∀ j, CanonQM31 (arrayAt point j))
    (hs : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.boxed_at_point point=.ok s) :
    (∀ j, scheduleInitialValues p.variant o s j =
      R0P.scheduleInitial (absVariant p.variant) (semanticOpenings o)
        (selAt (fun j => absQM31 (arrayAt point j))) j) ∧
    (∀ j, scheduleAbsorptionValues p.variant o s j =
      R0P.scheduleAbsorption (absVariant p.variant) (semanticOpenings o)
        (selAt (fun j => absQM31 (arrayAt point j))) j) := by
  obtain ⟨s1,h1,_,_,ht,_⟩ := point_selectors_model point cp
  have e : s1=s := Result.ok_injective (h1.symm.trans hs)
  subst s1
  let sel := selAt (fun j => absQM31 (arrayAt point j))
  have high (j : Fin 64) : absQM31 (arrayAt s.high j)=R0P.g2High sel j :=
    congrFun (congrArg R0P.CopySelectors.high ht) j
  have low (j : Fin 16) : absQM31 (arrayAt s.low j)=R0P.g2Low sel j :=
    congrFun (congrArg R0P.CopySelectors.low ht) j
  have nodes : highSum s 4 21+highSum s 33 24=R0P.scheduleNodes sel := by
    rw [high_sum_model s sel high 4 21 (by omega),high_sum_model s sel high 33 24 (by omega)]
    simp only [R0P.g2SumHigh,R0P.scheduleNodes,R0P.g2_fold_add,zero_add,List.sum_append]
  dsimp only [sel] at high low nodes
  have f64_0 : (⟨0,by omega⟩ : Fin 64)=0 := by apply Fin.ext; norm_num
  have f64_1 : (⟨1,by omega⟩ : Fin 64)=1 := by apply Fin.ext; norm_num
  have f64_2 : (⟨2,by omega⟩ : Fin 64)=2 := by apply Fin.ext; norm_num
  have f64_3 : (⟨3,by omega⟩ : Fin 64)=3 := by apply Fin.ext; norm_num
  have f64_25 : (⟨25,by omega⟩ : Fin 64)=25 := by apply Fin.ext; norm_num
  have f64_26 : (⟨26,by omega⟩ : Fin 64)=26 := by apply Fin.ext; norm_num
  have f64_27 : (⟨27,by omega⟩ : Fin 64)=27 := by apply Fin.ext; norm_num
  have f64_28 : (⟨28,by omega⟩ : Fin 64)=28 := by apply Fin.ext; norm_num
  have f64_29 : (⟨29,by omega⟩ : Fin 64)=29 := by apply Fin.ext; norm_num
  have f64_30 : (⟨30,by omega⟩ : Fin 64)=30 := by apply Fin.ext; norm_num
  have f64_31 : (⟨31,by omega⟩ : Fin 64)=31 := by apply Fin.ext; norm_num
  have f64_32 : (⟨32,by omega⟩ : Fin 64)=32 := by apply Fin.ext; norm_num
  have f16_0 : (⟨0,by omega⟩ : Fin 16)=0 := by apply Fin.ext; norm_num
  have f16_12 : (⟨12,by omega⟩ : Fin 16)=12 := by apply Fin.ext; norm_num
  constructor
  · intro j
    dsimp only [scheduleInitialValues,R0P.scheduleInitial,semanticOpenings]
    simp only [high,low,nodes,f64_0,f64_1,f64_2,f64_3,f64_25,f64_26,f64_27,f64_28,f64_29,f64_30,f64_31,f64_32,f16_0,f16_12]
    by_cases h8 : j.val=8 <;> by_cases h9 : j.val=9
    all_goals
      have j8 : (j=(8 : Fin 16)) ↔ j.val=8 := by rw [Fin.ext_iff]; rfl
      have j9 : (j=(9 : Fin 16)) ↔ j.val=9 := by rw [Fin.ext_iff]; rfl
      simp only [j8,j9,h8,h9,ite_true,ite_false]
      split_ifs <;> first | omega | ring
  · intro j
    dsimp only [scheduleAbsorptionValues,R0P.scheduleAbsorption,semanticOpenings]
    simp only [high,low,nodes,f64_0,f64_1,f64_2,f64_3,f64_25,f64_26,f64_27,f64_28,f64_29,f64_30,f64_31,f64_32,f16_0,f16_12]

#print axioms high_sum_model
#print axioms point_schedule_model
end AspisRefine.Semantic
