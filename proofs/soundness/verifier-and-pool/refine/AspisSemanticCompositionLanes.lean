import AspisSemanticTerminalTransport
import AspisSemanticSumcheckPolynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open scoped BigOperators
attribute [local irreducible] R0P.SemSource.selAt R0P.g2High R0P.g2Low
  R0P.copyEvaluateWithSelectors R0P.poseidonScalarResidual R0P.SemSource.scalarLaneAt
  arrayAt semanticPublic semanticOpenings absSelectors R0P.SemSource.laneAt
  highValue highSum compositionModelValue
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- The complete composition's Horner coefficients are the existing 29 model
lanes, in order, at the actual point-selector tensor. -/
theorem compositionModelValue_lanes (p : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (point : Array aspis_core.field.QM31 10#usize)
    (cp : ∀ j, CanonQM31 (arrayAt point j))
    (hs : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.boxed_at_point point=.ok s)
    (lambda chi theta h1 : QM31Exact) :
    compositionModelValue p o s lambda chi theta h1 =
      ∑ i : Fin 29, theta^i.val * R0P.SemSource.laneAt (semanticPublic p) lambda chi
        exactPackingBasis (semanticOpenings o) h1
        (R0P.SemSource.selAt (fun j => absQM31 (arrayAt point j))) i := by
  let sel := R0P.SemSource.selAt (fun j => absQM31 (arrayAt point j))
  obtain ⟨s',hs',_,_,et,er⟩ := point_selectors_model point cp
  have es : s'=s := Result.ok_injective (hs'.symm.trans hs)
  subst s'
  have low (j : Fin 16) : absQM31 (arrayAt s.low j)=R0P.g2Low sel j := by
    simpa only [absSelectors,R0P.copySelectors] using congrFun (congrArg R0P.CopySelectors.low et) j
  have high (j : Fin 64) : absQM31 (arrayAt s.high j)=R0P.g2High sel j := by
    simpa only [absSelectors,R0P.copySelectors] using congrFun (congrArg R0P.CopySelectors.high et) j
  have sumHigh : highSum s 0 57=R0P.g2SumHigh sel 0 57 (by omega) := by
    simp only [highSum,R0P.g2SumHigh,R0P.g2_fold_add,zero_add]
    congr 1
    congr 1
    funext j
    rw [highValue,dif_pos (by have := j.isLt; omega),high]
  let lanes := R0P.SemSource.laneAt (semanticPublic p) lambda chi exactPackingBasis (semanticOpenings o) h1 sel
  have pose (g : Fin 4) : lanes ⟨g.val,by have := g.isLt; omega⟩ =
      R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
        (fun k : Fin 4 => R0P.poseidonScalarResidual (semanticOpenings o)
          (highSum s 0 57) (fun j => absQM31 (arrayAt s.low j)) ⟨4*g.val+k.val,by omega⟩) := by
    simp only [lanes,R0P.SemSource.laneAt,show g.val<4 from g.isLt,ite_true,
      R0P.poseidonPackedFamily,List.getD,List.getElem?_ofFn,show g.val<4 from g.isLt,dif_pos,Option.getD_some,R0P.pack4,
      exactPackingBasis_i,exactPackingBasis_u,R0P.poseidonPackingFormula,sumHigh,low]
  have sem (g : Fin 24) : lanes ⟨4+g.val,by have := g.isLt; omega⟩ =
      R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
        (fun k : Fin 4 => R0P.SemSource.scalarLaneAt (semanticPublic p) (semanticOpenings o)
          (R0P.copySelectorRow (absSelectors s)) (4*g.val+k.val)) := by
    dsimp only [lanes]
    rw [semantic_laneAt_scalar]
    rw [er]
  have copy : lanes 28=(R0P.copyEvaluateWithSelectors (semanticOpenings o).z h1 (absSelectors s)
      lambda chi p.transition.live_snapshot.next_pair_index.val (absVariant p.variant)).1 := by
    dsimp only [lanes]
    unfold R0P.SemSource.laneAt
    rw [if_neg (by omega),if_neg (by omega)]
    simp only [R0P.copyFamily,List.getD_cons_zero,semanticPublic]
    have et' : absSelectors s=R0P.copySelectors sel := et
    rw [← et']
  have listEq : List.ofFn lanes =
      List.ofFn (fun g : Fin 4 => lanes ⟨g.val,by have := g.isLt; omega⟩) ++
      List.ofFn (fun g : Fin 24 => lanes ⟨4+g.val,by have := g.isLt; omega⟩) ++ [lanes 28] := by
    rw [List.ofFn_add (n:=4) (m:=25)]
    rw [List.ofFn_add (n:=24) (m:=1)]
    simp only [List.ofFn_succ,List.ofFn_zero,List.append_nil,List.append_assoc]
    rfl
  have e := sum_monomials_horner 29 lanes theta
  rw [listEq] at e
  simp only [List.foldr_append,List.foldr_cons,List.foldr_nil,zero_mul,zero_add] at e
  simp_rw [pose,sem,copy] at e
  have hop : (fun x acc : QM31Exact => theta*acc+x)=(fun x acc => acc*theta+x) := by
    funext x acc
    rw [mul_comm theta acc]
  simpa only [compositionModelValue,hop,List.foldr_append] using (e.symm.trans (Finset.sum_congr rfl (fun j _ => mul_comm _ _)))

#print axioms compositionModelValue_lanes
end AspisRefine.Semantic
