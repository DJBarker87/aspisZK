import AspisSemanticSelectorBits
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal
open R0P.SemDegree R0P.SemSource
attribute [local irreducible] bitWeight eqHigh eqLow selAt

/-- Actual point tensor equals the existing model's high/low marginal factors. -/
theorem point_selectors_model (point : Array aspis_core.field.QM31 10#usize)
    (hc : ∀ j, CanonQM31 (arrayAt point j)) :
    ∃ s, Selectors.boxed_at_point point=.ok s ∧
      (∀ j, CanonQM31 (arrayAt s.high j)) ∧
      (∀ j, CanonQM31 (arrayAt s.low j)) ∧
      absSelectors s=R0P.copySelectors (selAt (fun j => absQM31 (arrayAt point j))) ∧
      R0P.copySelectorRow (absSelectors s)=selAt (fun j => absQM31 (arrayAt point j)) := by
  obtain ⟨s,hs,ch,cl,eh,el⟩ := point_selectors_refines point hc
  have hlen : point.val.length=10 := point.property
  have high (j : Fin 64) : absQM31 (arrayAt s.high j)=eqHigh (fun j => absQM31 (arrayAt point j)) j := by
    rw [eh,selector_expand_bits,if_pos (by simp only [List.length_take,hlen]; norm_num; exact j.isLt)]
    unfold selectorBitValue eqHigh
    rw [List.length_take,hlen,Nat.min_eq_left (by omega : 6≤10)]
    congr 1
    funext c
    have hb : c.val<point.val.length := by omega
    simp only [List.getElem?_take,c.isLt,ite_true,List.getElem?_eq_getElem hb,Option.getD_some]
    rfl
  have low (j : Fin 16) : absQM31 (arrayAt s.low j)=eqLow (fun j => absQM31 (arrayAt point j)) j := by
    rw [el,selector_expand_bits,if_pos (by simp only [List.length_drop,hlen]; norm_num; exact j.isLt)]
    unfold selectorBitValue eqLow
    rw [List.length_drop,hlen]
    simp only [Nat.reduceSub]
    congr 1
    funext c
    have hb : 6+c.val<point.val.length := by omega
    simp only [List.getElem?_drop,List.getElem?_eq_getElem hb,Option.getD_some]
    rfl
  have tensor : absSelectors s=R0P.copySelectors (selAt (fun j => absQM31 (arrayAt point j))) := by
    exact congrArg₂ R0P.CopySelectors.mk
      (funext fun j => (high j).trans (g2High_selAt _ _).symm)
      (funext fun j => (low j).trans (g2Low_selAt _ _).symm)
  refine ⟨s,hs,ch,cl,tensor,?_⟩
  funext r
  dsimp only [R0P.copySelectorRow,absSelectors]
  rw [high,low]
  have e : R0P.g2Row ⟨r.val/16,by omega⟩ ⟨r.val%16,Nat.mod_lt _ (by omega)⟩=r := by
    apply Fin.ext
    simp only [R0P.g2Row,Fin.val_mk]
    omega
  rw [← selAt_g2Row,e]

#print axioms point_selectors_model
end AspisRefine.Semantic
