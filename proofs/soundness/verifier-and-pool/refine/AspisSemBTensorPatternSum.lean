import AspisSemBFiniteScatter
import AspisSemBScratchModel
import AspisSemBTensorFinish
import AspisSemBPatternRegistry
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal
open scoped BigOperators
attribute [local irreducible] semBPatternKey semBPatternOut semBPatternOffset semBPatternId
  semBEndpointPattern semBEndpointHigh semBTensorSuffix

/-- First regrouping: the 26 outputs of the scatter become 43 local cells. -/
theorem semB_tensor_pattern_local_sum (scratch : Slice aspis_core.field.QM31) (s : Selectors)
    (patterns : Array aspis_core.field.QM31 14#usize) (g : Fin 4) :
    semBTensorPatternGroup scratch s patterns g=∑ c : Fin 43,
      if (semBPatternKey c).1=g then
        (semBScratchAbs scratch (60+c.val)*absQM31 (arrayAt s.low (semBPatternKey c).2.2))*
          absQM31 (arrayAt patterns (semBPatternKey c).2.1) else 0 := by
  let predicate := fun o : Fin 26 => semBPatternOffset ⟨g.val,by omega⟩≤o.val ∧ o.val<semBPatternOffset ⟨g.val+1,by omega⟩
  let value := fun c : Fin 43 => semBScratchAbs scratch (60+c.val)*absQM31 (arrayAt s.low (semBPatternKey c).2.2)
  have cells (o : Fin 26) : semBRange (semBTensorPatternTerm scratch s o) 0 43=
      ∑ c : Fin 43, if semBPatternOut c=o then value c else 0 := by
    rw [semB_range_fin _ _ _ 43 (by omega)]
    apply Finset.sum_congr rfl
    intro c hc
    simp only [Nat.zero_le,c.isLt,true_and,ite_true,semBTensorPatternTerm,dif_pos c.isLt,_root_.dite_true,value]
  have first : semBTensorPatternGroup scratch s patterns g=∑ o : Fin 26,
      if (decide (predicate o))=true then
        (∑ c : Fin 43, if semBPatternOut c=o then value c else 0)*absQM31 (arrayAt patterns (semBPatternId o)) else 0 := by
    unfold semBTensorPatternGroup
    rw [semB_range_fin _ _ _ 26 (semB_pattern_group_bounds g).2]
    apply Finset.sum_congr rfl
    intro o ho
    simp only [dif_pos o.isLt,cells,decide_eq_true_eq,predicate,mul_comm]
  rw [first,semB_finite_scatter semBPatternOut (fun o => decide (predicate o)) true]
  apply Finset.sum_congr rfl
  intro c hc
  simp only [decide_eq_true_eq,predicate,semB_pattern_output_interval,(semB_pattern_output_key c).1,value]

/-- Second regrouping: pattern scratch cells become the original endpoints. -/
theorem semB_tensor_pattern_sum (scratch : Slice aspis_core.field.QM31) (s : Selectors)
    (patterns : Array aspis_core.field.QM31 14#usize) (index : Nat) (variant : R0P.Variant) (g : Fin 4)
    (hs : ∀ c : Fin 43, semBScratchAbs scratch (60+c.val)=semBTensorSuffix s index variant 0 (60+c.val)) :
    semBTensorPatternGroup scratch s patterns g=∑ p : Fin 136 × Bool,
      if (semBPatternKey (semBEndpointPattern p.1 p.2)).1=g then
        absQM31 (arrayAt s.high (semBEndpointHigh p.1 p.2))*
          (absQM31 (arrayAt s.low (semBPatternKey (semBEndpointPattern p.1 p.2)).2.2)*
          absQM31 (arrayAt patterns (semBPatternKey (semBEndpointPattern p.1 p.2)).2.1)) else 0 := by
  have cells (c : Fin 43) : semBScratchAbs scratch (60+c.val)=∑ p : Fin 136 × Bool,
      if semBEndpointPattern p.1 p.2=c then absQM31 (arrayAt s.high (semBEndpointHigh p.1 p.2)) else 0 := by
    rw [hs c,semB_tensor_pattern_cell]
    exact semB_pair_sum (fun i side => if semBEndpointPattern i side=c then
      absQM31 (arrayAt s.high (semBEndpointHigh i side)) else 0)
  rw [semB_tensor_pattern_local_sum]
  simp_rw [cells,mul_assoc]
  exact semB_finite_scatter (fun p : Fin 136 × Bool => semBEndpointPattern p.1 p.2)
    (fun c => (semBPatternKey c).1) g _ _

#check semB_tensor_pattern_local_sum
#print axioms semB_tensor_pattern_local_sum
#check semB_tensor_pattern_sum
#print axioms semB_tensor_pattern_sum
end AspisRefine.Semantic
