import AspisSemBRangeSum
import AspisSemBTensorLoop
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal
open scoped BigOperators
attribute [local irreducible] semBEndpointGroup semBEndpointPattern semBEndpointHigh semBModelLink semBTensorTerm semBTensorEndpointTerm

theorem semB_pair_sum (f : Fin 136 → Bool → QM31Exact) :
    (∑ i : Fin 136, (f i false+f i true))=∑ p : Fin 136 × Bool, f p.1 p.2 := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,add_comm]

theorem semB_tensor_suffix_sum (s : Selectors) (index : Nat) (variant : R0P.Variant) (n : Nat) :
    semBTensorSuffix s index variant 0 n=
      ∑ i : Fin 136, (semBTensorEndpointTerm s index variant i false n+semBTensorEndpointTerm s index variant i true n) := by
  have eq := semB_range_fin (semBTensorTerm s index variant n) 0 136 136 (by omega)
  simpa only [semBRange,semBTensorSuffix,Nat.sub_zero,Nat.zero_le,true_and,
    if_pos (Fin.isLt _),semBTensorTerm,dif_pos (Fin.isLt _)] using eq

theorem semB_tensor_weight_cell (s : Selectors) (index : Nat) (variant : R0P.Variant) (c : Fin 30) :
    semBTensorSuffix s index variant 0 (30+c.val)=
      ∑ i : Fin 136,
        ((if semBEndpointGroup i false=c then absQM31 (arrayAt s.high (semBEndpointHigh i false))*R0P.copyLinkWeight (semBModelLink i) index variant else 0)+
        (if semBEndpointGroup i true=c then absQM31 (arrayAt s.high (semBEndpointHigh i true))*R0P.copyLinkWeight (semBModelLink i) index variant else 0)) := by
  rw [semB_tensor_suffix_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have one (side : Bool) : semBTensorEndpointTerm s index variant i side (30+c.val)=
      if semBEndpointGroup i side=c then absQM31 (arrayAt s.high (semBEndpointHigh i side))*R0P.copyLinkWeight (semBModelLink i) index variant else 0 := by
    have hc := c.isLt
    have hg := (semBEndpointGroup i side).isLt
    have hp := (semBEndpointPattern i side).isLt
    have he : (30+c.val=30+(semBEndpointGroup i side).val) ↔ semBEndpointGroup i side=c := by
      simp only [Nat.add_left_cancel_iff,Fin.ext_iff,eq_comm]
    simp only [semBTensorEndpointTerm,he,if_neg (by omega : ¬30+c.val=60+(semBEndpointPattern i side).val),add_zero]
  rw [one,one]

theorem semB_tensor_pattern_cell (s : Selectors) (index : Nat) (variant : R0P.Variant) (c : Fin 43) :
    semBTensorSuffix s index variant 0 (60+c.val)=
      ∑ i : Fin 136,
        ((if semBEndpointPattern i false=c then absQM31 (arrayAt s.high (semBEndpointHigh i false)) else 0)+
        (if semBEndpointPattern i true=c then absQM31 (arrayAt s.high (semBEndpointHigh i true)) else 0)) := by
  rw [semB_tensor_suffix_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have one (side : Bool) : semBTensorEndpointTerm s index variant i side (60+c.val)=
      if semBEndpointPattern i side=c then absQM31 (arrayAt s.high (semBEndpointHigh i side)) else 0 := by
    have hc := c.isLt
    have hg := (semBEndpointGroup i side).isLt
    have hp := (semBEndpointPattern i side).isLt
    have he : (60+c.val=60+(semBEndpointPattern i side).val) ↔ semBEndpointPattern i side=c := by
      simp only [Nat.add_left_cancel_iff,Fin.ext_iff,eq_comm]
    simp only [semBTensorEndpointTerm,he,if_neg (by omega : ¬60+c.val=30+(semBEndpointGroup i side).val),zero_add]
  rw [one,one]

#check semB_pair_sum
#print axioms semB_pair_sum
#check semB_tensor_suffix_sum
#print axioms semB_tensor_suffix_sum
#check semB_tensor_weight_cell
#print axioms semB_tensor_weight_cell
#check semB_tensor_pattern_cell
#print axioms semB_tensor_pattern_cell
end AspisRefine.Semantic
