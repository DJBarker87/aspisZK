import AspisSemBTensorOuter
import AspisSemBCopyTagData
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_copy_terminal
attribute [local irreducible] semBTagCoordinate semBTagLink semBTagSide semBTagPosition

theorem semB_tensor_group_interval (c : Fin 30) (g : Fin 4) :
    (semBTensorGroupOffset ⟨g.val,by omega⟩≤c.val ∧ c.val<semBTensorGroupOffset ⟨g.val+1,by omega⟩) ↔
      (semBGroupKey c).1=g := by
  fin_cases g <;> fin_cases c <;> decide +kernel

theorem semB_tag_offsets_strict : StrictMono semBTagOffset := by decide +kernel

theorem semB_tag_interval (i : Fin 272) (c : Fin 30) :
    (semBTagOffset ⟨c.val,by omega⟩ ≤ i.val ∧ i.val<semBTagOffset ⟨c.val+1,by omega⟩) ↔
      semBTagCoordinate i=c := by
  have reg := (semB_tag_registry i).2.2.2.2
  constructor
  · intro h
    apply Fin.ext
    have hi := (semBTagCoordinate i).isLt
    by_contra hn
    rcases Nat.lt_or_gt_of_ne hn with lt | gt
    · have le : (⟨(semBTagCoordinate i).val+1,by omega⟩ : Fin 31)≤⟨c.val,by omega⟩ := by change (semBTagCoordinate i).val+1≤c.val; omega
      have mono := semB_tag_offsets_strict.monotone le
      omega
    · have le : (⟨c.val+1,by omega⟩ : Fin 31)≤⟨(semBTagCoordinate i).val,by omega⟩ := by change c.val+1≤(semBTagCoordinate i).val; omega
      have mono := semB_tag_offsets_strict.monotone le
      omega
  · intro h
    simpa only [h] using reg

theorem semB_tag_pair_right_inverse (i : Fin 136) (side : Bool) :
    (semBTagLink (semBTagPosition i side),semBTagSide (semBTagPosition i side))=(i,side) := by
  cases side <;> fin_cases i <;> decide +kernel

def semBTagPairEquiv : Fin 272 ≃ Fin 136 × Bool where
  toFun i := (semBTagLink i,semBTagSide i)
  invFun p := semBTagPosition p.1 p.2
  left_inv := semB_tag_pair_left_inverse
  right_inv p := semB_tag_pair_right_inverse p.1 p.2

#check semB_tensor_group_interval
#print axioms semB_tensor_group_interval
#check semB_tag_offsets_strict
#print axioms semB_tag_offsets_strict
#check semB_tag_interval
#print axioms semB_tag_interval
#check semB_tag_pair_right_inverse
#print axioms semB_tag_pair_right_inverse
end AspisRefine.Semantic
