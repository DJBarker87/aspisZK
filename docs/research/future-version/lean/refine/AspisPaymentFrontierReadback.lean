import AspisPaymentFrontierImage
import Mathlib.Tactic.FinCases

set_option autoImplicit false
namespace AspisRefine.Payment.Codecs
open Aeneas Aeneas.Std AspisRefine.Pool

/-- A bounded read of a frontier splice is either in its new block or its frame. -/
theorem frontier_put_get (bytes : Array U8 688#usize) (node : Array U32 8#usize)
    (i k : Nat) (hk : k < 688) :
    (frontierPut bytes i node)[k]! =
      if k < 48+32*i then bytes[k]!
      else if k < 80+32*i then (digestEncoderBytes node).val[k-(48+32*i)]!
      else bytes[k]! := by
  have hb : bytes.length = 688 := by have := bytes.property; scalar_tac
  have hn : (digestEncoderBytes node).val.length = 32 := by
    have := (digestEncoderBytes node).property; scalar_tac
  change (bytes.setSlice! (48+32*i) (digestEncoderBytes node).val)[k]! = _
  split_ifs with hp hm
  · exact Array.setSlice!_getElem!_prefix _ _ _ _ hp
  · exact Array.setSlice!_getElem!_middle _ _ _ _ (by rw [hb,hn]; omega)
  · exact Array.setSlice!_getElem!_suffix _ _ _ _ (by rw [hn]; omega)

/-- All frontier writes preserve the first forty-eight bytes. -/
theorem frontier_image_prefix (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) (k : Nat) (hk : k < 48) :
    (frontierImage a bytes)[k]! = bytes[k]! := by
  simp (disch := omega) only [frontierImage,frontier_put_get,if_pos]

/-- Every node block reads back its own symbolic digest bytes after all twenty writes. -/
theorem frontier_image_node (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) (i : Fin 20) (j : Nat) (hj : j < 32) :
    (frontierImage a bytes)[48+32*i.val+j]! =
      (digestEncoderBytes (frontierAt a i)).val[j]! := by
  fin_cases i <;>
    simp (disch := omega) only [frontierImage,frontier_put_get,if_pos,if_neg,
      Nat.add_sub_cancel_left,Nat.add_sub_cancel]

#print axioms frontier_put_get
#print axioms frontier_image_prefix
#print axioms frontier_image_node
end AspisRefine.Payment.Codecs
