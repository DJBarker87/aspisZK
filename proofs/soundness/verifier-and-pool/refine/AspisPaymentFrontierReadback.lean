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

/-- A write preserves every byte strictly before its block. -/
theorem frontier_put_before (bytes : Array U8 688#usize) (node : Array U32 8#usize)
    (i k : Nat) (hk : k < 48+32*i) :
    (frontierPut bytes i node)[k]! = bytes[k]! := by
  change (bytes.setSlice! (48+32*i) (digestEncoderBytes node).val)[k]! = _
  exact Array.setSlice!_getElem!_prefix _ _ _ _ hk

/-- A bounded block writes exactly its symbolic digest image. -/
theorem frontier_put_node (bytes : Array U8 688#usize) (node : Array U32 8#usize)
    (i j : Nat) (hi : i < 20) (hj : j < 32) :
    (frontierPut bytes i node)[48+32*i+j]! = (digestEncoderBytes node).val[j]! := by
  have hb : bytes.length = 688 := by have := bytes.property; scalar_tac
  have hn : (digestEncoderBytes node).val.length = 32 := by
    have := (digestEncoderBytes node).property; scalar_tac
  change (bytes.setSlice! (48+32*i) (digestEncoderBytes node).val)[48+32*i+j]! = _
  have h := Array.setSlice!_getElem!_middle bytes (digestEncoderBytes node).val
    (48+32*i) (48+32*i+j) (by rw [hb,hn]; omega)
  simpa only [Nat.add_sub_cancel_left] using h

attribute [local irreducible] frontierPut frontierImage frontierAt AspisRefine.Pool.digestEncoderBytes

/-- All twenty writes preserve the first forty-eight bytes. -/
theorem frontier_image_prefix (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) (k : Nat) (hk : k < 48) :
    (frontierImage a bytes)[k]! = bytes[k]! := by
  unfold frontierImage
  rewrite [frontier_put_before _ _ 19 k (by omega)]
  rewrite [frontier_put_before _ _ 18 k (by omega)]
  rewrite [frontier_put_before _ _ 17 k (by omega)]
  rewrite [frontier_put_before _ _ 16 k (by omega)]
  rewrite [frontier_put_before _ _ 15 k (by omega)]
  rewrite [frontier_put_before _ _ 14 k (by omega)]
  rewrite [frontier_put_before _ _ 13 k (by omega)]
  rewrite [frontier_put_before _ _ 12 k (by omega)]
  rewrite [frontier_put_before _ _ 11 k (by omega)]
  rewrite [frontier_put_before _ _ 10 k (by omega)]
  rewrite [frontier_put_before _ _ 9 k (by omega)]
  rewrite [frontier_put_before _ _ 8 k (by omega)]
  rewrite [frontier_put_before _ _ 7 k (by omega)]
  rewrite [frontier_put_before _ _ 6 k (by omega)]
  rewrite [frontier_put_before _ _ 5 k (by omega)]
  rewrite [frontier_put_before _ _ 4 k (by omega)]
  rewrite [frontier_put_before _ _ 3 k (by omega)]
  rewrite [frontier_put_before _ _ 2 k (by omega)]
  rewrite [frontier_put_before _ _ 1 k (by omega)]
  rewrite [frontier_put_before _ _ 0 k (by omega)]
  rfl

/-- Each node reads back its own symbolic image after the later disjoint writes. -/
theorem frontier_image_node (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) (i : Fin 20) (j : Nat) (hj : j < 32) :
    (frontierImage a bytes)[48+32*i.val+j]! =
      (digestEncoderBytes (frontierAt a i)).val[j]! := by
  fin_cases i
  · change (frontierImage a bytes)[48+32*0+j]! =
        (digestEncoderBytes (frontierAt a 0)).val[j]!
    unfold frontierImage
    rewrite [frontier_put_before _ _ 19 _ (by omega)]
    rewrite [frontier_put_before _ _ 18 _ (by omega)]
    rewrite [frontier_put_before _ _ 17 _ (by omega)]
    rewrite [frontier_put_before _ _ 16 _ (by omega)]
    rewrite [frontier_put_before _ _ 15 _ (by omega)]
    rewrite [frontier_put_before _ _ 14 _ (by omega)]
    rewrite [frontier_put_before _ _ 13 _ (by omega)]
    rewrite [frontier_put_before _ _ 12 _ (by omega)]
    rewrite [frontier_put_before _ _ 11 _ (by omega)]
    rewrite [frontier_put_before _ _ 10 _ (by omega)]
    rewrite [frontier_put_before _ _ 9 _ (by omega)]
    rewrite [frontier_put_before _ _ 8 _ (by omega)]
    rewrite [frontier_put_before _ _ 7 _ (by omega)]
    rewrite [frontier_put_before _ _ 6 _ (by omega)]
    rewrite [frontier_put_before _ _ 5 _ (by omega)]
    rewrite [frontier_put_before _ _ 4 _ (by omega)]
    rewrite [frontier_put_before _ _ 3 _ (by omega)]
    rewrite [frontier_put_before _ _ 2 _ (by omega)]
    rewrite [frontier_put_before _ _ 1 _ (by omega)]
    exact frontier_put_node _ _ 0 j (by omega) hj
  · change (frontierImage a bytes)[48+32*1+j]! =
        (digestEncoderBytes (frontierAt a 1)).val[j]!
    unfold frontierImage
    rewrite [frontier_put_before _ _ 19 _ (by omega)]
    rewrite [frontier_put_before _ _ 18 _ (by omega)]
    rewrite [frontier_put_before _ _ 17 _ (by omega)]
    rewrite [frontier_put_before _ _ 16 _ (by omega)]
    rewrite [frontier_put_before _ _ 15 _ (by omega)]
    rewrite [frontier_put_before _ _ 14 _ (by omega)]
    rewrite [frontier_put_before _ _ 13 _ (by omega)]
    rewrite [frontier_put_before _ _ 12 _ (by omega)]
    rewrite [frontier_put_before _ _ 11 _ (by omega)]
    rewrite [frontier_put_before _ _ 10 _ (by omega)]
    rewrite [frontier_put_before _ _ 9 _ (by omega)]
    rewrite [frontier_put_before _ _ 8 _ (by omega)]
    rewrite [frontier_put_before _ _ 7 _ (by omega)]
    rewrite [frontier_put_before _ _ 6 _ (by omega)]
    rewrite [frontier_put_before _ _ 5 _ (by omega)]
    rewrite [frontier_put_before _ _ 4 _ (by omega)]
    rewrite [frontier_put_before _ _ 3 _ (by omega)]
    rewrite [frontier_put_before _ _ 2 _ (by omega)]
    exact frontier_put_node _ _ 1 j (by omega) hj
  · change (frontierImage a bytes)[48+32*2+j]! =
        (digestEncoderBytes (frontierAt a 2)).val[j]!
    unfold frontierImage
    rewrite [frontier_put_before _ _ 19 _ (by omega)]
    rewrite [frontier_put_before _ _ 18 _ (by omega)]
    rewrite [frontier_put_before _ _ 17 _ (by omega)]
    rewrite [frontier_put_before _ _ 16 _ (by omega)]
    rewrite [frontier_put_before _ _ 15 _ (by omega)]
    rewrite [frontier_put_before _ _ 14 _ (by omega)]
    rewrite [frontier_put_before _ _ 13 _ (by omega)]
    rewrite [frontier_put_before _ _ 12 _ (by omega)]
    rewrite [frontier_put_before _ _ 11 _ (by omega)]
    rewrite [frontier_put_before _ _ 10 _ (by omega)]
    rewrite [frontier_put_before _ _ 9 _ (by omega)]
    rewrite [frontier_put_before _ _ 8 _ (by omega)]
    rewrite [frontier_put_before _ _ 7 _ (by omega)]
    rewrite [frontier_put_before _ _ 6 _ (by omega)]
    rewrite [frontier_put_before _ _ 5 _ (by omega)]
    rewrite [frontier_put_before _ _ 4 _ (by omega)]
    rewrite [frontier_put_before _ _ 3 _ (by omega)]
    exact frontier_put_node _ _ 2 j (by omega) hj
  · change (frontierImage a bytes)[48+32*3+j]! =
        (digestEncoderBytes (frontierAt a 3)).val[j]!
    unfold frontierImage
    rewrite [frontier_put_before _ _ 19 _ (by omega)]
    rewrite [frontier_put_before _ _ 18 _ (by omega)]
    rewrite [frontier_put_before _ _ 17 _ (by omega)]
    rewrite [frontier_put_before _ _ 16 _ (by omega)]
    rewrite [frontier_put_before _ _ 15 _ (by omega)]
    rewrite [frontier_put_before _ _ 14 _ (by omega)]
    rewrite [frontier_put_before _ _ 13 _ (by omega)]
    rewrite [frontier_put_before _ _ 12 _ (by omega)]
    rewrite [frontier_put_before _ _ 11 _ (by omega)]
    rewrite [frontier_put_before _ _ 10 _ (by omega)]
    rewrite [frontier_put_before _ _ 9 _ (by omega)]
    rewrite [frontier_put_before _ _ 8 _ (by omega)]
    rewrite [frontier_put_before _ _ 7 _ (by omega)]
    rewrite [frontier_put_before _ _ 6 _ (by omega)]
    rewrite [frontier_put_before _ _ 5 _ (by omega)]
    rewrite [frontier_put_before _ _ 4 _ (by omega)]
    exact frontier_put_node _ _ 3 j (by omega) hj
  · change (frontierImage a bytes)[48+32*4+j]! =
        (digestEncoderBytes (frontierAt a 4)).val[j]!
    unfold frontierImage
    rewrite [frontier_put_before _ _ 19 _ (by omega)]
    rewrite [frontier_put_before _ _ 18 _ (by omega)]
    rewrite [frontier_put_before _ _ 17 _ (by omega)]
    rewrite [frontier_put_before _ _ 16 _ (by omega)]
    rewrite [frontier_put_before _ _ 15 _ (by omega)]
    rewrite [frontier_put_before _ _ 14 _ (by omega)]
    rewrite [frontier_put_before _ _ 13 _ (by omega)]
    rewrite [frontier_put_before _ _ 12 _ (by omega)]
    rewrite [frontier_put_before _ _ 11 _ (by omega)]
    rewrite [frontier_put_before _ _ 10 _ (by omega)]
    rewrite [frontier_put_before _ _ 9 _ (by omega)]
    rewrite [frontier_put_before _ _ 8 _ (by omega)]
    rewrite [frontier_put_before _ _ 7 _ (by omega)]
    rewrite [frontier_put_before _ _ 6 _ (by omega)]
    rewrite [frontier_put_before _ _ 5 _ (by omega)]
    exact frontier_put_node _ _ 4 j (by omega) hj
  · change (frontierImage a bytes)[48+32*5+j]! =
        (digestEncoderBytes (frontierAt a 5)).val[j]!
    unfold frontierImage
    rewrite [frontier_put_before _ _ 19 _ (by omega)]
    rewrite [frontier_put_before _ _ 18 _ (by omega)]
    rewrite [frontier_put_before _ _ 17 _ (by omega)]
    rewrite [frontier_put_before _ _ 16 _ (by omega)]
    rewrite [frontier_put_before _ _ 15 _ (by omega)]
    rewrite [frontier_put_before _ _ 14 _ (by omega)]
    rewrite [frontier_put_before _ _ 13 _ (by omega)]
    rewrite [frontier_put_before _ _ 12 _ (by omega)]
    rewrite [frontier_put_before _ _ 11 _ (by omega)]
    rewrite [frontier_put_before _ _ 10 _ (by omega)]
    rewrite [frontier_put_before _ _ 9 _ (by omega)]
    rewrite [frontier_put_before _ _ 8 _ (by omega)]
    rewrite [frontier_put_before _ _ 7 _ (by omega)]
    rewrite [frontier_put_before _ _ 6 _ (by omega)]
    exact frontier_put_node _ _ 5 j (by omega) hj
  · change (frontierImage a bytes)[48+32*6+j]! =
        (digestEncoderBytes (frontierAt a 6)).val[j]!
    unfold frontierImage
    rewrite [frontier_put_before _ _ 19 _ (by omega)]
    rewrite [frontier_put_before _ _ 18 _ (by omega)]
    rewrite [frontier_put_before _ _ 17 _ (by omega)]
    rewrite [frontier_put_before _ _ 16 _ (by omega)]
    rewrite [frontier_put_before _ _ 15 _ (by omega)]
    rewrite [frontier_put_before _ _ 14 _ (by omega)]
    rewrite [frontier_put_before _ _ 13 _ (by omega)]
    rewrite [frontier_put_before _ _ 12 _ (by omega)]
    rewrite [frontier_put_before _ _ 11 _ (by omega)]
    rewrite [frontier_put_before _ _ 10 _ (by omega)]
    rewrite [frontier_put_before _ _ 9 _ (by omega)]
    rewrite [frontier_put_before _ _ 8 _ (by omega)]
    rewrite [frontier_put_before _ _ 7 _ (by omega)]
    exact frontier_put_node _ _ 6 j (by omega) hj
  · change (frontierImage a bytes)[48+32*7+j]! =
        (digestEncoderBytes (frontierAt a 7)).val[j]!
    unfold frontierImage
    rewrite [frontier_put_before _ _ 19 _ (by omega)]
    rewrite [frontier_put_before _ _ 18 _ (by omega)]
    rewrite [frontier_put_before _ _ 17 _ (by omega)]
    rewrite [frontier_put_before _ _ 16 _ (by omega)]
    rewrite [frontier_put_before _ _ 15 _ (by omega)]
    rewrite [frontier_put_before _ _ 14 _ (by omega)]
    rewrite [frontier_put_before _ _ 13 _ (by omega)]
    rewrite [frontier_put_before _ _ 12 _ (by omega)]
    rewrite [frontier_put_before _ _ 11 _ (by omega)]
    rewrite [frontier_put_before _ _ 10 _ (by omega)]
    rewrite [frontier_put_before _ _ 9 _ (by omega)]
    rewrite [frontier_put_before _ _ 8 _ (by omega)]
    exact frontier_put_node _ _ 7 j (by omega) hj
  · change (frontierImage a bytes)[48+32*8+j]! =
        (digestEncoderBytes (frontierAt a 8)).val[j]!
    unfold frontierImage
    rewrite [frontier_put_before _ _ 19 _ (by omega)]
    rewrite [frontier_put_before _ _ 18 _ (by omega)]
    rewrite [frontier_put_before _ _ 17 _ (by omega)]
    rewrite [frontier_put_before _ _ 16 _ (by omega)]
    rewrite [frontier_put_before _ _ 15 _ (by omega)]
    rewrite [frontier_put_before _ _ 14 _ (by omega)]
    rewrite [frontier_put_before _ _ 13 _ (by omega)]
    rewrite [frontier_put_before _ _ 12 _ (by omega)]
    rewrite [frontier_put_before _ _ 11 _ (by omega)]
    rewrite [frontier_put_before _ _ 10 _ (by omega)]
    rewrite [frontier_put_before _ _ 9 _ (by omega)]
    exact frontier_put_node _ _ 8 j (by omega) hj
  · change (frontierImage a bytes)[48+32*9+j]! =
        (digestEncoderBytes (frontierAt a 9)).val[j]!
    unfold frontierImage
    rewrite [frontier_put_before _ _ 19 _ (by omega)]
    rewrite [frontier_put_before _ _ 18 _ (by omega)]
    rewrite [frontier_put_before _ _ 17 _ (by omega)]
    rewrite [frontier_put_before _ _ 16 _ (by omega)]
    rewrite [frontier_put_before _ _ 15 _ (by omega)]
    rewrite [frontier_put_before _ _ 14 _ (by omega)]
    rewrite [frontier_put_before _ _ 13 _ (by omega)]
    rewrite [frontier_put_before _ _ 12 _ (by omega)]
    rewrite [frontier_put_before _ _ 11 _ (by omega)]
    rewrite [frontier_put_before _ _ 10 _ (by omega)]
    exact frontier_put_node _ _ 9 j (by omega) hj
  · change (frontierImage a bytes)[48+32*10+j]! =
        (digestEncoderBytes (frontierAt a 10)).val[j]!
    unfold frontierImage
    rewrite [frontier_put_before _ _ 19 _ (by omega)]
    rewrite [frontier_put_before _ _ 18 _ (by omega)]
    rewrite [frontier_put_before _ _ 17 _ (by omega)]
    rewrite [frontier_put_before _ _ 16 _ (by omega)]
    rewrite [frontier_put_before _ _ 15 _ (by omega)]
    rewrite [frontier_put_before _ _ 14 _ (by omega)]
    rewrite [frontier_put_before _ _ 13 _ (by omega)]
    rewrite [frontier_put_before _ _ 12 _ (by omega)]
    rewrite [frontier_put_before _ _ 11 _ (by omega)]
    exact frontier_put_node _ _ 10 j (by omega) hj
  · change (frontierImage a bytes)[48+32*11+j]! =
        (digestEncoderBytes (frontierAt a 11)).val[j]!
    unfold frontierImage
    rewrite [frontier_put_before _ _ 19 _ (by omega)]
    rewrite [frontier_put_before _ _ 18 _ (by omega)]
    rewrite [frontier_put_before _ _ 17 _ (by omega)]
    rewrite [frontier_put_before _ _ 16 _ (by omega)]
    rewrite [frontier_put_before _ _ 15 _ (by omega)]
    rewrite [frontier_put_before _ _ 14 _ (by omega)]
    rewrite [frontier_put_before _ _ 13 _ (by omega)]
    rewrite [frontier_put_before _ _ 12 _ (by omega)]
    exact frontier_put_node _ _ 11 j (by omega) hj
  · change (frontierImage a bytes)[48+32*12+j]! =
        (digestEncoderBytes (frontierAt a 12)).val[j]!
    unfold frontierImage
    rewrite [frontier_put_before _ _ 19 _ (by omega)]
    rewrite [frontier_put_before _ _ 18 _ (by omega)]
    rewrite [frontier_put_before _ _ 17 _ (by omega)]
    rewrite [frontier_put_before _ _ 16 _ (by omega)]
    rewrite [frontier_put_before _ _ 15 _ (by omega)]
    rewrite [frontier_put_before _ _ 14 _ (by omega)]
    rewrite [frontier_put_before _ _ 13 _ (by omega)]
    exact frontier_put_node _ _ 12 j (by omega) hj
  · change (frontierImage a bytes)[48+32*13+j]! =
        (digestEncoderBytes (frontierAt a 13)).val[j]!
    unfold frontierImage
    rewrite [frontier_put_before _ _ 19 _ (by omega)]
    rewrite [frontier_put_before _ _ 18 _ (by omega)]
    rewrite [frontier_put_before _ _ 17 _ (by omega)]
    rewrite [frontier_put_before _ _ 16 _ (by omega)]
    rewrite [frontier_put_before _ _ 15 _ (by omega)]
    rewrite [frontier_put_before _ _ 14 _ (by omega)]
    exact frontier_put_node _ _ 13 j (by omega) hj
  · change (frontierImage a bytes)[48+32*14+j]! =
        (digestEncoderBytes (frontierAt a 14)).val[j]!
    unfold frontierImage
    rewrite [frontier_put_before _ _ 19 _ (by omega)]
    rewrite [frontier_put_before _ _ 18 _ (by omega)]
    rewrite [frontier_put_before _ _ 17 _ (by omega)]
    rewrite [frontier_put_before _ _ 16 _ (by omega)]
    rewrite [frontier_put_before _ _ 15 _ (by omega)]
    exact frontier_put_node _ _ 14 j (by omega) hj
  · change (frontierImage a bytes)[48+32*15+j]! =
        (digestEncoderBytes (frontierAt a 15)).val[j]!
    unfold frontierImage
    rewrite [frontier_put_before _ _ 19 _ (by omega)]
    rewrite [frontier_put_before _ _ 18 _ (by omega)]
    rewrite [frontier_put_before _ _ 17 _ (by omega)]
    rewrite [frontier_put_before _ _ 16 _ (by omega)]
    exact frontier_put_node _ _ 15 j (by omega) hj
  · change (frontierImage a bytes)[48+32*16+j]! =
        (digestEncoderBytes (frontierAt a 16)).val[j]!
    unfold frontierImage
    rewrite [frontier_put_before _ _ 19 _ (by omega)]
    rewrite [frontier_put_before _ _ 18 _ (by omega)]
    rewrite [frontier_put_before _ _ 17 _ (by omega)]
    exact frontier_put_node _ _ 16 j (by omega) hj
  · change (frontierImage a bytes)[48+32*17+j]! =
        (digestEncoderBytes (frontierAt a 17)).val[j]!
    unfold frontierImage
    rewrite [frontier_put_before _ _ 19 _ (by omega)]
    rewrite [frontier_put_before _ _ 18 _ (by omega)]
    exact frontier_put_node _ _ 17 j (by omega) hj
  · change (frontierImage a bytes)[48+32*18+j]! =
        (digestEncoderBytes (frontierAt a 18)).val[j]!
    unfold frontierImage
    rewrite [frontier_put_before _ _ 19 _ (by omega)]
    exact frontier_put_node _ _ 18 j (by omega) hj
  · change (frontierImage a bytes)[48+32*19+j]! =
        (digestEncoderBytes (frontierAt a 19)).val[j]!
    unfold frontierImage
    exact frontier_put_node _ _ 19 j (by omega) hj


/-- All header subranges are preserved by the twenty disjoint frontier writes. -/
theorem frontier_image_header_slice (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) (lo hi : Nat) (hle : lo ≤ hi) (hhi : hi ≤ 48) :
    (frontierImage a bytes).val.slice lo hi = bytes.val.slice lo hi := by
  have hb : bytes.val.length = 688 := by have := bytes.property; scalar_tac
  have ho : (frontierImage a bytes).val.length = 688 := by
    have := (frontierImage a bytes).property; scalar_tac
  apply List.ext_getElem
  · simp only [List.slice_length,hb,ho]
  · intro j hj hj2
    have hjhi : lo+j < hi := by rw [List.slice_length,ho] at hj; omega
    have hp := frontier_image_prefix a bytes (lo+j) (by omega)
    simp only [Array.getElem!_Nat_eq] at hp
    have hs1 := List.getElem!_slice lo hi j (frontierImage a bytes).val (by omega)
    have hs2 := List.getElem!_slice lo hi j bytes.val (by omega)
    have he := hs1.trans (hp.trans hs2.symm)
    simpa only [getElem!_pos,hj,hj2] using he

#print axioms frontier_image_header_slice

/-- A whole bounded frontier block equals the node's symbolic encoded bytes. -/
theorem frontier_image_block (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) (i : Fin 20) :
    (frontierImage a bytes).val.slice (48+32*i.val) (80+32*i.val) =
      (digestEncoderBytes (frontierAt a i)).val := by
  have hb : (frontierImage a bytes).val.length = 688 := by
    have := (frontierImage a bytes).property; scalar_tac
  have hn : (digestEncoderBytes (frontierAt a i)).val.length = 32 := by
    have := (digestEncoderBytes (frontierAt a i)).property; scalar_tac
  apply List.ext_getElem
  · rw [List.slice_length,hb,hn]
    omega
  · intro j hj hj2
    have hj32 : j < 32 := by
      rw [List.slice_length,hb] at hj
      omega
    have hnode := frontier_image_node a bytes i j hj32
    simp only [Array.getElem!_Nat_eq] at hnode
    have he := (List.getElem!_slice (48+32*i.val) (80+32*i.val) j
      (frontierImage a bytes).val (by omega)).trans hnode
    simpa only [getElem!_pos, hj, hj2] using he

#print axioms frontier_image_block
#print axioms frontier_put_get
#print axioms frontier_put_before
#print axioms frontier_put_node
#print axioms frontier_image_prefix
#print axioms frontier_image_node
end AspisRefine.Payment.Codecs
