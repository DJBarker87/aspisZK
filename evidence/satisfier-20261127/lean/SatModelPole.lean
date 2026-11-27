import SatPoleCore
import SatSparsePole
import SatPaymentReadback

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.Satisfier.Pole
open PTOP.ComposeCheckZero
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
attribute [local irreducible] R0P.copyLinks
variable {K : Type} [Field K]

theorem tagSlot_filter (ep : R0P.CopyLink → R0P.CopyEndpoint) (k : Fin 2) :
    tagSlot (F := K) ep 44 k =
      ((R0P.copyLinks.filter (SparsePole.matchKey ep k)).map (fun l => (l.tag : K))).sum := by
  unfold tagSlot
  calc
    _ = (R0P.copyLinks.map (fun l => if SparsePole.matchKey ep k l then (l.tag : K) else 0)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro l _
      by_cases h : ((ep l).row,(ep l).slot) = ((44 : Fin 1024),k) <;>
        simp [endpointKey,SparsePole.matchKey,h]
    _ = _ := Sparse.sum_filter _ _ _


theorem weightSlot_filter (pub : R0P.Public K) (ep : R0P.CopyLink → R0P.CopyEndpoint) (k : Fin 2) :
    weightSlot pub ep 44 k =
      ((R0P.copyLinks.filter (SparsePole.matchKey ep k)).map
        (fun l => R0P.copyLinkWeight (K := K) l pub.nextPairIndex pub.variant)).sum := by
  unfold weightSlot
  calc
    _ = (R0P.copyLinks.map (fun l => if SparsePole.matchKey ep k l then
      R0P.copyLinkWeight (K := K) l pub.nextPairIndex pub.variant else 0)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro l _
      by_cases h : ((ep l).row,(ep l).slot) = ((44 : Fin 1024),k) <;>
        simp [endpointKey,SparsePole.matchKey,h]
    _ = _ := Sparse.sum_filter _ _ _


/-- Actual selected registry row 44, with its two producer slots. -/
theorem tagRow44 : tagRow (copyPub 0 .privateTransfer : R0P.Public K) 44 =
    ⟨![((1124073481 : Nat) : K),((1124073483 : Nat) : K)],![1,1],![0,0],![0,0]⟩ := by
  have extRow (x y : R0P.CopyRowExtension K)
      (a : ∀ i, x.producerValues i = y.producerValues i)
      (b : ∀ i, x.producerWeights i = y.producerWeights i)
      (c : ∀ i, x.consumerValues i = y.consumerValues i)
      (d : ∀ i, x.consumerWeights i = y.consumerWeights i) : x = y := by
    cases x; cases y
    cases funext a; cases funext b; cases funext c; cases funext d
    rfl
  apply extRow
  · intro i
    fin_cases i
    · change tagSlot (F := K) R0P.CopyLink.producer 44 0 = ((1124073481 : Nat) : K)
      rw [tagSlot_filter,SparsePole.producer0]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,R0P.copyLinkWeight]
    · change tagSlot (F := K) R0P.CopyLink.producer 44 1 = ((1124073483 : Nat) : K)
      rw [tagSlot_filter,SparsePole.producer1]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,R0P.copyLinkWeight]
  · intro i
    fin_cases i
    · change weightSlot (copyPub 0 .privateTransfer : R0P.Public K) R0P.CopyLink.producer 44 0 = 1
      rw [weightSlot_filter,SparsePole.producer0]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,R0P.copyLinkWeight]
    · change weightSlot (copyPub 0 .privateTransfer : R0P.Public K) R0P.CopyLink.producer 44 1 = 1
      rw [weightSlot_filter,SparsePole.producer1]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,R0P.copyLinkWeight]
  · intro i
    fin_cases i
    · change tagSlot (F := K) R0P.CopyLink.consumer 44 0 = 0
      rw [tagSlot_filter,SparsePole.consumer0]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,R0P.copyLinkWeight]
    · change tagSlot (F := K) R0P.CopyLink.consumer 44 1 = 0
      rw [tagSlot_filter,SparsePole.consumer1]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,R0P.copyLinkWeight]
  · intro i
    fin_cases i
    · change weightSlot (copyPub 0 .privateTransfer : R0P.Public K) R0P.CopyLink.consumer 44 0 = 0
      rw [weightSlot_filter,SparsePole.consumer0]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,R0P.copyLinkWeight]
    · change weightSlot (copyPub 0 .privateTransfer : R0P.Public K) R0P.CopyLink.consumer 44 1 = 0
      rw [weightSlot_filter,SparsePole.consumer1]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,R0P.copyLinkWeight]

theorem tag_gap : ((1124073483 : Nat) : K) = ((1124073481 : Nat) : K)+2 := by
  have h : (1124073483 : Nat) = 1124073481+2 := by omega
  calc
    ((1124073483 : Nat) : K) = ((1124073481+2 : Nat) : K) := congrArg (fun n : Nat => (n : K)) h
    _ = ((1124073481 : Nat) : K)+((2 : Nat) : K) := Nat.cast_add _ _
    _ = ((1124073481 : Nat) : K)+2 := rfl

/-- Exact model-row residual. This is not yet a material_cube counterexample. -/
theorem actual_row_residual (o : Fin 16 → K) (helper : K) :
    R0P.copyResidual
      (PTOP.TraceReadDecomposeP.accumulated o (R0P.copySelectors (R0P.rowSel 44))
        0 0 .privateTransfer) helper ((1124073481 : Nat) : K) =
      2*((1124073481 : Nat) : K)^2 := by
  rw [accumulated_zero,tagRow44,tag_gap]
  exact producer_pole_residual _ _

#print axioms tagRow44
#print axioms actual_row_residual
end PTOP.Satisfier.Pole
end
