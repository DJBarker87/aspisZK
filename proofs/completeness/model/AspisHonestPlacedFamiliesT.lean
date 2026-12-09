import AspisHonestPlacedCopiesT
import AspisHonestPlacedHashCopiesT
import AspisHonestPlacedFamiliesG

/-! W1 for private transfers, step 6: the value, path and asset families on the placed trace of
a general transfer (`HonestSpend.DataT`). Value and path transfer from the linked trace through
`late_readT`. The asset family's three cells are hash-chain absorptions: (1, 44) the input
chain's asset, (1, 508) the change chain's, and the transfer cell (1, 460) = row 28*16+12,
lane 1, the recipient chain's chunk-1 asset (`asset_cellsT`). The withdrawal-amount clause does
not apply to a transfer. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestPlacedFamilies
open R0P AspisR1 HonestDigestPlacement
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

section transfer
variable (g : HonestSpend.DataT)

theorem value_holdsT : Holds valueFamily (HonestSpend.statementT g) (traceT g) := by
  have hv := (value_holds_rows_iff _ _).mp (HonestLinkedTrace.value_holdsT g)
  rw [value_holds_rows_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb
    have he : rowOpenings (traceT g) b = rowOpenings (HonestLinkedTrace.traceT g) b := by
      rcases hb with rfl | rfl | rfl
      all_goals
        unfold rowOpenings
        congr 1 <;> funext c <;> apply late_readT <;> decide
    rw [he]
    exact hv.1 b hb
  · have he : rowOpenings (traceT g) 1014 = rowOpenings (HonestLinkedTrace.traceT g) 1014 := by
      unfold rowOpenings
      congr 1 <;> funext c <;> apply late_readT <;> decide
    rw [he]
    exact hv.2.1
  · simpa only [late_readT g 0 1014 (by decide), late_readT g 1 1014 (by decide),
      late_readT g 2 1014 (by decide)] using hv.2.2.1
  · simpa only [late_readT g 0 1015 (by decide), late_readT g 1 1015 (by decide)] using hv.2.2.2

theorem path_holdsT : Holds pathFamily (HonestSpend.statementT g) (traceT g) := by
  have hl : Holds pathFamily (HonestSpend.statementT g) (HonestLinkedTrace.traceT g) :=
    HonestMembershipTrace.path_holds (HonestSpend.statementT g)
      (HonestLinkedTrace.innerT g) (HonestSpend.inputCommitmentF g.d g.f g.v) g.path
  have hp := (path_holds_iff _ _).mp hl
  rw [path_holds_iff]
  intro b hb
  have hr (c : Fin 29) := late_readT g c b hb.1
  have hs (c : Fin 29) : traceT g c (succRow b) = HonestLinkedTrace.traceT g c (succRow b) := by
    apply late_readT
    dsimp [succRow]
    have hv := b.isLt
    have hmod := hb.2.2
    omega
  simpa only [hr, hs] using hp b hb

theorem asset_cellsT : traceT g 1 44 = g.d.asset ∧ traceT g 1 508 = g.d.asset ∧
    traceT g 1 460 = g.d.asset := by
  have hi := congrFun ((input_readT g 1 12).trans (HonestHashChain.absorption_read _ _ _)) 1
  have hc := congrFun ((change_readT g 1 12).trans (HonestHashChain.absorption_read _ _ _)) 1
  have hr := congrFun ((recipient_readT g 1 12).trans (HonestHashChain.absorption_read _ _ _)) 1
  refine ⟨?_, ?_, ?_⟩
  · exact hi.trans (by simp [HonestHashChain.noteChunks])
  · exact hc.trans (by simp [HonestHashChain.noteChunks])
  · exact hr.trans (by simp [recipientChunksT, HonestHashChain.noteChunks])

theorem asset_holdsT : Holds assetFamily (HonestSpend.statementT g) (traceT g) := by
  rw [asset_holds_iff]
  refine ⟨(asset_cellsT g).1, (asset_cellsT g).2.1, fun _ => (asset_cellsT g).2.2, ?_⟩
  intro h
  change Variant.privateTransfer = Variant.withdrawal at h
  cases h

end transfer

#print axioms value_holdsT
#print axioms path_holdsT
#print axioms asset_cellsT
#print axioms asset_holdsT
end AspisRefine.HonestPlacedFamilies
