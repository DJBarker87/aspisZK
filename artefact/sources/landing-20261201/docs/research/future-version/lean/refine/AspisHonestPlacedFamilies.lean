import AspisHonestPlacedCopies
import AspisHonestPlacedHashCopies

/-! Remaining local production families on the actual placed trace.
Hash recurrences and permutations are kept symbolic. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestPlacedFamilies
open R0P AspisR1 HonestDigestPlacement
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

theorem value_holds (d : HonestSpend.Data) :
    Holds valueFamily (HonestSpend.statement d) (trace d) := by
  have hv := (value_holds_rows_iff _ _).mp (HonestLinkedTrace.value_holds d)
  rw [value_holds_rows_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb
    have he : rowOpenings (trace d) b = rowOpenings (HonestLinkedTrace.trace d) b := by
      rcases hb with rfl | rfl | rfl
      all_goals
        unfold rowOpenings
        congr 1 <;> funext c <;> apply late_read <;> decide
    rw [he]
    exact hv.1 b hb
  · have he : rowOpenings (trace d) 1014 = rowOpenings (HonestLinkedTrace.trace d) 1014 := by
      unfold rowOpenings
      congr 1 <;> funext c <;> apply late_read <;> decide
    rw [he]
    exact hv.2.1
  · simpa only [late_read d 0 1014 (by decide), late_read d 1 1014 (by decide),
      late_read d 2 1014 (by decide)] using hv.2.2.1
  · simpa only [late_read d 0 1015 (by decide), late_read d 1 1015 (by decide)] using hv.2.2.2

theorem path_holds (d : HonestSpend.Data) :
    Holds pathFamily (HonestSpend.statement d) (trace d) := by
  have hp := (path_holds_iff _ _).mp (HonestLinkedTrace.six_families d).2.1
  rw [path_holds_iff]
  intro b hb
  have hr (c : Fin 29) := late_read d c b hb.1
  have hs (c : Fin 29) : trace d c (succRow b) = HonestLinkedTrace.trace d c (succRow b) := by
    apply late_read
    dsimp [succRow]
    have hv := b.isLt
    have hmod := hb.2.2
    omega
  simpa only [hr, hs] using hp b hb

theorem asset_cells (d : HonestSpend.Data) :
    trace d 1 44 = d.asset ∧ trace d 1 508 = d.asset := by
  have hi := congrFun ((input_read d 1 12).trans (HonestHashChain.absorption_read _ _ _)) 1
  have hc := congrFun ((change_read d 1 12).trans (HonestHashChain.absorption_read _ _ _)) 1
  constructor
  · exact hi.trans (by simp [HonestHashChain.noteChunks])
  · exact hc.trans (by simp [HonestHashChain.noteChunks])

theorem asset_holds (d : HonestSpend.Data) :
    Holds assetFamily (HonestSpend.statement d) (trace d) := by
  rw [asset_holds_iff]
  refine ⟨(asset_cells d).1, (asset_cells d).2, ?_, ?_⟩
  · intro h
    change Variant.withdrawal = Variant.privateTransfer at h
    cases h
  · intro _ amount hr
    change some 1 = some amount at hr
    have he : amount = 1 := (Option.some.inj hr).symm
    subst amount
    rw [late_read _ _ _ (by decide), HonestLinkedTrace.late_read _ _ _ (by decide)]
    simp [HonestValueTrace.putValues]

#print axioms value_holds
#print axioms path_holds
#print axioms asset_cells
#print axioms asset_holds
end AspisRefine.HonestPlacedFamilies
