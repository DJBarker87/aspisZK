import AspisHonestPlacedCopiesG
import AspisHonestPlacedHashCopiesG

/-! W1 step 6: the value, path and asset families on the placed trace of a general withdrawal
(`HonestSpend.DataG`). Each transfers from the linked trace (`HonestLinkedTrace.six_familiesG`)
through `late_readG`; the asset cells are the hash-chain absorptions. Hash recurrences and
permutations stay symbolic. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestPlacedFamilies
open R0P AspisR1 HonestDigestPlacement
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

section general
variable (g : HonestSpend.DataG)

theorem value_holdsG : Holds valueFamily (HonestSpend.statementG g) (traceG g) := by
  have hv := (value_holds_rows_iff _ _).mp (HonestLinkedTrace.value_holdsG g)
  rw [value_holds_rows_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb
    have he : rowOpenings (traceG g) b = rowOpenings (HonestLinkedTrace.traceG g) b := by
      rcases hb with rfl | rfl | rfl
      all_goals
        unfold rowOpenings
        congr 1 <;> funext c <;> apply late_readG <;> decide
    rw [he]
    exact hv.1 b hb
  · have he : rowOpenings (traceG g) 1014 = rowOpenings (HonestLinkedTrace.traceG g) 1014 := by
      unfold rowOpenings
      congr 1 <;> funext c <;> apply late_readG <;> decide
    rw [he]
    exact hv.2.1
  · simpa only [late_readG g 0 1014 (by decide), late_readG g 1 1014 (by decide),
      late_readG g 2 1014 (by decide)] using hv.2.2.1
  · simpa only [late_readG g 0 1015 (by decide), late_readG g 1 1015 (by decide)] using hv.2.2.2

theorem path_holdsG : Holds pathFamily (HonestSpend.statementG g) (traceG g) := by
  have hp := (path_holds_iff _ _).mp (HonestLinkedTrace.six_familiesG g).2.1
  rw [path_holds_iff]
  intro b hb
  have hr (c : Fin 29) := late_readG g c b hb.1
  have hs (c : Fin 29) : traceG g c (succRow b) = HonestLinkedTrace.traceG g c (succRow b) := by
    apply late_readG
    dsimp [succRow]
    have hv := b.isLt
    have hmod := hb.2.2
    omega
  simpa only [hr, hs] using hp b hb

theorem asset_cellsG : traceG g 1 44 = g.d.asset ∧ traceG g 1 508 = g.d.asset := by
  have hi := congrFun ((input_readG g 1 12).trans (HonestHashChain.absorption_read _ _ _)) 1
  have hc := congrFun ((change_readG g 1 12).trans (HonestHashChain.absorption_read _ _ _)) 1
  constructor
  · exact hi.trans (by simp [HonestHashChain.noteChunks])
  · exact hc.trans (by simp [HonestHashChain.noteChunks])

theorem asset_holdsG : Holds assetFamily (HonestSpend.statementG g) (traceG g) := by
  rw [asset_holds_iff]
  refine ⟨(asset_cellsG g).1, (asset_cellsG g).2, ?_, ?_⟩
  · intro h
    change Variant.withdrawal = Variant.privateTransfer at h
    cases h
  · intro _ amount hr
    change some (g.v.output : K) = some amount at hr
    rw [late_readG g 10 1010 (by decide), HonestLinkedTrace.late_readV g 10 1010 (by decide) (by decide),
      HonestValueTrace.cell_base10 _ _ _ _ 10 1010 (by decide) rfl, ← Option.some.inj hr]
    simp [HonestValueTrace.valAt]

end general

#print axioms value_holdsG
#print axioms path_holdsG
#print axioms asset_cellsG
#print axioms asset_holdsG
end AspisRefine.HonestPlacedFamilies
