import AspisPinnedArithmeticFinalFold5
import AspisPinnedFinalClaim
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1 AspisFuture.StageD
def FinalMessageExtension : WideExact := (word 217985503 1009569086 1296893875 1538820435 2020860974 2019934230 14328514 1393782061)
theorem FinalMessageFold : foldAll LiteralOpeningView.eK (FinalRounds.map Prod.fst)
    (AspisAcceptance.natVec FinalMessageValues) 0 = FinalMessageExtension := by
  change foldAll LiteralOpeningView.eK (FinalRounds.map Prod.fst) (finiteValues FinalMessageValues) 0 = _
  unfold FinalRounds
  simp only [List.map_cons,List.map_nil]
  rw [foldAll,FinalFold0Stage]
  rw [foldAll,FinalFold1Stage]
  rw [foldAll,FinalFold2Stage]
  rw [foldAll,FinalFold3Stage]
  rw [foldAll,FinalFold4Stage]
  rw [foldAll,FinalFold5Stage]
  rw [foldAll]
  rfl
#print axioms FinalMessageFold
end AspisRefine.PinnedArithmetic
