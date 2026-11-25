import TypedSpecPivot
import TypedGuardBridgePivot
import SpecAttemptPivotSpecial
import TypedGuardBridge

/-! Typed layer at the all-false pivot: the existing `PTOP.TypedSpec` / `PTOP.TypedGuardBridge`
statements recovered from the pivot ones. Source helper statements only. -/
noncomputable section
open scoped BigOperators
namespace PTOP.TypedSpecPivot
open ProtocolRecords FoldCoset EndRecord EarlyRows
open PTOP.SpecAttempt (Public)
attribute [local instance] Classical.propDecidable Classical.decEq
set_option synthInstance.maxSize 4096

variable {F E A B Ch : Type*} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B] {n m nq : ℕ}
variable (base : Subfield F) (c : Public F E Ch n m nq)

/-- The existing `PTOP.TypedSpec.balance_typed` from the pivot statement. -/
theorem balance_typed_of_pivot (inactive : Finset (Fin n → Bool)) (C : Columns F n)
    (hC : C ∈ PTOP.TypedSpec.typedColumns base) :
    PTOP.LateRows.balanceColumns inactive C ∈ PTOP.TypedSpec.typedColumns base := by
  have := balance_typed (fun _ => false) base inactive C hC
  rwa [PTOP.LateRowsPivot.balanceColumnsAt_false] at this

theorem UT_false : UT (fun _ => false) base c = PTOP.TypedSpec.UT base c := by
  unfold UT PTOP.TypedSpec.UT
  rw [PTOP.SpecAttemptPivot.sU_false]
  rfl

theorem VPT_false : VPT (fun _ => false) base c = PTOP.TypedSpec.VPT base c := by
  unfold VPT PTOP.TypedSpec.VPT
  rw [PTOP.SpecAttemptPivot.sVP_false]
  rfl

end PTOP.TypedSpecPivot

namespace PTOP.TypedGuardBridgePivot
open ProtocolRecords FoldCoset EndRecord EarlyRows
open PTOP.SpecAttempt (Public)
attribute [local instance] Classical.propDecidable Classical.decEq

variable {F E Ch : Type*} [Field F] [Field E] {n m nq : ℕ} (c : Public F E Ch n m nq)

/-- The existing `PTOP.TypedGuardBridge.laneU_source_congr` from the pivot statement. -/
theorem laneU_source_congr_of_pivot (C D : Columns F n) (i : Fin 17)
    (h : C (uLane i) = D (uLane i)) :
    PTOP.TypedGuardBridge.laneU (PTOP.SpecAttempt.sU c C) i =
      PTOP.TypedGuardBridge.laneU (PTOP.SpecAttempt.sU c D) i := by
  have := laneU_source_congr (fun _ => false) c C D i h
  rw [PTOP.SpecAttemptPivot.sU_false] at this
  exact this

end PTOP.TypedGuardBridgePivot
#print axioms PTOP.TypedSpecPivot.balance_typed_of_pivot
#print axioms PTOP.TypedSpecPivot.UT_false
#print axioms PTOP.TypedSpecPivot.VPT_false
#print axioms PTOP.TypedGuardBridgePivot.laneU_source_congr_of_pivot
