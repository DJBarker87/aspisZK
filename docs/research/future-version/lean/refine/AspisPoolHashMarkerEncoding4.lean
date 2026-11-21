import AspisWithdrawComputationGoals18
import AspisStateRawMarkerWire8

set_option autoImplicit false
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix18

theorem marker_encoding4 : MarkerEncodingGoal18 := by
  intro marker valid
  exact ⟨_,AspisRefine.State.RawMarker8.encode_wire8 marker valid⟩

#print axioms marker_encoding4
end AspisRefine.PoolHash4
