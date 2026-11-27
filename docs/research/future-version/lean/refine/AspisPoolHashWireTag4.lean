import AspisWithdrawContinuationGoals22
import AspisPoolRequestWire

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.BorrowFix22

theorem withdrawal_wire_tag4 : WithdrawalWireTagGoal22 := by
  intro request pub bytes kind encoded
  obtain ⟨payment,_,layout⟩ := request_encode_layout request bytes encoded
  rw [layout]
  simp [requestWire,paymentTag,kind]

#print axioms withdrawal_wire_tag4
end AspisRefine.PoolHash4
end
