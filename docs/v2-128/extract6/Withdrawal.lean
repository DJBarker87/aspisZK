import extract6.Check
import extract6.WithdrawalLog

namespace V2Model.Extract6
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Cost3 V2Model.B3Replay
set_option maxRecDepth 4096

-- The reference rows occur only on the right of the checked system.
-- The solver receives the oracle log and the offer.
theorem wVerified : check V2Model.Extract6.Withdrawal.log (offers 1)
    wRoot1 B3Replay.Withdrawal.capture.decode = true := by
  native_decide

theorem wRows :
    validPaths (indexByteTraceM V2Model.Extract6.Withdrawal.log).val (offers 1) wRoot1 ∧
    run V2Model.Extract6.Withdrawal.log (offers 1) scan = some B3Replay.Withdrawal.capture.decode :=
  check_sound _ _ _ _ wVerified

#print axioms wRows
end V2Model.Extract6
