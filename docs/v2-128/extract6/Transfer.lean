import extract6.Check
import extract6.TransferLog

namespace V2Model.Extract6
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Cost3 V2Model.B3Replay
set_option maxRecDepth 4096

-- The reference rows occur only on the right of the checked system.
-- The solver receives the oracle log and the offer.
theorem tVerified : check V2Model.Extract6.Transfer.log (offers 0)
    tRoot1 B3Replay.Transfer.capture.decode = true := by
  native_decide

theorem tRows :
    validPaths (indexByteTraceM V2Model.Extract6.Transfer.log).val (offers 0) tRoot1 ∧
    run V2Model.Extract6.Transfer.log (offers 0) scan = some B3Replay.Transfer.capture.decode :=
  check_sound _ _ _ _ tVerified

#print axioms tRows
end V2Model.Extract6
