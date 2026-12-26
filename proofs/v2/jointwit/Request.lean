import compose.NonVacuity
import funds12.Step3Discharge
import compose6.Codecs

noncomputable section
namespace V2.JointWitness
open Aeneas Aeneas.Std
open V2.Compose V2.Compose.Step3.Capture
open Funds2.RuntimeRows24 Funds5 Funds5P Funds10 Funds11 Funds11.NonVacuity
open Funds12.Step3Discharge
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-- The recorded request selects lane three in any execution that decodes it. -/
theorem recorded_lane {p cb cl s t q} (run : Asq2Execution24 p cb cl s t q)
    (bytes : q.data = Sample.request.to_slice) : run.lane.lane_id.val = 3 := by
  have dec := run.decReq
  rw [bytes, decodesProved.requestOk] at dec
  have eq := core.result.Result.Ok.inj (Result.ok_injective dec)
  rw [run.laneIdEq, ← eq]
  rfl

/-- The conditional native payout fixes lane zero. Substituting the
captured SPL request for its missing request cannot instantiate it. -/
theorem native_request_ne_capture {p sys vault recipient fee master cb rb cl clk rent
    s0 s1 s2 s3 q pay env proof full visible}
    (W : NativeThreeStepOnWitness p sys vault recipient fee master cb rb cl
      clk rent s0 s1 s2 s3 q pay env proof full visible)
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (height : V2.Compose.stackHeightLivenessRow) (clear : V2.Compose.clearReturnDataLivenessRow)
    (sysvar : V2.Compose.Linked.Withdrawal.sysvarLivenessRow clk rent) :
    q.data ≠ Sample.request.to_slice := by
  have step : processAtPhysicalW24 p sys (.native vault) cb cl s2 s3 (.spend q) := by
    refine ⟨W.aWd, W.ixWd,
      process_instruction_asq2 height clear sysvar W.wdLen W.wdMagic W.wdCall, W.wdEntry, ?_⟩
    rw [W.wdMagic]
    intro r hr
    cases core.result.Result.Ok.inj (Result.ok_injective (sysvar.2.symm.trans hr))
    exact W.wdLink
  obtain ⟨run⟩ := asq2_execution_of_processAtPhysicalW24 sdk step
  intro bytes
  exact (by decide : (0 : Nat) ≠ 3) ((W.wdMatch run).symm.trans (recorded_lane run bytes))

#print axioms recorded_lane
#print axioms native_request_ne_capture
end V2.JointWitness
