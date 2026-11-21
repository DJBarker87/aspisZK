import AspisPoolHashResultWire4
import AspisWithdrawComputationGoals18

set_option autoImplicit false
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisRefine.Pool AspisRefine.Payment.Codecs AspisRefine.BorrowFix18

theorem terminal_result_codec4 : TerminalResultCodecGoal18 := by
  intro row result bytes encoded
  let native := verifierResult4 result
  have cover : poolPoolV1PairForestTerminalResultV1 native = result := verifier_result_covers4 result
  have valid := pool_result_encoded_valid4 result bytes encoded
  have valid2 : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.validate_result
      (poolPoolV1PairForestTerminalResultV1 native) = .ok (.Ok ()) := by simpa only [cover] using valid
  have valid1 := result_validation_reverse4 native valid2
  obtain ⟨afterstate,afterstateOk⟩ := result_afterstate4 result valid
  have afterstateValid2 := pool_afterstate_encoded_valid4 result.verified_afterstate afterstate afterstateOk
  have same : poolPoolV1PairVerifiedAfterstateV1 native.verified_afterstate = result.verified_afterstate := by
    rfl
  have afterstateValid1 := afterstate_validation_reverse4 native.verified_afterstate (same ▸ afterstateValid2)
  have afterstateWireOk := afterstate_encode_transport native.verified_afterstate afterstateValid1
  have envelope := pool_result_wire4 native _ valid2 afterstateWireOk
  rw [cover] at envelope
  have bytesEqual := core.result.Result.Ok.inj (Result.ok_injective (encoded.symm.trans envelope))
  rw [bytesEqual]
  simpa only [cover] using result_decode_wire row native valid1 afterstateValid1

#print axioms terminal_result_codec4
end AspisRefine.PoolHash4
