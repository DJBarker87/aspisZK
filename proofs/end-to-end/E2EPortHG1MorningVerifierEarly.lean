import E2EPortHG1MorningReplyCut
import AspisParserAllocation

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.ReplyBit

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Parser AspisBlitzRustConvW5
open AspisE2E.PortH.G1.ReplyCut

abbrev RawVerifierResult := Result (core.result.Result Unit verifier.Error)

private abbrev scratch := aspis_core.r0.heap.filled core.marker.CopyU8 14759#usize 0#u8

/-- Preserve each exact oracle-independent stop before semantic digest
work. Returning none advances to the remainder of the raw verifier. -/
def earlyVerifierStop (proof : Slice U8) : Option RawVerifierResult :=
  match (verifier.candidate.one_tx.parse_packed_shape proof).match with
  | .ok (.Ok ()) =>
    match (verifier.candidate.canonical_scan proof).match with
    | .ok (.Ok ()) =>
      match (scratch).match with
      | .ok (.Ok _) => none
      | .ok (.Err _) => some (.ok (.Err .Allocation))
      | .vis (.fail err) _ => some (.fail err)
      | .div => some .div
    | .ok (.Err err) => some (.ok (.Err err))
    | .vis (.fail err) _ => some (.fail err)
    | .div => some .div
  | .ok (.Err err) => some (.ok (.Err err))
  | .vis (.fail err) _ => some (.fail err)
  | .div => some .div

theorem malformed_header_earlyStop (proof : Slice U8)
    (invalid : AspisOneTx.acceptsSummed (modelBytes proof) = false) :
    earlyVerifierStop proof = some (.ok (.Err .Parse)) := by
  rw [earlyVerifierStop, (parse_packed_shape_reject_iff proof).2 invalid, Result.match.ok]

theorem earlyVerifierStop_exact (H : Oracle) (pub : Join.Public) (proof : Slice U8)
    (outcome : RawVerifierResult) (stopped : earlyVerifierStop proof = some outcome) :
    verifier.candidate.one_tx.verify_unobserved (dig H) pub proof () = outcome := by
  unfold earlyVerifierStop at stopped
  unfold verifier.candidate.one_tx.verify_unobserved verifier.candidate.one_tx.verify_hooked
  rcases AspisE2E.PoolCostF.result_trichotomy (verifier.candidate.one_tx.parse_packed_shape proof) with
    ⟨shape, parsed⟩ | ⟨err, failed⟩ | diverged
  · cases shape with
    | Err err =>
      simp only [parsed, Result.match.ok, Option.some.injEq] at stopped
      simp only [parsed, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      simpa only [bind_tc_eq, bind_ok, core.convert.FromSame.from] using stopped
    | Ok u =>
      cases u
      simp only [parsed, Result.match.ok] at stopped
      simp only [parsed, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      rcases AspisE2E.PoolCostF.result_trichotomy (verifier.candidate.canonical_scan proof) with
        ⟨scan, scanned⟩ | ⟨err, failed⟩ | diverged
      · cases scan with
        | Err err =>
          simp only [scanned, Result.match.ok, Option.some.injEq] at stopped
          simp only [scanned, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          simpa only [bind_tc_eq, bind_ok, core.convert.FromSame.from] using stopped
        | Ok u =>
          cases u
          simp only [scanned, Result.match.ok] at stopped
          simp only [scanned, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
            verifier.candidate.one_tx.Hook.note]
          rcases AspisE2E.PoolCostF.result_trichotomy scratch with
            ⟨allocation, allocated⟩ | ⟨err, failed⟩ | diverged
          · cases allocation with
            | Ok _ =>
              simp only [allocated, Result.match.ok] at stopped
              cases stopped
            | Err err =>
              simp only [allocated, Result.match.ok, Option.some.injEq] at stopped
              rw [prepare_packed_allocation_reject _ _ _ _ _ _ err allocated]
              simpa only [Aeneas.Std.uncurry, bind_tc_eq, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from] using stopped
          · simp only [failed, Result.match.fail, Option.some.injEq] at stopped
            unfold verifier.candidate.one_tx.prepare_packed
            rw [logical_semantic_bytes, logical_y1_bytes]
            simp only [bind_ok, lift, usize_wrapping_add_eq 13831#usize 928#usize 14759#usize (by decide),
              failed, bind_fail]
            exact stopped
          · simp only [diverged, Result.match.div, Option.some.injEq] at stopped
            unfold verifier.candidate.one_tx.prepare_packed
            rw [logical_semantic_bytes, logical_y1_bytes]
            simp only [bind_ok, lift, usize_wrapping_add_eq 13831#usize 928#usize 14759#usize (by decide),
              diverged, bind_div]
            exact stopped
      · simp only [failed, Result.match.fail, Option.some.injEq] at stopped
        simpa only [failed, bind_fail] using stopped
      · simp only [diverged, Result.match.div, Option.some.injEq] at stopped
        simpa only [diverged, bind_div] using stopped
  · simp only [failed, Result.match.fail, Option.some.injEq] at stopped
    simpa only [failed, bind_fail] using stopped
  · simp only [diverged, Result.match.div, Option.some.injEq] at stopped
    simpa only [diverged, bind_div] using stopped

/-- The early result is independent of the SHA world, including a
logger failure after an early rejection or an earlier outer stop. -/
theorem earlyObservation_independent (c : EntryContext) (H J : Oracle)
    (s : Statement) (pub : Join.Public) (proof : Slice U8)
    (input : callerInputs c = .ok (.Ok (s, pub, proof)))
    (outcome : RawVerifierResult) (stopped : earlyVerifierStop proof = some outcome) :
    observed (dig H) c = observed (dig J) c := by
  simp only [observed, entry_afterInputs, input, afterInputs, bind_ok,
    captureFinish, finish_control, earlyVerifierStop_exact _ pub proof outcome stopped]

/-- Every execution and repeat at this context returns the same
normalized rejection when the observed diagnostic syscall returns.
No totality claim is made about the diagnostic syscall. -/
theorem earlyRejectedFeedback (c : EntryContext) (s : Statement) (pub : Join.Public)
    (proof : Slice U8) (input : callerInputs c = .ok (.Ok (s, pub, proof)))
    (err : verifier.Error) (stopped : earlyVerifierStop proof = some (.ok (.Err err)))
    (msg : Str) (tag : error_log err = .ok msg) (diagnostic : solana_msg.sol_log msg = .ok ()) :
    ∀ H : Oracle, observed (dig H) c = .ok (.Err .InvalidInstructionData) ∧
      translatedFeedback H c = .ok false := by
  intro H
  have run : observed (dig H) c = .ok (.Err .InvalidInstructionData) := by
    simp only [observed, entry_afterInputs, input, afterInputs, bind_ok, captureFinish, finish_control,
      earlyVerifierStop_exact H pub proof _ stopped, AspisX1.error, tag, diagnostic]
  exact ⟨run, by simp only [translatedFeedback, resultFeedback, run, bind_ok]⟩

#print axioms malformed_header_earlyStop
#print axioms earlyVerifierStop_exact
#print axioms earlyObservation_independent
#print axioms earlyRejectedFeedback
end AspisE2E.PortH.G1.ReplyBit
