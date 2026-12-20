import E2EPortHNightStage2Observation
import E2EPortHNightVerifierOccurrence

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2 AspisRefine
open AspisRefine.Payment AspisRefine.Stage2
open AspisRefine.Pool.Combined30.PortS
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisV8R19.MemoizedProgramLaw

abbrev Reply := core.result.Result InvocationReturnData solana_program_error.ProgramError × Unit

/-- Erase the Stage2 observation at the same point where the oracle runtime
copies the returned bytes. -/
def observedReply (pid : solana_pubkey.Pubkey)
    (r : Result (core.result.Result Observation AspisX1.solana_program_error.ProgramError)) :
    Result Reply := do
  let stage ← mapStage (fun o : Observation => o.2.2.2) r
  match stage with
  | .Ok bytes =>
    let vec ← alloc.slice.Slice.to_vec core.clone.CloneU8 (Array.to_slice bytes)
    .ok (.Ok (some (pid, vec)), ())
  | .Err _ => .ok (.Err solana_program_error.ProgramError.InvalidInstructionData, ())

theorem verifier_reply_observed (dc : DataCells) (lc : LamportCells) (H : Oracle)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo) :
    (oracleSpec dc lc H).vr.invoke_for_return_data_v1 () ix infos =
      (do
        let (owned, slot) ← paymentOwnedEntry (paymentCpiEntry dc lc infos)
        observedReply ix.program_id (observed (dig H) ⟨ix.program_id, owned, ix.data.slice, slot⟩)) := by
  unfold oracleSpec AspisE2E.NativeJoin.oracleVerifierRuntime observedReply
  dsimp only
  congr 1
  funext pair
  rcases pair with ⟨owned, slot⟩
  simp only [observed_output]
  rfl

theorem observedReply_success (pid program : solana_pubkey.Pubkey) (bytes : alloc.vec.Vec U8)
    (r : Result (core.result.Result Observation AspisX1.solana_program_error.ProgramError))
    (reply : observedReply pid r = .ok (.Ok (some (program, bytes)), ())) :
    ∃ o, r = .ok (.Ok o) ∧ program = pid ∧
      alloc.slice.Slice.to_vec core.clone.CloneU8 (Array.to_slice o.2.2.2) = .ok bytes := by
  rcases AspisE2E.PoolCostF.result_trichotomy r with ⟨inner, rfl⟩ | ⟨_, rfl⟩ | rfl
  · cases inner with
    | Err _ => simp [observedReply, mapStage, bind_ok] at reply
    | Ok o =>
      simp only [observedReply, mapStage, bind_ok] at reply
      obtain ⟨vec, copied, final⟩ := AspisE2E.PoolCostF.bind_ok_inv' _ _ _ reply
      cases Result.ok_injective final
      exact ⟨o, rfl, rfl, copied⟩
  · simp [observedReply, mapStage, bind_fail] at reply
  · simp [observedReply, mapStage, bind_div] at reply

/-- The indexed verifier reply is decoded from the literal Stage2 outcome
on the account slice carried by that occurrence. This applies to the
oracle host and does not assume a positive verdict or a campaign round. -/
theorem terminalTrace32Reads_verifier_observed {R : Type}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (dc : DataCells) (lc : LamportCells) (H : Oracle)
    (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime after : R)
    (host hostOut : Unit) (initial out : List (Entry32 R))
    (run : outcome sdkDigest (terminalTrace32Reads (oracleSpec dc lc H) inst
      pool accounts data slot rent runtime host initial) = .ok ((.Ok (), after, hostOut), out)) :
    ∃ inputs layout marker plan fee created runtime1 preparedLog ix infos ret owned clock, ∃ o : Observation,
      pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
      eval sdkDigest (prepareTrace32Reads inst pool accounts inputs rent runtime initial) =
        ((eval sdkDigest (terminalTrace32Reads (oracleSpec dc lc H) inst pool accounts data
            slot rent runtime host initial)).1,
          .ok ((.Ok (layout, marker, plan, fee, created), runtime1), preparedLog)) ∧
      out[preparedLog.length]? =
        some (.verifier (.invoke_for_return_data () () ix infos (.Ok (some (ix.program_id, ret))))) ∧
      paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned, clock) ∧
      observed (dig H) ⟨ix.program_id, owned, ix.data.slice, clock⟩ = .ok (.Ok o) ∧
      entry (finish (dig H)) ix.program_id owned ix.data.slice clock = .ok (.Ok o.2.2.2) ∧
      alloc.slice.Slice.to_vec core.clone.CloneU8 (Array.to_slice o.2.2.2) = .ok ret := by
  obtain ⟨inputs, layout, marker, plan, fee, created, runtime1, _, _, prep, ix, infos, pid,
      ret, loaded, prepared, _, reply, _, indexed, _⟩ :=
    terminalTrace32Reads_verifier_call metas inst pool accounts data slot rent runtime after
      host hostOut initial out run
  rw [verifier_reply_observed] at reply
  obtain ⟨⟨owned, clock⟩, snapshot, reply⟩ := AspisE2E.PoolCostF.bind_ok_inv' _ _ _ reply
  obtain ⟨o, obs, rfl, copied⟩ := observedReply_success _ _ _ _ reply
  refine ⟨inputs, layout, marker, plan, fee, created, runtime1, prep, ix, infos, ret,
    owned, clock, o, loaded, prepared, indexed, snapshot, obs, ?_, copied⟩
  have erased := observed_output (dig H) ⟨ix.program_id, owned, ix.data.slice, clock⟩
  rw [obs] at erased
  simpa only [mapStage, bind_ok] using erased.symm

#print axioms verifier_reply_observed
#print axioms observedReply_success
#print axioms terminalTrace32Reads_verifier_observed

end AspisE2E.PortH.Night.Sha
