import E2EPortHNightReturnedVerifier

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2 AspisRefine
open AspisRefine.Payment AspisRefine.Stage2
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisBlitzRustConvW5 AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortStoredExperimentC4 AspisE2E.NativeJoin

variable (D : LiteralByteProtocol.Decoder) (d : Input)
variable (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
include D d ContractAny

private theorem rustVerdict_iff_observed (H : Oracle) (c : EntryContext) :
    rustVerdict H c = true ↔ ∃ o, observed (dig H) c = .ok (.Ok o) := by
  classical
  constructor
  · intro accepted
    unfold rustVerdict at accepted
    obtain ⟨_, o, run, _⟩ := of_decide_eq_true accepted
    exact ⟨o, run⟩
  · intro accepted
    obtain ⟨bytes, stage⟩ := (observed_acceptance_iff (dig H) c).mp accepted
    exact (stage2_entry_ok_rustVerdict_true D d ContractAny H c bytes stage).1

/-- On a returned oracle CPI reply, the attribution and bytes come from the
same observation that determines the campaign verdict. A rejection has
the literal false verdict. Outer failure and divergence produce no reply. -/
theorem observedReply_campaign_verdict (H : Oracle) (c : EntryContext)
    (ret : core.result.Result InvocationReturnData solana_program_error.ProgramError)
    (reply : observedReply c.program_id (observed (dig H) c) = .ok (ret, ())) :
    (rustVerdict H c = false ∧
      ret = .Err solana_program_error.ProgramError.InvalidInstructionData) ∨
    ∃ o bytes, rustVerdict H c = true ∧
      observed (dig H) c = .ok (.Ok o) ∧ ret = .Ok (some (c.program_id, bytes)) ∧
      alloc.slice.Slice.to_vec core.clone.CloneU8 (Array.to_slice o.2.2.2) = .ok bytes := by
  rcases AspisE2E.PoolCostF.result_trichotomy (observed (dig H) c) with
    ⟨inner, run⟩ | ⟨_, run⟩ | run
  · cases inner with
    | Err err =>
      refine Or.inl ⟨Bool.eq_false_of_not_eq_true (fun accepted => ?_), ?_⟩
      · obtain ⟨o, observedRun⟩ := (rustVerdict_iff_observed D d ContractAny H c).mp accepted
        rw [run] at observedRun
        cases Result.ok_injective observedRun
      · rw [run] at reply
        simp only [observedReply, mapStage, bind_ok] at reply
        exact (congrArg Prod.fst (Result.ok_injective reply)).symm
    | Ok o =>
      rw [run] at reply
      simp only [observedReply, mapStage, bind_ok] at reply
      obtain ⟨bytes, copied, final⟩ := AspisE2E.PoolCostF.bind_ok_inv' _ _ _ reply
      exact Or.inr ⟨o, bytes, (rustVerdict_iff_observed D d ContractAny H c).mpr ⟨o, run⟩, run,
        (congrArg Prod.fst (Result.ok_injective final)).symm, copied⟩
  · simp only [run, observedReply, mapStage, bind_fail] at reply
    exact False.elim (QueryForm.fail_ne_ok _ _ reply)
  · simp only [run, observedReply, mapStage, bind_div] at reply
    exact False.elim (QueryForm.div_ne_ok _ reply)

/-- A shared-oracle preparation followed by the returned verifier stage has
zero or one new verifier record. Its index is determined by the reached
preparation, whose log and oracle both feed the verifier stage. -/
theorem shared_prepare_verify_occurrence {R : Type} (dc : DataCells) (lc : LamportCells)
    (H : Oracle) (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (slot : U64) (rent : solana_rent.Rent)
    (runtime after : R) (host hostOut : Unit) (initial out : List (Entry32 R))
    (answer : core.result.Result pair_forest.TerminalVerifiedV1 solana_program_error.ProgramError)
    (run : (do
      let prepared ← outcome (sharedDigest H)
        (prepareTrace32Reads inst pool accounts inputs rent runtime initial)
      verifyPrepared dc lc pool accounts inputs slot host prepared H) =
        .ok ((answer, after, hostOut), out)) :
    ∃ prepared, outcome (sharedDigest H)
        (prepareTrace32Reads inst pool accounts inputs rent runtime initial) = .ok prepared ∧
      (out = prepared.2 ∨ ∃ ix infos ret owned clock,
        out = prepared.2 ++ [.verifier (.invoke_for_return_data () () ix infos ret)] ∧
        out[prepared.2.length]? = some (.verifier (.invoke_for_return_data () () ix infos ret)) ∧
        paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned, clock) ∧
        let ctx : EntryContext := ⟨ix.program_id, owned, ix.data.slice, clock⟩
        ((rustVerdict H ctx = false ∧
          ret = .Err solana_program_error.ProgramError.InvalidInstructionData) ∨
          ∃ o bytes, rustVerdict H ctx = true ∧
            observed (dig H) ctx = .ok (.Ok o) ∧ ret = .Ok (some (ix.program_id, bytes)) ∧
            alloc.slice.Slice.to_vec core.clone.CloneU8 (Array.to_slice o.2.2.2) = .ok bytes)) := by
  obtain ⟨⟨⟨status, preRuntime⟩, log⟩, prep, stage⟩ :=
    AspisE2E.PoolCostF.bind_ok_inv' _ _ _ run
  refine ⟨((status, preRuntime), log), prep, ?_⟩
  cases status with
  | Err err =>
    exact Or.inl (congrArg Prod.snd (Result.ok_injective stage)).symm
  | Ok fields =>
    rcases fields with ⟨layout, marker, withdrawal, fee, created⟩
    unfold verifyPrepared at stage
    obtain ⟨⟨⟨result, newHost⟩, newLog⟩, verify, final⟩ :=
      AspisE2E.PoolCostF.bind_ok_inv' _ _ _ stage
    have outEq : newLog = out := congrArg Prod.snd (Result.ok_injective final)
    subst out
    rcases verifyTrace32_observed_delta dc lc H pool accounts inputs layout slot host
      newHost log newLog result verify with empty | ⟨ix, infos, ret, owned, clock, eq, atLog, snap, reply⟩
    · exact Or.inl empty
    · exact Or.inr ⟨ix, infos, ret, owned, clock, eq, atLog, snap,
        observedReply_campaign_verdict D d ContractAny H ⟨ix.program_id, owned, ix.data.slice, clock⟩ ret reply⟩

#print axioms observedReply_campaign_verdict
#print axioms shared_prepare_verify_occurrence

end AspisE2E.PortH.Night.Sha
