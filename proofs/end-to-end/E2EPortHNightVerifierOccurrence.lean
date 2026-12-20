import E2EPortHNightTerminalOccurrence
import E2EPortHNightVerifierLog

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std AspisX2 AspisRefine
open AspisRefine.Payment AspisRefine.Pool.Combined30.PortS
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisRefine.State.MarkerFold33.PortS
open AspisV8R19.MemoizedProgramLaw

/-- Lift the exact successful verifier event to the native Pool log. -/
theorem verifyTrace32S_call {R : Type} {sp : TerminalSpec}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (slot : U64) (host after : Unit) (verified : pair_forest.TerminalVerifiedV1)
    (before out : List (Entry32 R))
    (run : verifyTrace32S sp pool accounts inputs layout slot host before =
      .ok ((.Ok verified, after), out)) :
    ∃ ix infos program bytes,
      sp.vr.invoke_for_return_data_v1 () ix infos = .ok (.Ok (some (program, bytes)), ()) ∧
      out = before ++ [.verifier (.invoke_for_return_data () () ix infos (.Ok (some (program, bytes))))] ∧
      (∀ key, ¬ instructionWritable ix key) := by
  obtain ⟨log30, run30, outEq⟩ := liftTrace30_inv _ before out _ run
  obtain ⟨ix, infos, program, bytes, called, logEq, readonly⟩ :=
    verifyTrace_readonlyS (sp := sp) metas pool accounts inputs layout slot host verified after [] log30 run30
  refine ⟨ix, infos, program, bytes, called, ?_, readonly⟩
  rw [outEq, logEq]
  rfl

/-- One SDK-interpreted preparation evaluation yields the SHA log and the exact
Pool prefix immediately preceding the successful verifier call. The request,
slice and attributed return are those of that verification stage. -/
theorem terminalTrace32Reads_verifier_call {R : Type} {sp : TerminalSpec}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime after : R)
    (host hostOut : Unit) (initial out : List (Entry32 R))
    (run : outcome sdkDigest
        (terminalTrace32Reads sp inst pool accounts data slot rent runtime host initial) =
      .ok ((.Ok (), after, hostOut), out)) :
    ∃ inputs layout marker plan fee created runtime1 verified host1 preparedLog ix infos program bytes,
      pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
      eval sdkDigest (prepareTrace32Reads inst pool accounts inputs rent runtime initial) =
        ((eval sdkDigest (terminalTrace32Reads sp inst pool accounts data slot rent runtime host initial)).1,
          .ok ((.Ok (layout, marker, plan, fee, created), runtime1), preparedLog)) ∧
      verifyTrace32S sp pool accounts inputs layout slot host preparedLog =
        .ok ((.Ok verified, host1),
          preparedLog ++ [.verifier (.invoke_for_return_data () () ix infos (.Ok (some (program, bytes))))]) ∧
      sp.vr.invoke_for_return_data_v1 () ix infos = .ok (.Ok (some (program, bytes)), ()) ∧
      (∀ key, ¬ instructionWritable ix key) ∧
      out[preparedLog.length]? =
        some (.verifier (.invoke_for_return_data () () ix infos (.Ok (some (program, bytes))))) ∧
      verifierRecords out = verifierRecords initial ++
        [.invoke_for_return_data () () ix infos (.Ok (some (program, bytes)))] := by
  rw [terminalTrace32Reads_outcome] at run
  obtain ⟨inputs, layout, marker, plan, fee, created, runtime1, runtime2, verified, host1, master, image,
    preparedLog, verifiedLog, settledLog, feeLog, loaded, prepared, verification, _, settled, paid, _, written⟩ :=
    terminalTrace32_stagesS inst pool accounts data slot rent runtime after host hostOut initial out run
  obtain ⟨ix, infos, program, bytes, called, logEq, readonly⟩ :=
    verifyTrace32S_call metas pool accounts inputs layout slot host host1 verified preparedLog verifiedLog verification
  have pre := prepareTrace32_noVerifierAppend inst pool accounts inputs rent runtime runtime1 _ _ _ prepared
  have debit := settleTrace32_noVerifierAppend inst runtime1 runtime2 accounts master layout.token_start
    plan verifiedLog settledLog settled
  have feeSuffix : NoVerifierAppend settledLog feeLog := by
    cases fee with
    | none => exact paid.2 ▸ NoVerifierAppend.refl settledLog
    | some payment =>
      exact feeTrace32_noVerifierAppend inst runtime2 after accounts master layout.token_start
        inputs.withdrawal payment settledLog feeLog paid
  have writes := terminalWrites32_noVerifierAppend accounts layout inputs verified image created feeLog out written
  have suffix := debit.trans (feeSuffix.trans writes)
  rw [logEq] at suffix
  have indexed := verifier_at_append _ pre suffix
  refine ⟨inputs, layout, marker, plan, fee, created, runtime1, verified, host1, preparedLog,
    ix, infos, program, bytes, loaded, Prod.ext ?_ ?_, logEq ▸ verification, called, readonly, indexed⟩
  · rw [terminalTrace32Reads_log, loaded]
    rfl
  · exact (prepareTrace32Reads_outcome inst pool accounts inputs rent runtime initial).trans prepared

#print axioms verifyTrace32S_call
#print axioms terminalTrace32Reads_verifier_call

end AspisE2E.PortH.Night.Sha
