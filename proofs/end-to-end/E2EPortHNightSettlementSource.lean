import E2EPortHNightCanonicalPoolCoverage

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std AspisX2 AspisRefine AspisRefine.Payment
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisV8R19.MemoizedProgramLaw

/-- Successful settlement must have loaded the terminal request, prepared
its layout and received a verified value. The two log extensions here
come from that same execution. -/
theorem TerminalCall.success_verification {R : Type} (c : TerminalCall R)
    (dc : DataCells) (lc : LamportCells) (H : Oracle) (after : R) (endHost : Unit)
    (out : List (Entry32 R))
    (run : c.run dc lc H = .ok ((.Ok (), after, endHost), out)) :
    ∃ inputs layout marker withdrawal fee created preRuntime preLog verified host verifiedLog,
      pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data = .ok (.Ok inputs) ∧
      outcome (sharedDigest H)
        (prepareTrace32Reads c.inst c.pool c.accounts inputs c.rent c.runtime c.initial) =
        .ok ((.Ok (layout, marker, withdrawal, fee, created), preRuntime), preLog) ∧
      verifyTrace32S (oracleSpec dc lc H) c.pool c.accounts inputs layout c.slot c.host preLog =
        .ok ((.Ok verified, host), verifiedLog) ∧
      NoVerifierAppend c.initial preLog ∧ NoVerifierAppend verifiedLog out := by
  have body := run
  unfold TerminalCall.run terminalWithDigest at body
  obtain ⟨loadResult, loaded, body⟩ := AspisE2E.PoolCostF.bind_ok_inv' _ _ _ body
  cases loadResult with
  | Err err => cases Result.ok_injective body
  | Ok inputs =>
    obtain ⟨prepared, preparedRun, body⟩ := AspisE2E.PoolCostF.bind_ok_inv' _ _ _ body
    obtain ⟨verified, verifyRun, final⟩ := AspisE2E.PoolCostF.bind_ok_inv' _ _ _ body
    obtain ⟨prepared', verified', preparedRun', verifyRun', preClean, postClean⟩ :=
      terminalWithDigest_loaded_returns dc lc H c.inst c.pool c.accounts c.data inputs
        c.slot c.rent c.runtime c.host c.initial out (.Ok (), after, endHost) loaded run
    have eq := Result.ok_injective (preparedRun'.symm.trans preparedRun)
    subst prepared'
    have eq := Result.ok_injective (verifyRun'.symm.trans verifyRun)
    subst verified'
    rcases prepared with ⟨⟨status, preRuntime⟩, preLog⟩
    rcases verified with ⟨⟨answer, returnedRuntime, host⟩, verifiedLog⟩
    cases status with
    | Err err => cases Result.ok_injective final
    | Ok fields =>
      rcases fields with ⟨layout, marker, withdrawal, fee, created⟩
      cases answer with
      | Err err =>
        change Aeneas.Std.bind
          (Result.ok ((.Err err, returnedRuntime, host) :
            core.result.Result Unit solana_program_error.ProgramError × R × Unit))
          (fun a => Result.ok (a, verifiedLog)) = .ok ((.Ok (), after, endHost), out) at final
        rw [bind_ok] at final
        cases Result.ok_injective final
      | Ok verified =>
        change verifyPrepared dc lc c.pool c.accounts inputs c.slot c.host
          ((.Ok (layout, marker, withdrawal, fee, created), preRuntime), preLog) H =
          .ok ((.Ok verified, returnedRuntime, host), verifiedLog) at verifyRun
        unfold verifyPrepared at verifyRun
        obtain ⟨⟨⟨answer, hostOut⟩, log⟩, trace, finish⟩ :=
          AspisE2E.PoolCostF.bind_ok_inv' _ _ _ verifyRun
        cases Result.ok_injective finish
        exact ⟨inputs, layout, marker, withdrawal, fee, created, preRuntime, preLog,
          verified, host, verifiedLog, loaded, preparedRun, trace, preClean, postClean⟩

#print axioms TerminalCall.success_verification

end AspisE2E.PortH.Night.Sha
