import E2EPortHG1ReplayProcess

namespace AspisE2E.PortH.G1

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine.Pool AspisRefine.Pool.Combined32 AspisRefine.Pool.Logged28
open AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS
open AspisE2E.OracleRow

set_option autoImplicit false
noncomputable section

variable (a : TerminalSpec)
    (dc : AspisRefine.Payment.DataCells) (lc : AspisRefine.Payment.LamportCells)
    (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
    (env : InvocationSyscalls7)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)

/-- An exact characterization of either returned program result, including
rejection, by existence of its logged execution. -/
theorem processAt7V_logged_iff
    (result : core.result.Result Unit solana_program_error.ProgramError) :
    processAt7V a.host env pool accounts data = .ok result ↔
    ∃ log, processTraceAt7S a env pool accounts data [] = .ok (result, log) := by
  have hp := processTraceAt7_simulationS (sp := a) env pool accounts data []
  unfold Projects at hp
  constructor
  · intro h
    rw [h] at hp
    obtain ⟨⟨answer, log⟩, ht, he⟩ := bind_ok_inv _ _ _ hp
    have ha : answer = result := Result.ok_injective he
    exact ⟨log, ha ▸ ht⟩
  · rintro ⟨log, ht⟩
    rw [← hp, ht, bind_ok]

/-- The oracle destination preserves a returning Pool execution and its
full log on the replies of the source invocation alone. -/
theorem processAt7V_oracle_replay
    (result : core.result.Result Unit solana_program_error.ProgramError)
    (source : processAt7V a.host env pool accounts data = .ok result)
    (agree : ∀ log, processTraceAt7S a env pool accounts data [] = .ok (result, log) →
      ReplyOn32 a (oracleSpec dc lc H) log) :
    processAt7V (oracleSpec dc lc H).host env pool accounts data = .ok result ∧
      ∃ log, processTraceAt7S a env pool accounts data [] = .ok (result, log) ∧
        processTraceAt7S (oracleSpec dc lc H) env pool accounts data [] = .ok (result, log) := by
  obtain ⟨log, h⟩ := (processAt7V_logged_iff a env pool accounts data result).mp source
  have hr := processTraceAt7S_replay a (oracleSpec dc lc H)
    (by intro s bytes after _; cases s; cases after; rfl) env pool accounts data
  have hb := hr.run (initial := []) (z := result) (agree log h) h
  exact ⟨(processAt7V_logged_iff _ env pool accounts data result).mpr ⟨log, hb⟩, log, h, hb⟩

/-- Transfer success of the Solana-host model at the actual invocation
environment to G1's oracle-host outcome. The source outcome and the
agreement on this call's verifier replies are still required. -/
theorem procAtH_of_solana
    (source : processAt7 env pool accounts data = .ok (.Ok ()))
    (agree : ∀ log, processTraceAt7S solanaSpec env pool accounts data [] = .ok (.Ok (), log) →
      ReplyOn32 solanaSpec (oracleSpec dc lc H) log) :
    ProcAtH dc lc H env pool accounts data := by
  unfold ProcAtH
  rw [← oracleSpec_host]
  exact (processAt7V_oracle_replay solanaSpec dc lc H env pool accounts data (.Ok ()) source agree).1

#print axioms processAt7V_logged_iff
#print axioms processAt7V_oracle_replay
#print axioms procAtH_of_solana
end
end AspisE2E.PortH.G1
