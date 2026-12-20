import E2EPortHG1ReplayTerminal

namespace AspisE2E.PortH.G1

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS

set_option autoImplicit false
noncomputable section

variable (a b : TerminalSpec)
    (write : ∀ host bytes after, a.srd host bytes = .ok after → b.srd host bytes = .ok after)
    (env : InvocationSyscalls7)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)

include write

theorem run32S_replay {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (slot : U64) (rent : solana_rent.Rent) (r : R) :
    Replay32 a b (run32S a inst pool accounts data slot rent r)
      (run32S b inst pool accounts data slot rent r) := by
  unfold run32S
  refine Replay32.bind (terminalTrace32S_replay a b write _ _ _ _ _ _ _ _) ?_
  rintro ⟨answer, state, _⟩ initial z out h
  have he := Result.ok_injective h
  exact ⟨[], by rw [List.append_nil]; exact (congrArg Prod.snd he).symm, fun _ => h⟩

/-- The three nonterminal handlers are common to both hosts. Replay the
terminal handler only on the branch that calls it. Keep the outer syscall
error distinct from the handler result. -/
theorem dispatchTraceAt7S_replay :
    Replay32 a b (dispatchTraceAt7S a env pool accounts data)
      (dispatchTraceAt7S b env pool accounts data) := by
  unfold dispatchTraceAt7S
  repeat' first
    | (refine Replay32.bind Replay32.plain_same ?_; intro x)
    | (refine Replay32.bind Replay32.lift_same ?_; rintro ⟨_, _⟩)
    | (refine Replay32.bind (run32S_replay a b write pool accounts data _ _ _ _) ?_; rintro ⟨_, _⟩)
    | apply Replay32.plain_same
    | (fail_if_no_progress dsimp only)
    | split

/-- Replay the Pool entrypoint at the same per-invocation syscall values,
including the initial return-data reset, the stack and length checks and
the second reset on a handler error. -/
theorem processTraceAt7S_replay :
    Replay32 a b (processTraceAt7S a env pool accounts data)
      (processTraceAt7S b env pool accounts data) := by
  unfold processTraceAt7S
  iterate 4 (refine Replay32.bind Replay32.plain_same ?_; intro x)
  refine Replay32.bind Replay32.plain_same ?_
  intro cf
  cases cf with
  | Break _ => exact Replay32.plain_same
  | Continue _ =>
    dsimp only
    split
    · exact Replay32.plain_same
    · refine Replay32.bind (dispatchTraceAt7S_replay a b write env pool accounts data) ?_
      intro result
      cases result with
      | Err _ => exact Replay32.plain_same
      | Ok handler =>
        cases handler with
        | Ok _ => exact Replay32.plain_same
        | Err _ =>
          exact Replay32.bind Replay32.plain_same (fun _ =>
            Replay32.bind Replay32.plain_same (fun _ => Replay32.plain_same))

#print axioms run32S_replay
#print axioms dispatchTraceAt7S_replay
#print axioms processTraceAt7S_replay
end
end AspisE2E.PortH.G1
