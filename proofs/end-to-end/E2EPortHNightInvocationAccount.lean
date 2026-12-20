import E2EPortHNightInvocationCost
import E2EPortHG1ReplayOutcome

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Cost

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisE2E.OracleRow AspisE2E.PoolCostF AspisE2E.PoolCostF.PortS
open AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS
open AspisContracts.CoreSliceIteratorModel

def invocationCount (sp : TerminalSpec) (env : InvocationSyscalls7) (sub : PoolSubmission) : Nat :=
  countOf (processCountedAt sp env sub.program_id sub.accounts sub.data 0)

theorem invocationCount_spec (sp : TerminalSpec) (env : InvocationSyscalls7)
    (view : FieldView2) (proj : FieldProjection2 view) (sub : PoolSubmission) :
    processCountedAt sp env sub.program_id sub.accounts sub.data 0 =
      outc (processAt7V sp.host env sub.program_id sub.accounts sub.data)
        (invocationCount sp env sub) ∧ invocationCount sp env sub ≤ 64 := by
  obtain ⟨n, hn, run⟩ := processCountedAt_sim sp env view proj
    sub.program_id sub.accounts sub.data 0
  exact countOf_spec _ _ n (by omega) run

/-- Read the cost at the same invocation as the returned log, on either
returned Pool result. No agreement with the frozen syscall values is needed. -/
theorem invocationCount_of_trace (sp : TerminalSpec) (env : InvocationSyscalls7)
    (view : FieldView2) (proj : FieldProjection2 view) (sub : PoolSubmission)
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (log : List (AspisRefine.Pool.Combined32.Entry32 processor.SolanaPoolCpiRuntimeV1))
    (trace : processTraceAt7S sp env sub.program_id sub.accounts sub.data [] = .ok (answer, log)) :
    processCountedAt sp env sub.program_id sub.accounts sub.data 0 =
      .ok (.ok answer, invocationCount sp env sub) ∧ invocationCount sp env sub ≤ 64 := by
  have outcome := (AspisE2E.PortH.G1.processAt7V_logged_iff sp env
    sub.program_id sub.accounts sub.data answer).mpr ⟨log, trace⟩
  simpa only [outcome, outc_ok] using invocationCount_spec sp env view proj sub

/-- Sum the instrumented Poseidon2 counts at the supplied environments of
the original indexed Pool stream, preserving all occurrences. -/
def reductionQueriesAt (sp : TerminalSpec) {k : Nat} (r : CampaignRun k)
    (env : Fin k → InvocationSyscalls7) (own : Nat) : Nat :=
  own + (∑ i, extCount (r.ext i)) + ∑ i, invocationCount sp (env i) (r.sub i)

theorem reductionQueriesAt_le (sp : TerminalSpec) (chunks : poolChunksM31_12)
    {k : Nat} (r : CampaignRun k) (env : Fin k → InvocationSyscalls7) (own : Nat) :
    reductionQueriesAt sp r env own ≤ own + 8064 * k := by
  obtain ⟨view, proj, _⟩ := full_implies_eight2 chunks
  have ext : (∑ i, extCount (r.ext i)) ≤ ∑ _i : Fin k, 8000 :=
    Finset.sum_le_sum fun i _ => extCount_le (r.ext i)
  have pool : (∑ i, invocationCount sp (env i) (r.sub i)) ≤ ∑ _i : Fin k, 64 :=
    Finset.sum_le_sum fun i _ => (invocationCount_spec sp (env i) view proj (r.sub i)).2
  have extTotal : (∑ _i : Fin k, 8000) = 8000 * k := by simp [mul_comm]
  have poolTotal : (∑ _i : Fin k, 64) = 64 * k := by simp [mul_comm]
  unfold reductionQueriesAt
  omega

theorem reductionQueriesAt_frozen (sp : TerminalSpec) {k : Nat}
    (r : CampaignRun k) (own : Nat) :
    reductionQueriesAt sp r (fun _ => frozenSyscalls7) own =
      CampaignRun.reductionQueriesS sp r own := by
  simp only [reductionQueriesAt, CampaignRun.reductionQueriesS, invocationCount,
    processCountedAt_frozen, PoolSubmission.countS]

#print axioms invocationCount_spec
#print axioms invocationCount_of_trace
#print axioms reductionQueriesAt_le
#print axioms reductionQueriesAt_frozen

end AspisE2E.PortH.Night.Cost
