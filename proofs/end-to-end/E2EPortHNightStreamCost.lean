import E2EPortHNightPrefixRank
import E2EPortHNightInvocationAccount

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Cost

open Aeneas Aeneas.Std AspisX2
open AspisE2E.OracleRow AspisE2E.PoolCostF AspisE2E.PoolCostF.PortS
open AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS
open AspisContracts.CoreSliceIteratorModel AspisE2E.PortH.Night.Sha
open AspisE2E

/-- Entry arguments and syscall responses of a returned Pool occurrence.
The counted round below is derived from these fields. -/
structure ReturnedPool (sp : TerminalSpec) where
  instruction : solana_instruction.Instruction
  infos : Slice solana_account_info.AccountInfo
  env : InvocationSyscalls7
  answer : core.result.Result Unit solana_program_error.ProgramError
  log : List (AspisRefine.Pool.Combined32.Entry32 processor.SolanaPoolCpiRuntimeV1)
  run : processTraceAt7S sp env instruction.program_id infos instruction.data.slice [] =
    .ok (answer, log)

def ReturnedPool.submission {sp : TerminalSpec} (p : ReturnedPool sp) : PoolSubmission :=
  ⟨p.instruction.program_id, p.infos, p.instruction.data.slice⟩

abbrev PoolSteps (sp : TerminalSpec) (V : Type) := List (StreamStep (ReturnedPool sp) V)

def poolRows {sp : TerminalSpec} {V : Type} (steps : PoolSteps sp V) :=
  steps.filterMap StreamStep.poolEntry

def campaignOfSteps {sp : TerminalSpec} {V : Type} (steps : PoolSteps sp V)
    (extract : Fin (poolRows steps).length → Option ExtractorCost.SpendInstance) :
    CampaignRun (poolRows steps).length :=
  ⟨fun i => (poolRows steps)[i.val].submission, extract⟩

def environmentsOfSteps {sp : TerminalSpec} {V : Type} (steps : PoolSteps sp V)
    (i : Fin (poolRows steps).length) : InvocationSyscalls7 :=
  (poolRows steps)[i.val].env

/-- Recover the unique original position and the counted result for every
Pool charge. The original row is selected before reading its environment. -/
theorem charged_pool_row {sp : TerminalSpec} {V : Type} (steps : PoolSteps sp V)
    (extract : Fin (poolRows steps).length → Option ExtractorCost.SpendInstance)
    (view : FieldView2) (proj : FieldProjection2 view)
    (i : Fin (poolRows steps).length) :
    let p := (poolRows steps)[i.val]
    let sub := (campaignOfSteps steps extract).sub i
    let env := environmentsOfSteps steps i
    (∃! j : Nat, ∃ step, steps[j]? = some step ∧ step.poolEntry = some p ∧
      ((steps.take j).filterMap StreamStep.poolEntry).length = i.val) ∧
    processCountedAt sp env sub.program_id sub.accounts sub.data 0 =
      .ok (.ok p.answer, invocationCount sp env sub) ∧
    invocationCount sp env sub ≤ 64 := by
  dsimp only
  constructor
  · apply (pool_prefix_rank steps i.val (poolRows steps)[i.val]).mp
    exact List.getElem?_eq_getElem i.isLt
  · exact invocationCount_of_trace sp _ view proj _ _ _ (poolRows steps)[i.val].run

theorem steps_account_le {sp : TerminalSpec} {V : Type} (steps : PoolSteps sp V)
    (extract : Fin (poolRows steps).length → Option ExtractorCost.SpendInstance)
    (chunks : poolChunksM31_12) (own : Nat) :
    reductionQueriesAt sp (campaignOfSteps steps extract) (environmentsOfSteps steps) own ≤
      own + 8064 * (poolRows steps).length :=
  reductionQueriesAt_le sp chunks _ _ own

#print axioms charged_pool_row
#print axioms steps_account_le

end AspisE2E.PortH.Night.Cost
