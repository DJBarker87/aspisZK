import E2EHarvestConcreteTx
import E2EHarvestReceiptOrder

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.RuntimeNP

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Payment AspisRefine.Pool AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.NativeSol AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisE2E.PortH AspisE2E.PortH.G3 AspisE2E.PortH.G4 AspisE2E.PortH.Night.Sha
open AspisE2E.OracleRow AspisE2E.AsmGlue.Custody AspisE2E.AsmGlue.Custody.PortS

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
attribute [local instance] Classical.propDecidable

/-- The original dispatcher arguments and returned terminal log.
The environment comes from the committed source classification. -/
structure NativeReceiptSource where
  env : InvocationSyscalls7
  clock : solana_clock.Clock
  rent : solana_rent.Rent
  log : List (Entry32 Unit)

def nativeReceiptAt (pool : solana_pubkey.Pubkey) (e : Execution21)
    (source : NativeReceiptSource) : Prop :=
  match e with
  | .call ix infos _ _ _ ok _ =>
      ix.program_id = pool ∧ ok = true ∧
      source.env.clock = .ok (.Ok source.clock) ∧ source.env.rent = .ok (.Ok source.rent) ∧
      terminalTrace32S (sp := solanaSpec) solana pool infos ix.data.slice source.clock.slot
        source.rent () () [] = .ok ((.Ok (), (), ()), source.log)
  | _ => False

theorem native_receipt_of_root
    {dc : DataCells} {lc : LamportCells} {pool : solana_pubkey.Pubkey}
    {bytes : PoolCellBytes} {lamports : PoolCellLamports}
    {natives : List NativeVaultSpec} {create : SignedCopyOneSemantics}
    {u v : InvocationPostState} {s : SignedInvocationPostState} {w : WriteDataPostState}
    {lp : TransferLamportsPostState} {e : Execution21}
    (root : ConcreteRoot dc lc pool bytes lamports natives create u s v w lp e)
    (terminal : terminalRoot pool e) :
    ∃ source : NativeReceiptSource, nativeReceiptAt pool e source := by
  cases root with
  | nonPoolRoot _ _ _ _ _ _ _ foreign _ _ _ _ _ => exact False.elim (foreign terminal.1)
  | poolRoot env root success entry _ _ _ _ =>
    cases entry with
    | mk ix infos sg before after ok body eq prog proc _ _ _ _ _ =>
      cases eq
      obtain ⟨clock, rent, rt, clockRun, rentRun, terminalRun⟩ :=
        processAt7V_terminal_of_magic solanaSpec.host env pool infos ix.data.slice proc terminal.2
      unfold processTerminalV at terminalRun
      obtain ⟨⟨answer, _, _⟩, returned, projected⟩ :=
        AspisRefine.Pool.bind_ok_inv _ _ _ terminalRun
      have same : answer = .Ok () := congrArg Prod.fst (Result.ok_injective projected)
      subst answer
      have trace := terminalTrace32_simulationS (sp := solanaSpec)
        solana pool infos ix.data.slice clock.slot rent () () []
      unfold Projects at trace
      rw [returned] at trace
      obtain ⟨⟨out, log⟩, logged, eq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ trace
      have outEq : out = (.Ok (), (), ()) := Result.ok_injective eq
      subst out
      exact ⟨⟨env, clock, rent, log⟩, prog, success, clockRun, rentRun, logged⟩

/-- Every committed terminal occurrence has the actual source clock,
rent and return. The list retains repeats and ignores tentative
successes from failed transactions. -/
theorem ordered_native_receipt_sources
    {dc : DataCells} {lc : LamportCells} {pool system : solana_pubkey.Pubkey}
    {bytes : PoolCellBytes} {lamports : PoolCellLamports}
    {natives : List NativeVaultSpec} {create : SignedCopyOneSemantics}
    {u v : InvocationPostState} {s : SignedInvocationPostState} {w : WriteDataPostState}
    {lp : TransferLamportsPostState}
    (ts : List ObservedTransaction13)
    (source : ∀ t ∈ ts, ConcreteTx dc lc pool system bytes lamports natives create u s v w lp t) :
    ∃ receipts : List NativeReceiptSource,
      List.Forall₂ (nativeReceiptAt pool) (committedTerminals pool ts) receipts := by
  have atOne : ∀ e ∈ committedTerminals pool ts,
      ∃ receipt, nativeReceiptAt pool e receipt := by
    intro e member
    obtain ⟨t, txMem, rootMem⟩ := List.mem_flatMap.mp member
    by_cases committed : t.1.committed = true
    · have root := source t txMem
      simp only [ConcreteTx, committed, ite_true] at root
      simp only [committed, ite_true, List.mem_filter] at rootMem
      exact native_receipt_of_root (root.2.2 e rootMem.1) (of_decide_eq_true rootMem.2)
    · simp [committed] at rootMem
  revert atOne
  induction committedTerminals pool ts with
  | nil => intro _; exact ⟨[], .nil⟩
  | cons root tail ih =>
      intro atOne
      obtain ⟨receipt, here⟩ := atOne root List.mem_cons_self
      obtain ⟨receipts, rest⟩ := ih (fun e he => atOne e (List.mem_cons_of_mem _ he))
      exact ⟨receipt :: receipts, .cons here rest⟩

#print axioms native_receipt_of_root
#print axioms ordered_native_receipt_sources
end AspisE2E.PortH.RuntimeNP
