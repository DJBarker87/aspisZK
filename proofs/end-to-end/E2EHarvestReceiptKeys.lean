import E2EHarvestBalanceFootprint
set_option autoImplicit false
noncomputable section
namespace AspisE2E.PortH.RuntimeNP

open Aeneas Aeneas.Std AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment
open AspisRefine.Pool AspisRefine.NativeSol AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.InvocationEnv7 AspisRefine.BorrowFix43
open AspisR1 OraclePortStoredExperimentC4 SpendRelation FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustAlloc AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.Exhaustiveness
open AspisE2E.OracleRow AspisE2E.FaithfulVaultEffect.PortS AspisE2E.FaithfulJoin.PortS
open AspisE2E.AsmGlue.Custody AspisE2E.AsmGlue.Custody.PortS AspisE2E.PortH.G3
open AspisRefine.Pool.Combined30.PortS AspisRefine.Pool.VaultConfig.Write6.PortS
open AspisRefine.Pool.Logged28 AspisE2E.PortH.Accept AspisE2E.PortH.G4

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

variable {H : Bytes → State} {pool : solana_pubkey.Pubkey} {dc : DataCells} {lc : LamportCells}
  {env : InvocationSyscalls7} {accounts : Slice solana_account_info.AccountInfo} {data : Slice U8}
  {runs : List (Submission Bytes State EntryContext Bool)}

open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisRefine.Pool.Combined30 AspisE2E.PortH.Night.Sha

open AspisE2E.CostK
open AspisE2E.DriverReplay (project)
open AspisV8R19.OracleProgramOps



open AspisE2E.PortH.G1.DepositOccurrences AspisE2E.PortH.Night.AttemptedCalls
attribute [local instance] Classical.propDecidable

open AspisE2E.F16BoundCorollary.PortS (answer answer_eq answer_ok)

abbrev ReceiptKey := processor.PoolCpiRuntimeV1 Unit × solana_pubkey.Pubkey ×
  Slice solana_account_info.AccountInfo × Slice U8 × List (Entry32 Unit)

def rootKey (pool : solana_pubkey.Pubkey) : Execution21 → Option ReceiptKey
  | .call ix infos _ _ _ _ _ => some (solana,pool,infos,ix.data.slice,[])
  | _ => none

def returnKey : VisibleCall → Option ReceiptKey
  | ⟨.direct _ _,_⟩ => none
  | ⟨.terminal c, r, _⟩ =>
    match answer r with
    | some ((.Ok (),_,_),_) => some (c.inst,c.pool,c.accounts,c.data,c.initial)
    | _ => none

theorem key_of_delivery {e : Execution21} {event : VisibleCall} (h : delivered pool e event) :
    rootKey pool e = returnKey event := by
  cases e with
  | atom => contradiction
  | seq => contradiction
  | call ix infos sg b a ok body =>
    obtain ⟨slot,rent,out,own,rfl⟩ := h
    simp only [rootKey,returnKey,terminalInput,answer_ok]

theorem delivery_of_key {e : Execution21} {event : VisibleCall} (term : terminalRoot pool e)
    (eq : rootKey pool e = returnKey event) : delivered pool e event := by
  cases e with
  | atom => contradiction
  | seq => contradiction
  | call ix infos sg b a ok body =>
    rcases event with ⟨c,r,own⟩
    cases c with
    | direct => contradiction
    | terminal c =>
      rcases c with ⟨inst,pid,accounts,data,slot,rent,⟨⟩,⟨⟩,initial⟩
      simp only [rootKey,returnKey] at eq
      split at eq
      · rename_i out read
        have returned := (answer_eq _ _).mp read
        simp only [Option.some.injEq,Prod.mk.injEq] at eq
        rcases eq with ⟨rfl,rfl,rfl,rfl,rfl⟩
        subst r
        exact ⟨slot,rent,out,own,rfl⟩
      · contradiction

#print axioms delivery_of_key
#print axioms key_of_delivery
end AspisE2E.PortH.RuntimeNP
