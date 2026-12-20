import E2EHarvestConcreteSolvency
import E2EHarvestLiveReport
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


open AspisE2E.Interactive

theorem successful_frame_receipt_live {S : Type}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (n : Nat) (state : S) (padding : EntryContext)
    :
    let driver := canonicalShaCampaign dc lc select step n state []
    let fs := (eval H driver).2
    (receiptContexts dc lc padding fs).Sublist (runs.map Submission.context) →
    successFrame fs pool accounts data →
    ∃ r ∈ runs,
      OracleTerminalVerifierCall H pool accounts data r.context := by
  intro driver fs retained found
  obtain ⟨slot, rent, out, own, hist, mem⟩ := found
  have value := ((canonicalShaCampaign_trace dc lc select step H n state []).2.2 _ mem).1
  obtain ⟨ctx, here, hc⟩ := shared_receipt (dc := dc) (lc := lc) (H := H) (pool := pool)
    (accounts := accounts) (data := data) metas clone padding slot rent out value.symm
  have all : ctx ∈ receiptContexts dc lc padding fs := by
    obtain ⟨record, hr, eqr⟩ := List.mem_map.mp here
    exact List.mem_map.mpr ⟨record, List.mem_flatMap.mpr ⟨_, mem, hr⟩, eqr⟩
  obtain ⟨r,hr,eqr⟩ := List.mem_map.mp (retained.subset all)
  exact ⟨r,hr,eqr.symm ▸ hc⟩

#print axioms successful_frame_receipt_live
theorem identify_any_slot_live {S : Type} (e : Execution21)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (n : Nat) (state : S) (padding : EntryContext)
    :
    let driver := canonicalShaCampaign dc lc select step n state []
    let fs := (eval H driver).2
    (receiptContexts dc lc padding fs).Sublist (runs.map Submission.context) →
    (terminalRoot pool e → successAt fs pool e) →
    RootCallIdentifiedAt dc lc H (runs) env pool e := by
  intro driver fs retained found
  cases e <;> try exact True.intro
  rename_i ix accounts _ _ _ _ _
  intro hp ctx hCtx
  have hc := hCtx
  obtain ⟨clock, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hClock, _, loaded, _⟩ := hc
  have magic := AspisE2E.PoolPoseidonBridge.load_terminal_inputs_magic loaded
  obtain ⟨slot, rent, out, own, hist, mem⟩ := found ⟨hp, magic⟩
  have value := ((canonicalShaCampaign_trace dc lc select step H n state []).2.2 _ mem).1
  have here := shared_context_any_slot padding slot rent out ctx hCtx value.symm
  have all : ctx ∈ receiptContexts dc lc padding fs := by
    obtain ⟨record, hr, eqr⟩ := List.mem_map.mp here
    exact List.mem_map.mpr ⟨record, List.mem_flatMap.mpr ⟨_, mem, hr⟩, eqr⟩
  obtain ⟨r,hr,eqr⟩ := List.mem_map.mp (retained.subset all)
  exact ⟨r,hr,eqr⟩

#print axioms identify_any_slot_live
end AspisE2E.PortH.RuntimeNP
