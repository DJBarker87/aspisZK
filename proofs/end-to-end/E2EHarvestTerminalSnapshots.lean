import E2EHarvestSnapshot
import E2EPortHNightVerifierOccurrence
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


open AspisE2E.PortH.G1 AspisE2E.PortH

open AspisRefine.State.MarkerFold33.PortS AspisRefine.Pool.InvocationEnv7.PortS

theorem terminal_snapshots
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (slot : U64) (rent : solana_rent.Rent) (out : List (Entry32 Unit))
    (sourceSlot : U64) (sourceRent : solana_rent.Rent)
    (source : List (Entry32 Unit))
    (src : run32S solanaSpec solana pool accounts data sourceSlot sourceRent () [] =
      .ok ((.Ok (), ()), source))
    (trace : terminalWithDigest (sharedDigest H) (oracleSpec dc lc H) solana pool accounts data
      slot rent () () [] = .ok ((.Ok (), (), ()), out)) :
    OnReplies source (fun ix infos _ => SnapshotAccepted dc lc H ix infos) := by
  let inst := solana
  let runtime := ()
  let after := ()
  obtain ⟨inputs, layout, marker, plan, fee, created, runtime1, runtime2, verified, host1, master, image,
    preparedLog, verifiedLog, settledLog, feeLog, loaded, prepared, verification, _, settled, paid, _, written⟩ :=
    run32_stagesS inst pool accounts data sourceSlot sourceRent runtime after source src
  obtain ⟨prep, hp, _⟩ := liftTrace30_inv _ [] _ _ prepared
  obtain ⟨log30, run30, outEq⟩ := liftTrace30_inv _ preparedLog verifiedLog _ verification
  obtain ⟨ix, infos, program, bytes, called, logEq, readonly⟩ :=
    verifyTrace_readonlyS (sp := solanaSpec) metas pool accounts inputs layout sourceSlot () verified host1 [] log30 run30
  have shifted := verify_shift solanaSpec pool accounts inputs layout sourceSlot [] _ _ run30 prep
  rw [List.append_nil] at shifted
  have accepted := snapshot_shared_call metas slot rent out sourceSlot sourceRent inputs layout
    loaded hp shifted ix infos (.Ok (some (program,bytes))) (by rw [logEq]; rfl) trace
  have pre := prepareTrace32_noVerifierAppend inst pool accounts inputs sourceRent runtime runtime1 _ _ _ prepared
  have debit := settleTrace32_noVerifierAppend inst runtime1 runtime2 accounts master layout.token_start
    plan verifiedLog settledLog settled
  have feeSuffix : NoVerifierAppend settledLog feeLog := by
    cases fee with
    | none => exact paid.2 ▸ NoVerifierAppend.refl settledLog
    | some payment =>
      exact feeTrace32_noVerifierAppend inst runtime2 after accounts master layout.token_start
        inputs.withdrawal payment settledLog feeLog paid
  have writes := terminalWrites32_noVerifierAppend accounts layout inputs verified image created feeLog source written
  have suffix := debit.trans (feeSuffix.trans writes)
  rw [outEq, logEq] at suffix
  have single := (verifier_at_append _ pre suffix).2
  intro i xs ret mem _
  have member : VerifierRecord.invoke_for_return_data () () i xs (.Ok ret) ∈ verifierRecords source :=
    List.mem_filterMap.mpr ⟨_, mem, rfl⟩
  rw [single] at member
  change _ ∈ [_] at member
  cases List.mem_singleton.mp member
  exact accepted

#print axioms terminal_snapshots
end AspisE2E.PortH.RuntimeNP
