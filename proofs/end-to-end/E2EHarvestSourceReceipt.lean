import E2EHarvestCanonicalInvocation
import E2EPortHNightLocalShaReplay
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

theorem source_receipt
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (padding : EntryContext)
    (slot : U64) (rent : solana_rent.Rent) (out : List (Entry32 Unit))
    (trace : terminalTrace32S (oracleSpec dc lc H) solana pool accounts data slot rent () () [] =
      .ok ((.Ok (), (), ()), out)) :
    ∃ c ∈ (verifierRecords out).map (recordContext dc lc padding),
      OracleTerminalVerifierCall H pool accounts data c := by
  obtain ⟨inputs, layout, ready, plan, fp, created, r1, r2, verified, host, master, image,
    l1, l2, l3, l4, loaded, _, hv, _, hs, hf, _, hw⟩ :=
    terminalTrace32_stagesS solana pool accounts data slot rent () () () () [] out trace
  obtain ⟨log, run30, eq⟩ := liftTrace30_inv _ l1 l2 _ hv
  obtain ⟨ix, infos, ret, _, c, hl, _, _, snap, pid, bytes, call⟩ :=
    verifyTraceS_oracle_call_lane metas clone dc lc H pool accounts inputs layout slot
      verified host [] log run30
  obtain ⟨req, answer, enc, msg, ok, _⟩ := call
  have fee : NoVerifierAppend l3 l4 := by
    cases fp with
    | none => exact hf.2 ▸ NoVerifierAppend.refl _
    | some p =>
      exact feeTrace32_noVerifierAppend solana r2 () accounts master layout.token_start
        inputs.withdrawal p l3 l4 hf
  obtain ⟨tail, he, _⟩ := ((settleTrace32_noVerifierAppend solana r1 r2 accounts master
    layout.token_start plan l2 l3 hs).trans fee).trans
      (terminalWrites32_noVerifierAppend accounts layout inputs verified image created l4 out hw)
  refine ⟨c, List.mem_map.mpr ⟨.invoke_for_return_data () () ix infos ret, ?_, ?_⟩,
    inputs, req, answer, loaded, enc, msg, ok⟩
  · rw [he, eq, hl]
    apply List.mem_filterMap.mpr
    exact ⟨.verifier (.invoke_for_return_data () () ix infos ret),
      List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)), rfl⟩
  · simp only [recordContext, snap, Result.match.ok, ← pid, ← bytes]

#print axioms source_receipt
end AspisE2E.PortH.RuntimeNP
