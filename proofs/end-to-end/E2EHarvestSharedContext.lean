import E2EHarvestSameLayout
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


theorem shared_context (padding : EntryContext)
    (clock : solana_clock.Clock) (rent : solana_rent.Rent) (out : List (Entry32 Unit))
    (c : EntryContext) (hClock : env.clock = .ok (.Ok clock))
    (context : RootCallCtx dc lc H env pool accounts data c)
    (trace : terminalWithDigest (sharedDigest H) (oracleSpec dc lc H) solana pool accounts data
      clock.slot rent () () [] = .ok ((.Ok (), (), ()), out)) :
    c ∈ (verifierRecords out).map (recordContext dc lc padding) := by
  let slot := clock.slot
  obtain ⟨clk, oldRent, oldInputs, oldLayout, _, _, _, _, _, pre, _, _, postLog, ix,
    infos, ret, hc, _, loaded, prepSDK, verifySDK, loggedSDK, snap, pid, bytes⟩ := context
  have hclk := core.result.Result.Ok.inj (Result.ok_injective (hc.symm.trans hClock))
  subst clk
  have raw := trace
  unfold terminalWithDigest at raw
  obtain ⟨result, hLoad, raw⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ raw
  cases result with
  | Err err => cases Result.ok_injective (show Result.ok ((.Err err, (), ()), ([] : List (Entry32 Unit))) =
      Result.ok ((core.result.Result.Ok (), (), ()), out) from raw)
  | Ok inputs =>
    obtain ⟨⟨⟨prep, rt⟩, l1⟩, hp, later⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ raw
    obtain ⟨⟨⟨status, rt', host⟩, l2⟩, hvp, final⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ later
    obtain ⟨prepared, checked, hp', hvp', _, post⟩ :=
      terminalWithDigest_loaded_returns dc lc H solana pool accounts data inputs slot rent
        () () [] out _ hLoad trace
    have eqp := Result.ok_injective (hp'.symm.trans hp)
    subst prepared
    have eqv := Result.ok_injective (hvp'.symm.trans hvp)
    subst checked
    obtain ⟨tail, he, _⟩ := post
    change out = l2 ++ tail at he
    cases prep with
    | Err err =>
      change Result.ok ((core.result.Result.Err err, rt', host), l2) =
        Result.ok ((core.result.Result.Ok (), (), ()), out) at final
      cases Result.ok_injective final
    | Ok fields =>
      obtain ⟨layout, ready, plan, fp, created⟩ := fields
      cases status with
      | Err err =>
        change plain32 (Result.ok (core.result.Result.Err err, rt', host)) l2 =
          Result.ok ((core.result.Result.Ok (), (), ()), out) at final
        simp only [plain32, Aeneas.Std.bind_ok] at final
        cases Result.ok_injective final
      | Ok verified =>
        unfold verifyPrepared at hvp'
        dsimp only at hvp'
        obtain ⟨⟨⟨status, host'⟩, log'⟩, hv, rest⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hvp'
        have same : ((status, rt, host'), log') = ((.Ok verified, rt', host), l2) :=
          Result.ok_injective rest
        obtain ⟨⟨rfl, _⟩, rfl⟩ := Prod.mk.inj same |>.imp Prod.mk.inj id
        obtain ⟨log, run30, eq⟩ := liftTrace30_inv _ l1 _ _ hv
        have sameInput := core.result.Result.Ok.inj (Result.ok_injective (loaded.symm.trans hLoad))
        subst oldInputs
        have sameLayout := same_layout H inputs oldRent rent oldLayout layout prepSDK hp
        subst oldLayout
        have shifted := verify_shift (oracleSpec dc lc H) pool accounts inputs layout slot
          [] _ _ run30 pre
        rw [List.append_nil] at shifted
        have eqLog := congrArg Prod.snd (Result.ok_injective (shifted.symm.trans verifySDK))
        change pre ++ log = postLog at eqLog
        have hl := List.append_cancel_left (eqLog.trans loggedSDK)
        refine List.mem_map.mpr ⟨.invoke_for_return_data () () ix infos ret, ?_, ?_⟩
        · rw [he, eq, hl]
          apply List.mem_filterMap.mpr
          exact ⟨.verifier (.invoke_for_return_data () () ix infos ret),
            List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)), rfl⟩
        · simp only [recordContext, snap, Result.match.ok, ← pid, ← bytes]

#print axioms shared_context
end AspisE2E.PortH.RuntimeNP
