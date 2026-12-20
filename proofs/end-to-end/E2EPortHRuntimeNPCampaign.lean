import E2EPortHRuntimeNPJoin

/-!
# Campaign evidence for Pool calls at the invocation environment

The universal slot and rent in the native campaign clause occur only in its
antecedent. Any successful handler forces ASQ8. Reconstruct the actual
invocation at that prefix and identify its verifier context in the campaign.
-/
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

/-- Reconstruct the verifier context of the actual invocation. No deposit,
write, state endpoint, extraction or campaign premise enters this step. -/
theorem oracleCall_of_proc_magic
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (hProc : processAt7V (oracleSpec dc lc H).host env pool accounts data = .ok (.Ok ()))
    (hMagic : data.val.take 4 = [65#u8, 83#u8, 81#u8, 56#u8]) :
    ∃ c, RootCallCtx dc lc H env pool accounts data c ∧ OracleTerminalVerifierCall H pool accounts data c := by
  obtain ⟨clock, rent, rt, hClock, hRent, hTerm⟩ :=
    processAt7V_terminal_of_magic _ env pool accounts data hProc hMagic
  unfold processTerminalV at hTerm
  obtain ⟨⟨r, rt1, hostOut⟩, hW, hTerm⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hTerm
  have hr : r = .Ok () := congrArg Prod.fst (Result.ok_injective hTerm)
  subst hr
  have hp := terminalTrace_simulationS (sp := oracleSpec dc lc H)
    solana pool accounts data clock.slot rent () () []
  unfold Projects at hp
  rw [hW] at hp
  obtain ⟨⟨ans, log⟩, hTr, he⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hp
  have ha : ans = (.Ok (), rt1, hostOut) := Result.ok_injective he
  subst ans
  obtain ⟨inputs, layout, marker, plan, feePlan, created, rtPrep, _, verified, host1, _, _,
    l1, l2, _, _, hLoad, hPrep, hVer, _, _, _⟩ :=
    terminal_source_stagesS solana pool accounts data clock.slot rent () rt1 hostOut log hTr
  obtain ⟨cpiIx, cpiInfos, answer, _, c, hLog, _, _, hOwned, hCProg, hCData, hCall⟩ :=
    verifyTraceS_oracle_call_lane metas clone dc lc H pool accounts inputs layout clock.slot
      verified host1 l1 l2 hVer
  obtain ⟨req, bytes, hReq, hData, hEntry, _⟩ := hCall
  exact ⟨c, ⟨clock, rent, inputs, layout, marker, plan, feePlan, created, rtPrep, l1, verified, host1, l2,
      cpiIx, cpiInfos, answer, hClock, hRent, hLoad, hPrep, hVer, hLog, hOwned, hCProg, hCData⟩,
    ⟨inputs, req, bytes, hLoad, hReq, hData, hEntry⟩⟩

/-- Exact last conjunct of poolEvidence, for the root's own account and byte slices. -/
def terminalCampaign (sp : TerminalSpec) (H : Bytes → State) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (runs : List (Submission Bytes State EntryContext Bool)) : Prop :=
  ∀ (slot : U64) (rent : solana_rent.Rent),
    pair_forest.process_pair_forest_terminal_with_host_v1 solana sp.host pool accounts data slot rent () () =
      .ok (.Ok (), (), ()) →
    ∃ r ∈ runs, OracleTerminalVerifierCall H pool accounts data r.context

theorem magic_of_terminal {sp : TerminalSpec} {slot : U64} {rent : solana_rent.Rent}
    (h : pair_forest.process_pair_forest_terminal_with_host_v1 solana sp.host pool accounts data slot rent () () =
      .ok (.Ok (), (), ())) :
    data.val.take 4 = [65#u8, 83#u8, 81#u8, 56#u8] := by
  obtain ⟨_, _, _, _, _, _, _, _, hLoad, _⟩ :=
    terminal_entrypoint_stages_with_layout solana sp.host pool accounts data slot rent () () () () h
  exact AspisE2E.PoolPoseidonBridge.load_terminal_inputs_magic hLoad

theorem campaign_of_nonterminal {sp : TerminalSpec}
    (hMagic : data.val.take 4 ≠ [65#u8, 83#u8, 81#u8, 56#u8]) :
    terminalCampaign sp H pool accounts data runs :=
  fun _ _ h => False.elim (hMagic (magic_of_terminal h))

theorem campaign_of_identified
    {ix : solana_instruction.Instruction} {sg : List solana_pubkey.Pubkey}
    {b a : PhysicalAccountState} {ok : Bool} {body : Execution21}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (hProg : ix.program_id = pool)
    (hProc : processAt7V (oracleSpec dc lc H).host env pool accounts ix.data.slice = .ok (.Ok ()))
    (hId : RootCallIdentifiedAt dc lc H runs env pool (.call ix accounts sg b a ok body)) :
    terminalCampaign (oracleSpec dc lc H) H pool accounts ix.data.slice runs := by
  intro _ _ h
  obtain ⟨c, hCtx, hCall⟩ := oracleCall_of_proc_magic metas clone hProc (magic_of_terminal h)
  obtain ⟨r, hr, he⟩ := hId hProg c hCtx
  exact ⟨r, hr, by rw [he]; exact hCall⟩

#print axioms oracleCall_of_proc_magic
#print axioms magic_of_terminal
#print axioms campaign_of_nonterminal
#print axioms campaign_of_identified
end AspisE2E.PortH.RuntimeNP
