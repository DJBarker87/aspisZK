import E2EPortHM2Z3
import E2EPortHAccept

/-!
# E2EPortHM2Z4: `E2EPortHAccept` for `F16SequenceHypsSZ` without `zeroAssign`

Mechanical parallel copy of the declarations of the original module that depend (directly or through other copied declarations)
on `F16SequenceHypsS`, with the dependency renamed by the suffix `Z`; the originals are unchanged.  Statements and proofs are those
of the originals except where `F16SequenceHypsSZ` (E2EPortHM2Bound) differs from `F16SequenceHypsS`: the field `zeroAssign` is
absent, the Pool-root `poolExtra` predicate additionally carries the adopted row `ZRowS`, and the initialize root has `hInitZ32`.
No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.Accept

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine.Payment AspisRefine.Pool
open AspisRefine.State AspisRefine.State.Log5 AspisRefine.State.Runtime6
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.State.Fold8
open AspisRefine.State.MarkerFold33
open AspisSequenceInvariants.NativeBounds32
open AspisE2E.ForestBase AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore AspisE2E.F16BoundCorollary
open AspisE2E.PortH
open AspisRefine.Pool.Combined30.PortS AspisRefine.Pool.VaultConfig.Write6.PortS
open AspisE2E.PoolDispatch32.PortS AspisE2E.CheckpointRoots.PortS

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. The logged verifier stage carries the planned request bytes -/

/-- **Acceptance from the restated entrypoint premise.**  A Pool terminal root whose restated entrypoint
premise holds at world `H` under `env` has a verifier-call context (`RootCallCtx`), and that context
carries the root's request and is accepted by the world-`H` verifier (`RequestSubmittedAt`).  The rows
used are fields of the same master's world-`H` bundle `h`. -/
theorem callCtx_acceptedZ (dc : DataCells) (lc : LamportCells)
    (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (h : F16SequenceHypsHZ dc lc H pool token system master masterBytes cellBytes cellLamports
      initTx rest before after)
    {env : InvocationSyscalls7} {ix : solana_instruction.Instruction}
    {infos : Slice solana_account_info.AccountInfo} {sg : List solana_pubkey.Pubkey}
    {b a : PhysicalAccountState} {ok : Bool} {body : Execution21}
    (hEp : PoolRootEntrypointF16S (oracleSpec dc lc H) env pool cellBytes cellLamports
      h.u h.s h.v h.w h.lamportPost (.call ix infos sg b a ok body))
    {inputs : pair_forest.TerminalInputsV1}
    (hL : pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs)) :
    ∃ c, RootCallCtx dc lc H env pool infos ix.data.slice c ∧
      AspisE2E.Close.RequestSubmittedAt H inputs.request c := by
  cases hEp with
  | mk ix' infos' sg' b' a' ok' body' hEq hProg hProc hFaith hBounds32 hEO hED hEL =>
  cases hEq
  rcases processAt7_dispatch_faithful_f16S env pool infos ix.data.slice h.u h.s h.v h.w h.lamportPost _
      hProc hFaith with
    ⟨rent, log30, hRent, _, _, hPl, _, _⟩ | ⟨rent, log30, hRent, _, _, hPl, _, _⟩ |
    ⟨rent, log30, hRent, _, _, hPl, _, _⟩ | ⟨clock, rent, log32, hClock, hRent, hRun32, hTr32, _, hF32, _⟩
  · exact absurd hL (AspisE2E.PoolDispatch32.initialize_load_terminal_ne solana pool infos ix.data.slice
      rent () () hPl inputs)
  · exact absurd hL (AspisE2E.PoolDispatch32.checkpoint_load_terminal_ne solana pool infos ix.data.slice
      rent () () hPl inputs)
  · exact absurd hL (AspisE2E.PoolDispatch32.deposit_load_terminal_ne solana pool infos ix.data.slice
      rent () () hPl inputs)
  · obtain ⟨log30, hRun30, _, _⟩ :=
      run32_to_run30_data_ownerS pool h.eqRow h.clone h.metas h.createExecute h.createBoundary
        h.createMeta h.allocateMeta h.assignMeta h.transferMeta h.invoke h.verifierBoundary
        h.u h.s h.v h.w h.lamportPost h.unsignedFrame h.signedFrame h.createFrame h.verifierFrame
        h.writeData h.lamportBoundary cellLamports h.lamportsCarried
        infos ix.data.slice clock.slot rent log32 _ hEL hRun32 hF32 (hBounds32 _ hTr32)
    unfold runS at hRun30
    obtain ⟨⟨⟨ans, sOut, hostOut⟩, lOut⟩, hTerm, hRest⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hRun30
    have hP := Prod.mk.inj (Result.ok_injective hRest)
    have hAnsOk : ans = .Ok () := (Prod.mk.inj hP.1).1
    subst hAnsOk
    obtain ⟨inputs', layout, marker, plan, feePlan, created, rt1, rt2, verified, host1, master', image,
      l1, l2, l3, l4, hload, hp, hv, _, _, _⟩ :=
      terminal_source_stagesS solana pool infos ix.data.slice clock.slot rent () sOut hostOut lOut hTerm
    have hi : inputs' = inputs := core.result.Result.Ok.inj (Result.ok_injective (hload.symm.trans hL))
    subst hi
    obtain ⟨_, _, _, _, _, _, _, auth, h1', hHost⟩ :=
      verifyTrace_hostS pool infos inputs' layout clock.slot verified host1 l1 l2 hv
    obtain ⟨cix, cpiInfos, p, d, bReq, hinv, hl2, hb, hvec⟩ :=
      hostVerify_planS h.metas _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hHost
    have hinv' : (AspisE2E.NativeJoin.oracleVerifierRuntime dc lc H).invoke_for_return_data_v1 () cix cpiInfos =
        .ok (.Ok (some (p, d)), ()) := hinv
    dsimp only [AspisE2E.NativeJoin.oracleVerifierRuntime] at hinv'
    obtain ⟨pp, hpp, hinv'⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hinv'
    obtain ⟨rStage, hStage, hinv'⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hinv'
    cases rStage with
    | Err _ =>
      simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hinv'
    | Ok bytes =>
      refine ⟨⟨cix.program_id, pp.1, cix.data.slice, pp.2⟩,
        ⟨clock, rent, inputs', layout, marker, plan, feePlan, created, rt1, l1, verified, host1, l2, cix,
          cpiInfos, _, hClock, hRent, hload, hp, hv, hl2, hpp, rfl, rfl⟩,
        ⟨bReq, bytes, hb, ?_, hStage⟩⟩
      have hc := congrArg Slice.val (AspisRefine.Pool.byte_vector_copy _ _ hvec)
      simpa only [Array.to_slice, Slice.from_val] using hc

/-! ## 3. The identification premise (no acceptance clause) and the derived `TerminalRootsSubmitted` -/

/-- **Experiment identification at world `H`** (model premise C6, of the kind of M-F1-3's
`NativeCampaignAligned`): every committed Pool terminal root of the sequence `ts` that targets `mb` has a
syscall environment under which its restated entrypoint premise holds (the M-F1-6 premise kind that
`hF16` states at `H`) and the context of its verifier CPI at that environment is one of the campaign's
submissions.  It has no acceptance or request clause: those are derived (`callCtx_acceptedZ`).  It is
quantified over committed roots of the given sequence only, and the context is fixed by the root's
own run (`RootCallCtx`). -/
def TerminalCallsIdentifiedZ (dc : DataCells) (lc : LamportCells)
    (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
    (runs : List (AspisBlitzRustCampW2.Submission AspisV8R19.DuplexFrames.Bytes
      AspisV8R19.SourceDuplexStep.State AspisRefine.Stage2.EntryContext Bool))
    (pool : solana_pubkey.Pubkey) (mb : Array U8 32#usize)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState) (lp : AspisRefine.NativeSol.TransferLamportsPostState)
    (ts : List ObservedTransaction13) : Prop :=
  ∀ t ∈ ts, t.1.committed = true →
    ∀ ix infos sg b a ok body, Execution21.call ix infos sg b a ok body ∈ t.1.instructions →
      ix.program_id = pool →
      ∀ tInputs : pair_forest.TerminalInputsV1,
        pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok tInputs) →
        terminalPoolBytes tInputs.request = mb →
        ∃ env, PoolRootEntrypointF16S (oracleSpec dc lc H) env pool cellBytes cellLamports u s v w lp
            (.call ix infos sg b a ok body) ∧
          ∀ c, RootCallCtx dc lc H env pool infos ix.data.slice c → ∃ r ∈ runs, r.context = c

/-- The identification premise and the master's world-`H` bundle give e2e-close's
`TerminalRootsSubmitted` (acceptance derived by `callCtx_acceptedZ`). -/
theorem terminalRootsSubmitted_of_identifiedZ (dc : DataCells) (lc : LamportCells)
    (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (h : F16SequenceHypsHZ dc lc H pool token system master masterBytes cellBytes cellLamports
      initTx rest before after)
    (runs : List (AspisBlitzRustCampW2.Submission AspisV8R19.DuplexFrames.Bytes
      AspisV8R19.SourceDuplexStep.State AspisRefine.Stage2.EntryContext Bool))
    (ts : List ObservedTransaction13)
    (hI : TerminalCallsIdentifiedZ dc lc H runs pool masterBytes cellBytes cellLamports
      h.u h.s h.v h.w h.lamportPost ts) :
    AspisE2E.Close.TerminalRootsSubmitted H pool masterBytes ts runs := by
  intro t ht hc ix infos sg b a ok body hmem hP tInputs hL hM
  obtain ⟨env, hEp, hId⟩ := hI t ht hc ix infos sg b a ok body hmem hP tInputs hL hM
  obtain ⟨c, hCtx, hAcc⟩ := callCtx_acceptedZ dc lc H h hEp hL
  obtain ⟨r, hr, hrc⟩ := hId c hCtx
  exact ⟨r, hr, by rw [hrc]; exact hAcc⟩


end AspisE2E.PortH.Accept

namespace AspisE2E.Close.Headline.PortS
set_option autoImplicit false
open Aeneas Aeneas.Std AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultCons
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.NativeSol
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open FS FS2
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal
open AspisE2E.UtxoConservation AspisE2E.CampaignConservation AspisE2E.CostK
open AspisE2E.F16BoundCorollary AspisE2E.PoolLedgerRefinement
open AspisE2E.NativeJoin AspisE2E.SplJoin
open AspisE2E.AsmGlue AspisE2E.AsmGlue.Class AspisE2E.AsmGlue.Custody AspisE2E.Assembly.DS
open AspisE2E.Assembly
open AspisE2E.Close (TerminalRootsSubmitted extWOf masterLedger_spendCovers)
open AspisE2E.PortH AspisE2E.OracleRow
open AspisRefine.Pool.Combined30.PortS AspisRefine.State.MarkerFold33.PortS AspisRefine.Pool.VaultConfig.Write6.PortS AspisRefine.Pool.Combined32.PortS AspisX2.PortS AspisRefine.Pool.InvocationEnv7.PortS AspisE2E.ForestBase.PortS AspisE2E.PoolDispatch32.PortS AspisE2E.CheckpointRoots.PortS AspisE2E.LeafTreeCore.PortS AspisE2E.LeafProvenance.PortS AspisE2E.F16BoundCorollary.PortS AspisE2E.PoolLedgerRefinement.PortS AspisE2E.AsmGlue.PortS AspisE2E.Assembly.PortS AspisE2E.Close.PortS AspisE2E.Close.Headline.PortS
open AspisE2E.PortH.Accept

/-- **Native headline, f16-porth form.**  `e2e_funds_theorem_native_porthZ` with `hSubmitted` replaced by the
identification premise `hIdent` (no acceptance or request clause): acceptance of each committed terminal
root's world-`H` verifier call is derived from the restated entrypoint premise
(`terminalRootsSubmitted_of_identifiedZ`, `callCtx_acceptedZ`). -/
theorem e2e_funds_theorem_native_porth_identZ
    (dc : AspisRefine.Payment.DataCells) (lc : AspisRefine.Payment.LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (adv : Adversary Bytes State EntryContext) (kV Q : Nat)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H kV [] [] ≤ Q)
    (g : Bytes → State)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (rows : DoubleSpendRowsE2E pool token system cellBytes cellLamports)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (hSeq : ∀ H, Transactions13 (ts H) (before H) (after H))
    (natives : List NativeVaultSpec)
    (hClass : ∀ H, ∀ t ∈ ts H, TxClassE2E H pool system cellBytes cellLamports rows.createExecute
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost natives
      (campaignRunsV D d adv kV H) t)
    (hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin)
    (hNatInit : ∀ nv ∈ natives, ∀ H, NativeVaultShape pool (before H nv.vaultKey) ∧
      nv.rentMin ≤ (before H nv.vaultKey).copied_lamports.val)
    (masters : List (MasterLedgerSZ (oracleSpec dc lc) pool token system cellBytes cellLamports))
    (hSuffix : ∀ L ∈ masters, ∀ H, ∃ pre, ts H = pre ++ (L.initTx H :: L.rest H))
    -- replaces `hSpendCovers`:
    (hExtW : ∀ L ∈ masters, L.extW = extWOf D d adv kV L.events)
    -- replaces `hSubmitted` (identification only; acceptance derived from the restated hProc):
    (hIdent : ∀ L ∈ masters, ∀ H, AspisE2E.PortH.Accept.TerminalCallsIdentifiedZ dc lc H
      (campaignRunsV D d adv kV H) pool L.masterBytes cellBytes cellLamports
      (L.hF16 H).u (L.hF16 H).s (L.hF16 H).v (L.hF16 H).w (L.hF16 H).lamportPost
      (L.initTx H :: L.rest H))
    (Q_P kP Q_P_tot : Nat)
    (hAcct : AspisE2E.PoolCostF.QueryAccountAll Q_P kP Q_P_tot)
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair (domV D d adv kV) g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ L ∈ masters, ∀ H coins,
      SeqPoseidon2Collision (L.events H) (L.extW H coins) → collFound (H, coins))
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair (domV D d adv kV) g) Q_P_tot
      epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ L ∈ masters, ∀ H coins,
      SeqNoteCommitmentZeroPreimage (L.events H) (L.extW H coins) → zeroPreFound (H, coins))
    (K : Nat) (hkV : kV ≤ K) (hkP : kP ≤ K) (hK : 1 ≤ K) :
    (∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup) ∧
    (∀ nv ∈ natives, ∀ H, NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
    campaignMass (domV D d adv kV) g
      (E2EFundsBadNativeSZ (oracleSpec dc lc) D d adv kV pool token system cellBytes cellLamports ts before after
        natives masters) ≤
      e2eBoundSlack Q Q_P K :=
  e2e_funds_theorem_native_porthZ dc lc D d ContractAny ContractReserve adv kV Q budget g pool token system cellBytes cellLamports hChunks rows ts before after hSeq natives hClass hNatRent hNatInit masters hSuffix hExtW (fun L hL H => AspisE2E.PortH.Accept.terminalRootsSubmitted_of_identifiedZ dc lc H (L.hF16 H) _ _ (hIdent L hL H)) Q_P kP Q_P_tot hAcct collFound hP2Coll hReduceColl zeroPreFound hZeroPre hReduceZero K hkV hkP hK


end AspisE2E.Close.Headline.PortS

