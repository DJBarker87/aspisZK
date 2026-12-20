import E2ESplVaultCustody
import E2ETheoremA5

/-!
# E2ESplTheoremA5 — Theorem A5-SPL: End-to-End Soundness for Legacy SPL Token Pools

Extends `theoremA5` (`E2ETheoremA5.lean`, left untouched) from native SOL vaults to legacy SPL
Token vaults (`SplVaultSpec` / `SplVaultShape`) on the same frozen HVZK pin (`1b85fbcc301`), with
the exact same failure-event structure, shared SHA-256 budget `Q`, verifier cap `k`, Poseidon2
budget `Q_P_tot = Q_P_ext + f1CollisionAllowance nPre nCamp`, and sharp / legacy bounds
(`exactSoundCost Q k + epsP2Coll Q_P_tot`, `((Q+k)/2^100 + epsP2Coll Q_P_tot)`, and
`((Q+k)/2^100 + kappa(Q + k*1111) + epsP2Coll Q_P_tot)`).

Premise differences relative to native-SOL `theoremA5`:
- **Removed**: `PreprocessFeePayerOwnerRow` (not needed for SPL: `preprocess13` already preserves
  owner and data of every `token`-owned account via `preprocess13_nonDebitingSpl`) and `natives` /
  `0 < nv.rentMin` (replaced by `spls : List SplVaultSpec`, `SplVaultSpecValid pool token system sv`,
  and `SplVaultShape token sv (initialState H)`).
- **Added (ADOPTED — owner, 20 Dec 2026; scope: legacy Tokenkeg only, SPL3-S1, SPL3-S2; documented in `docs/end-to-end/SPL-ROWS-PROPOSED.md`)**:
  - **SPL-R1**: `SignedCopyTwoCpiReadbackRow32` on committed Pool roots in `campTxs H`.
  - **SPL-R2**: `TokenCpiOwnerWriteRow token system rows.unsigned rows.signed` (narrowed to System CPIs).
  - **SPL-R3**: `SplTokenProgramPoolCpiRow pool token system rows.unsigned rows.signed` (narrowed with
    `NotTokenMultisig` and authority non-signer preconditions on clause (b)).
  - **SPL-R4**: `NonPoolSplTokenCustodyRow pool token system r` on committed roots in `campTxs H`.
  - **SPL-R5**: `RootPdaNonSignerRow pool token system r` on committed roots in `campTxs H`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section

namespace AspisE2E.Spl

open Classical
open Aeneas Aeneas.Std AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.NativeSol
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.InvocationEnv7.PortS
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.CodecBridge
open AspisE2E.AsmGlue.Custody
open AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore AspisE2E.F16BoundCorollary
open AspisE2E.UtxoConservation AspisE2E.CampaignConservation AspisE2E.CostK
open AspisE2E.PoolLedgerRefinement AspisE2E.Assembly.DS AspisE2E.Close
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.RuntimeNP
open AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1 AspisE2E.PortH.G2 AspisE2E.PortH.G3
open AspisE2E.PortH.CampaignTrace AspisE2E.PortH.ProposedRuntime
open AspisE2E.Adopted20261219
open AspisE2E.DriverReplay (project)
open AspisE2E.Bounded
open AspisE2E.TheoremA

attribute [local instance] Classical.propDecidable

/-! ## 1. Retargeting `AdoptedRootRows` and SPL-R1 from `solanaSpec` to `oracleSpec dc lc H` -/

private theorem postStable_signedCopyTwo
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system cellBytes cellLamports)
    {R : Type} {st : PhysicalAccountState} {log : List (AspisRefine.Pool.Combined32.Entry32 R)}
    (hStab : postStable rows log)
    (hRB : SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost st log) :
    SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed (realVerifierPost rows)
      rows.writePost rows.lamportPost st log := by
  induction log generalizing st with
  | nil => trivial
  | cons e rest ih =>
    have hFirst : postStable rows [e] := fun ix infos ans hm =>
      hStab ix infos ans (List.mem_cons.mpr (.inl (List.mem_singleton.mp hm)))
    have hTail : postStable rows rest := fun ix infos ans hm =>
      hStab ix infos ans (List.mem_cons.mpr (.inr hm))
    have hStep := (postStable_step rows rows.unsigned rows.signed rows.writePost rows.lamportPost e st hFirst).1
    refine ⟨hRB.1, ?_⟩
    rw [hStep]
    exact ih hTail hRB.2

private theorem adopted_root_spl_oracle_bridge
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {H : Bytes → State}
    {pool token system : solana_pubkey.Pubkey}
    {cellLamports : PoolCellLamports}
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    {rootEnv : Execution21 → InvocationSyscalls7} {r : Execution21}
    (hAdopted : AdoptedRootRows pool (cellBytes1 ∘ dc) cellLamports []
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv r) r)
    (hSucc : r.RootSuccess)
    (hExec : AgaveExecutesPoolEntrypointRow pool (rootEnv r) r)
    (hRetAttr : ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc))
    (hFrame : frameReturn dc lc H pool r)
    (hCopyTwoSol : ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) :
    let rowsH := rowsAtOracle rows dc lc H
    (∀ ix accounts sg b a ok body,
      r = .call ix accounts sg b a ok body → ix.program_id = pool →
      r.RootSuccess ∧
      PoolRootEntrypointNoG2 (oracleSpec dc lc H) (rootEnv r) pool (cellBytes1 ∘ dc) cellLamports
        rowsH.unsigned rowsH.signed rowsH.verifier rowsH.writePost rowsH.lamportPost r) ∧
    (∀ ix accounts sg b a ok body log,
      r = .call ix accounts sg b a ok body → ix.program_id = pool →
      processTraceAt7S (oracleSpec dc lc H) (rootEnv r) pool accounts ix.data.slice [] = .ok (.Ok (), log) →
      SignedCopyTwoCpiReadbackRow32 rowsH.execute rowsH.unsigned rowsH.signed rowsH.verifier
        rowsH.writePost rowsH.lamportPost r.pre log) := by
  intro rowsH
  cases hAdopted with
  | nonPoolRoot ix infos sg b a ok body hNe _ _ _ _ _ =>
    refine ⟨fun ix' infos' sg' b' a' ok' body' hEq hProg => ?_,
            fun ix' infos' sg' b' a' ok' body' _ hEq hProg _ => ?_⟩
    · cases hEq; exact False.elim (hNe hProg)
    · cases hEq; exact False.elim (hNe hProg)
  | poolRoot _ hPool =>
    cases hPool with
    | mk ix infos sg b a ok body hEq hProg hFaith hWriteBounds hEntryOwner hEntryData hEntryLamports _ _ =>
      subst r
      have hOkTrue : ok = true := hSucc
      have hProcSol : (processAt7V solanaSpec.host) (rootEnv (.call ix infos sg b a ok body))
          pool infos ix.data.slice = .ok (.Ok ()) :=
        hExec ix infos sg b a ok body rfl hProg hOkTrue
      have hAttrSol : ∀ log,
          processTraceAt7S solanaSpec (rootEnv (.call ix infos sg b a ok body))
            pool infos ix.data.slice [] = .ok (.Ok (), log) →
          OnReplies log (ReplyCell dc lc) := fun log hTr ixc infosc retc hMem hRet =>
        replyCell_of_cpiReturnDataAttributionRow
          (hRetAttr ix infos sg b a ok body rfl hProg log hTr ixc infosc retc hMem hRet)
      obtain ⟨target, actual, src, dst⟩ :=
        process_replay_of_cells rows.metas hProcSol hAttrSol (hFrame hProg)
      have sameLog : ∀ log,
          processTraceAt7S (oracleSpec dc lc H) (rootEnv (.call ix infos sg b a ok body))
            pool infos ix.data.slice [] = .ok (.Ok (), log) →
          log = actual := fun log run =>
        (Prod.mk.inj (Result.ok_injective (run.symm.trans dst))).2
      have hStab : postStable rows actual := postStable_source rows src
      have hEpO : PoolRootEntrypointNoG2 (oracleSpec dc lc H)
          (rootEnv (.call ix infos sg b a ok body)) pool (cellBytes1 ∘ dc) cellLamports
          rowsH.unsigned rowsH.signed rowsH.verifier rowsH.writePost rowsH.lamportPost
          (.call ix infos sg b a ok body) :=
        .mk ix infos sg b a ok body rfl hProg target
          (fun hs log run => by
            rw [sameLog log run]
            dsimp only [rowsH, rowsAtOracle, AspisRefine.Pool.Faithful32.Endpoint32]
            have hFoldEq := (postStable_fold rows rows.unsigned rows.signed rows.writePost rows.lamportPost
              actual (Execution21.call ix infos sg b a ok body).pre hStab).1
            exact (hFaith hs actual src).trans hFoldEq.symm)
          (fun log run => by
            rw [sameLog log run]
            dsimp only [rowsH, rowsAtOracle]
            exact postStable_writes rows rows.unsigned rows.signed rows.writePost rows.lamportPost
              hStab (hWriteBounds actual src))
          hEntryOwner hEntryData hEntryLamports
      refine ⟨fun ix' infos' sg' b' a' ok' body' hEq' _ => ?_,
              fun ix' infos' sg' b' a' ok' body' log hEq' _ hRun => ?_⟩
      · cases hEq'; exact ⟨hSucc, hEpO⟩
      · cases hEq'
        rw [sameLog log hRun]
        dsimp only [rowsH, rowsAtOracle]
        exact postStable_signedCopyTwo rows hStab (hCopyTwoSol ix infos sg b a ok body rfl hProg actual src)

theorem transferPreservesRow_change_v {R : Type} {system : solana_pubkey.Pubkey}
    {u : InvocationPostState} {s : SignedInvocationPostState} {v1 v2 : InvocationPostState}
    {w : WriteDataPostState}
    (h : ∀ st (log : List (AspisRefine.Pool.Combined30.Entry R)),
      AspisE2E.PortH.L5.TransferPreservesRow system u s v1 w st log)
    (st : PhysicalAccountState) (log : List (AspisRefine.Pool.Combined30.Entry R)) :
    AspisE2E.PortH.L5.TransferPreservesRow system u s v2 w st log := by
  induction log generalizing st with
  | nil => trivial
  | cons e rest ih => exact ⟨(h st [e]).1, ih _⟩

/-! ## 2. Reduction: `UnearnedSplPayout → BadExtractV` -/

theorem unearned_spl_payout_imp_badExtract {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (n : Nat) (state : S) (padding : EntryContext)
    (projectTx : List VisibleCall → List ObservedTransaction13)
    (k : Nat)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (hUnseeded : AspisE2E.PortH.L5.UnseededWritableRow)
    (hCopyOA : AspisE2E.Adopted20261213.CopyOwnerAndAccountFrame rows.signed)
    (hDataEmpty : ∀ ac, AspisE2E.Adopted20261213.DataIsEmptyLink (cellBytes1 ∘ dc) ac)
    (hTransferPres : ∀ st (log : List (AspisRefine.Pool.Combined30.Entry processor.SolanaPoolCpiRuntimeV1)),
      AspisE2E.PortH.L5.TransferPreservesRow system rows.unsigned rows.signed rows.verifier rows.writePost st log)
    (hTokOwner : TokenCpiOwnerWriteRow pool token system rows.unsigned rows.signed)
    (hSplCpi : SplTokenProgramPoolCpiRow pool token system rows.unsigned rows.signed)
    (rootEnv : Execution21 → InvocationSyscalls7)
    (before after : PhysicalAccountState)
    (spls : List SplVaultSpec)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) :
    let driver := canonicalShaCampaign dc lc select step n state []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := replayAdversary (project driver contexts) padding
    let ts := visibleTransactions projectTx (eval H driver).2
    let rowsH := rowsAtOracle rows dc lc H
    ((eval H driver).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ k →
    Transactions13 ts before after →
    (∀ t ∈ ts, TxClassSharedE2ENoG3 (oracleSpec dc lc H) pool system (cellBytes1 ∘ dc) cellLamports
      rowsH.createExecute rowsH.unsigned rowsH.signed rowsH.verifier rowsH.writePost rowsH.lamportPost t) →
    (∀ t ∈ ts, t.1.committed = true → ∀ r ∈ t.1.instructions, NonPoolSplTokenCustodyRow pool token system r) →
    (∀ t ∈ ts, t.1.committed = true → ∀ r ∈ t.1.instructions, RootPdaNonSignerRow pool token system r) →
    (∀ t ∈ ts, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix accounts sg b a ok body,
        r = .call ix accounts sg b a ok body → ix.program_id = pool →
        r.RootSuccess ∧
        PoolRootEntrypointNoG2 (oracleSpec dc lc H) (rootEnv r) pool (cellBytes1 ∘ dc) cellLamports
          rowsH.unsigned rowsH.signed rowsH.verifier rowsH.writePost rowsH.lamportPost r) →
    (∀ t ∈ ts, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix accounts sg b a ok body log,
        r = .call ix accounts sg b a ok body → ix.program_id = pool →
        processTraceAt7S (oracleSpec dc lc H) (rootEnv r) pool accounts ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyTwoCpiReadbackRow32 rowsH.execute rowsH.unsigned rowsH.signed rowsH.verifier
          rowsH.writePost rowsH.lamportPost r.pre log) →
    receiptCoverage pool ts ((eval H driver).2.map ShaFrame.visible) →
    (∀ sv ∈ spls, SplVaultSpecValid pool token system sv) →
    (∀ sv ∈ spls, SplVaultShape pool token system sv before) →
    UnearnedSplPayout D d adv k pool (fun H' => visibleTransactions projectTx (eval H' driver).2) spls H coins →
    BadExtractV D d adv k H coins := by
  intro driver contexts adv ts rowsH hCalls hSeq hTx hNonPool hNonSig hPoolAtEnv hRB hCov hSplValid hSplInit hUnearned
  by_contra hNoBad
  have hNoFail : ¬ AspisBlitzRustEmb.rustFails D d (campaignRunsV D d adv k H) coins := by
    intro hFail
    exact hNoBad (by unfold BadExtractV; exact hFail)
  have hTransH : ∀ st (log : List (AspisRefine.Pool.Combined30.Entry processor.SolanaPoolCpiRuntimeV1)),
      AspisE2E.PortH.L5.TransferPreservesRow system rowsH.unsigned rowsH.signed rowsH.verifier rowsH.writePost st log :=
    fun st log => transferPreservesRow_change_v hTransferPres st log
  obtain ⟨sv, hSvMem, t, htMem, hCom, e, heMem, hDebit, hNotBound⟩ := hUnearned
  have hShapes := (spl_sequence_preserves_shape rowsH hUnseeded hCopyOA hDataEmpty hTransH hTokOwner hSplCpi
    rootEnv ts before after hSeq hNonPool hNonSig hTx hPoolAtEnv hRB sv (hSplValid sv hSvMem) (hSplInit sv hSvMem)).2
    t htMem hCom e heMem
  have hClsE : RootClassE2ENoG3 (oracleSpec dc lc H) pool (cellBytes1 ∘ dc) cellLamports
      rowsH.createExecute rowsH.unsigned rowsH.signed rowsH.verifier rowsH.writePost rowsH.lamportPost e := by
    cases hTx t htMem with
    | failed hF _ => exact False.elim (Bool.false_ne_true (hF.symm.trans hCom))
    | committed _ _ _ hRoots => exact hRoots e heMem
  obtain ⟨hTerm, ix, accounts, sg, b, a, ok, body, inputs, hEq, hProg, _, _, hLoad, hNotNat, hPaid⟩ :=
    (spl_root_preserves_shape rowsH hUnseeded hCopyOA hDataEmpty hTransH hTokOwner hSplCpi
      (hNonPool t htMem hCom e heMem) (hNonSig t htMem hCom e heMem) rootEnv hClsE
      (hPoolAtEnv t htMem hCom e heMem) (hRB t htMem hCom e heMem) sv (hSplValid sv hSvMem) hShapes.1).2 hDebit
  have hFound := covered_success hCov htMem hCom heMem hTerm
  rw [hEq] at hFound hPaid hNotBound
  have hSub : ∃ r ∈ campaignRunsV D d adv k H, OracleTerminalVerifierCall H pool accounts ix.data.slice r.context :=
    successful_frame_receipt (dc := dc) (lc := lc) (H := H) (pool := pool)
      (accounts := accounts) (data := ix.data.slice) rowsH.metas rowsH.clone
      select step n state padding D d k hCalls hFound
  have hShadow : ∀ r ∈ campaignRunsV D d adv k H, r.reply = rustVerdict H r.context :=
    fun r hr => AspisE2E.AsmGlue.Custody.shadow_reply_eq'
      (paddedModelF AspisBlitzRustConvW15.callerFilter2 D d) (rustVerdict H) adv H k [] [] [] r hr
  exact hNotBound (spl_payout_binding_of_debit D d ContractAny H pool sv ix accounts sg b a ok body
    inputs (campaignRunsV D d adv k H) coins hProg hLoad hNotNat hPaid hSub hShadow hNoFail)

/-! ## 3. Pointwise SPL F1 Core Lemma (shared by `theoremA5_SPL` and `theoremB6_SPL_unified`) -/

/-- Pointwise F1-SPL inclusion used by BOTH `theoremA5_SPL` and `theoremB6_SPL_unified`
(exact SPL mirror of `E2ETheoremA4.theoremA4_imp_badExtract_or_boundedWins`). -/
theorem theoremA4_SPL_imp_badExtract_or_boundedWins {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (nPre nCamp : Nat) (state : S) (padding : EntryContext)
    (k : Nat)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (deployState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (spls : List SplVaultSpec) :
    let driver := canonicalShaCampaign dc lc select step (nPre + nCamp) state []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := replayAdversary (project driver contexts) padding
    let fullProject := campaignTxLog pool runner deployState
    let campProject := fun stream => (campaignTxLog pool runner deployState stream).drop nPre
    let fullTs := fun H => visibleTransactions fullProject (eval H driver).2
    let campTxs := fun H => visibleTransactions campProject (eval H driver).2
    let initialState := fun H =>
      campaignFinalState pool runner deployState (((eval H driver).2.map ShaFrame.visible).take nPre)
    let after := fun H =>
      campaignFinalState pool runner deployState ((eval H driver).2.map ShaFrame.visible)
    (∀ H, ((eval H driver).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ k) →
    (∀ H, ∀ t ∈ fullTs H, AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports []
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H) t) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnv H r) r) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc)) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    -- Adopted 11/13 Dec 2026 Solana runtime rows used to discharge SPL-R2(c) empty-data on `AS8I`:
    AspisE2E.PortH.L5.UnseededWritableRow →
    AspisE2E.Adopted20261213.CopyOwnerAndAccountFrame rows.signed →
    (∀ ac, AspisE2E.Adopted20261213.DataIsEmptyLink (cellBytes1 ∘ dc) ac) →
    (∀ st (log : List (AspisRefine.Pool.Combined30.Entry processor.SolanaPoolCpiRuntimeV1)),
      AspisE2E.PortH.L5.TransferPreservesRow system rows.unsigned rows.signed rows.verifier rows.writePost st log) →
    -- ADOPTED (owner, 20 Dec 2026) SPL-R1: Agave signed-CPI two-account readback (and `invoke_copy_v1`) on committed Pool roots
    (∀ H, ∀ t ∈ campTxs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    -- ADOPTED (owner, 20 Dec 2026) SPL-R2: Agave System-CPI non-owner write exclusion & SafeAuthorityOwner preservation
    TokenCpiOwnerWriteRow pool token system rows.unsigned rows.signed →
    -- ADOPTED (owner, 20 Dec 2026) SPL-R3: Legacy SPL Token program semantics on Pool CPIs
    SplTokenProgramPoolCpiRow pool token system rows.unsigned rows.signed →
    -- ADOPTED (owner, 20 Dec 2026; scope SPL3-S1) SPL-R4: Non-Pool root SPL Token custody on committed roots
    (∀ H, ∀ t ∈ campTxs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      NonPoolSplTokenCustodyRow pool token system r) →
    -- ADOPTED (owner, 20 Dec 2026) SPL-R5: Root PDA authority non-signer on committed roots
    (∀ H, ∀ t ∈ campTxs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      RootPdaNonSignerRow pool token system r) →
    (∀ sv ∈ spls, SplVaultSpecValid pool token system sv) →
    (∀ sv ∈ spls, ∀ H, SplVaultShape pool token system sv (initialState H)) →
    (∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (fullTs H)).Nodup) ∧
    (∀ sv ∈ spls, ∀ H, SplVaultShape pool token system sv (after H)) ∧
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ env ix accounts sg b a ok body log,
        r = .call ix accounts sg b a ok body → ix.program_id = pool →
        processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (fun _ infos' _ =>
          (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
          (AspisE2E.ReleaseIds.ReturnedIds →
            AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
            AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId))) ∧
    (∀ H coins,
      TheoremA3BadSpl D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs spls H coins →
      BadExtractV D d adv k H coins ∨
      Bounded.wins NotePreimage.commit 3 (f1CollisionAllowance nPre nCamp)
        (f1CollisionStrategy D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
          pool token system (cellBytes1 ∘ dc) cellLamports fullTs nPre nCamp (H, coins))) := by
  intro driver contexts adv fullProject campProject fullTs campTxs initialState after
    hCalls adoptedTx hPoolExec hRetAttr hCopyVis hUnseeded hCopyOA hDataEmpty hTransferPres
    hCopyTwo hTokOwner hSplCpi hNonPool hNonSig hSplValid hSplInit
  have hFullSeq : ∀ H, Transactions13 (fullTs H) deployState (after H) := fun H =>
    campaignTxLog_transactions13 pool runner deployState ((eval H driver).2.map ShaFrame.visible)
  have hFullCov : ∀ H, receiptCoverage pool (fullTs H) ((eval H driver).2.map ShaFrame.visible) := fun H =>
    campaignTxLog_receiptCoverage pool runner deployState ((eval H driver).2.map ShaFrame.visible)
  have hFullSource : ∀ H, ∀ t ∈ fullTs H, ConcreteTx dc lc pool system (cellBytes1 ∘ dc) cellLamports []
      rows.createExecute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost t := fun H t ht =>
    concreteTx_of_adopted_and_proposed (adoptedTx H t ht)
      (campaignTxLog_committed_thread_and_success pool runner deployState
        ((eval H driver).2.map ShaFrame.visible) t ht)
      (hPoolExec H t ht) (hRetAttr H t ht) (hCopyVis H t ht)
  have hLinkFull := fun H t ht =>
    concrete_tx (rowsAtOracle rows dc lc H) (concreteTx_at_oracle rows H (hFullSource H t ht))
      (frame_from_coverage select step (nPre + nCamp) state fullProject (hFullCov H) t ht)
  have hNodup : ∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (fullTs H)).Nodup :=
    fun H => (rowsAtOracle rows dc lc H).nodup (fullTs H) deployState (after H) (hFullSeq H)
      (fun t ht => ((hLinkFull H t ht).1).toNoG2.toNoG4.toDS8 (rowsAtOracle rows dc lc H).systemId)
  have hCampSeq : ∀ H, Transactions13 (campTxs H) (initialState H) (after H) := by
    intro H
    have hDrop := campaignTxLog_drop pool runner deployState ((eval H driver).2.map ShaFrame.visible) nPre
    have hAfter : after H = campaignFinalState pool runner (initialState H)
        (((eval H driver).2.map ShaFrame.visible).drop nPre) := by
      dsimp only [after, initialState]
      conv_lhs => rw [← List.take_append_drop nPre ((eval H driver).2.map ShaFrame.visible)]
      exact campaignFinalState_append pool runner deployState _ _
    dsimp only [campTxs, visibleTransactions, campProject]
    rw [hDrop, hAfter]
    exact campaignTxLog_transactions13 pool runner (initialState H)
      (((eval H driver).2.map ShaFrame.visible).drop nPre)
  have hCampCov : ∀ H, receiptCoverage pool (campTxs H) ((eval H driver).2.map ShaFrame.visible) := fun H =>
    receiptCoverage_drop pool (fullTs H) ((eval H driver).2.map ShaFrame.visible) nPre (hFullCov H)
  have hCampTx : ∀ H, ∀ t ∈ campTxs H, TxClassSharedE2ENoG3 (oracleSpec dc lc H) pool system
      (cellBytes1 ∘ dc) cellLamports (rowsAtOracle rows dc lc H).createExecute
      (rowsAtOracle rows dc lc H).unsigned (rowsAtOracle rows dc lc H).signed
      (rowsAtOracle rows dc lc H).verifier (rowsAtOracle rows dc lc H).writePost
      (rowsAtOracle rows dc lc H).lamportPost t := fun H t ht =>
    (hLinkFull H t (List.mem_of_mem_drop ht)).1
  have hCampBridge : ∀ H, ∀ t ∈ campTxs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      let rowsH := rowsAtOracle rows dc lc H
      (∀ ix accounts sg b a ok body,
        r = .call ix accounts sg b a ok body → ix.program_id = pool →
        r.RootSuccess ∧
        PoolRootEntrypointNoG2 (oracleSpec dc lc H) (rootEnv H r) pool (cellBytes1 ∘ dc) cellLamports
          rowsH.unsigned rowsH.signed rowsH.verifier rowsH.writePost rowsH.lamportPost r) ∧
      (∀ ix accounts sg b a ok body log,
        r = .call ix accounts sg b a ok body → ix.program_id = pool →
        processTraceAt7S (oracleSpec dc lc H) (rootEnv H r) pool accounts ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyTwoCpiReadbackRow32 rowsH.execute rowsH.unsigned rowsH.signed rowsH.verifier
          rowsH.writePost rowsH.lamportPost r.pre log) := by
    intro H t ht hCom r hr
    have htFull : t ∈ fullTs H := List.mem_of_mem_drop ht
    have hAd := adoptedTx H t htFull
    unfold AdoptedTxRows at hAd
    simp only [hCom, ↓reduceIte] at hAd
    have hThSucc := campaignTxLog_committed_thread_and_success pool runner deployState
      ((eval H driver).2.map ShaFrame.visible) t htFull hCom
    have hFr := frame_from_coverage select step (nPre + nCamp) state fullProject (hFullCov H) t htFull hCom r hr
    exact adopted_root_spl_oracle_bridge rows (hAd.2 r hr) (hThSucc.2 r hr)
      (hPoolExec H t htFull hCom r hr) (hRetAttr H t htFull hCom r hr) hFr (hCopyTwo H t ht hCom r hr)
  have hVaults : ∀ sv ∈ spls, ∀ H, SplVaultShape pool token system sv (after H) := by
    intro sv hsv H
    exact (spl_sequence_preserves_shape (rowsAtOracle rows dc lc H)
      hUnseeded hCopyOA hDataEmpty (fun st log => transferPreservesRow_change_v hTransferPres st log) hTokOwner hSplCpi (rootEnv H)
      (campTxs H) (initialState H) (after H) (hCampSeq H) (hNonPool H) (hNonSig H) (hCampTx H)
      (fun t ht hc r hr => (hCampBridge H t ht hc r hr).1)
      (fun t ht hc r hr => (hCampBridge H t ht hc r hr).2)
      sv (hSplValid sv hsv) (hSplInit sv hsv H)).1
  have hIds : ∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ env ix accounts sg b a ok body log,
        r = .call ix accounts sg b a ok body → ix.program_id = pool →
        processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (fun _ infos' _ =>
          (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
          (AspisE2E.ReleaseIds.ReturnedIds →
            AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
            AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId)) := by
    intro H t ht hcom r hr env ix accounts sg b a ok body log hEq hProg hTrace ix' infos' ret' hMem hRet
    have hFrame := frame_from_coverage select step (nPre + nCamp) state fullProject (hFullCov H) t ht hcom r hr
    rw [hEq] at hFrame
    have hSnap : SnapshotAccepted dc lc H ix' infos' :=
      source_log_snapshots rows.metas hTrace (hFrame hProg) ix' infos' ret' hMem hRet
    exact ⟨AspisE2E.ReleaseIds.accepted_snapshot hSnap, fun pin => AspisE2E.ReleaseIds.pinned_snapshot pin hSnap⟩
  refine ⟨hNodup, hVaults, hIds, ?_⟩
  intro H coins hBad
  rcases hBad with hCore | hSame
  · left
    rcases hCore with hUnearned | hRootHist | hDup
    · exact unearned_spl_payout_imp_badExtract dc lc D d ContractAny cellBytes1
        select step (nPre + nCamp) state padding campProject k pool token system cellLamports rows
        hUnseeded hCopyOA hDataEmpty hTransferPres hTokOwner hSplCpi (rootEnv H) (initialState H) (after H) spls H coins
        (hCalls H) (hCampSeq H) (hCampTx H) (hNonPool H) (hNonSig H)
        (fun t ht hc r hr => (hCampBridge H t ht hc r hr).1)
        (fun t ht hc r hr => (hCampBridge H t ht hc r hr).2)
        (hCampCov H) hSplValid (fun sv hsv => hSplInit sv hsv H) hUnearned
    · exact unauthenticated_root_history_imp_badExtract D d ContractAny adv k dc lc
        cellBytes1 refBytes borrow deref pool token system (cellBytes1 ∘ dc) cellLamports
        fullTs H coins hRootHist
    · obtain ⟨m, hm⟩ := hDup
      exact False.elim (hm (hNodup H m))
  · by_cases hB : BadExtractV D d adv k H coins
    · exact Or.inl hB
    · right
      exact same_note_double_spend_imp_f1_boundedWins dc lc D d ContractAny cellBytes1 refBytes
        borrow deref select step nPre nCamp state padding k pool token system cellLamports
        deployState runner H coins (hNodup H) hB hSame

/-! ## 4. Exact Statement and Proof of Theorem A5-SPL -/

/-- Exact Lean statement of **Theorem A5-SPL**: mirrors `TheoremA5Statement` (`E2ETheoremA5.lean`)
for legacy SPL Token vaults, with the same event shape (`TheoremA3BadSpl`), budget `(Q, k, Q_P_tot)`,
and sharp/legacy bounds, taking the five ADOPTED (owner, 20 Dec 2026) SPL runtime rows
SPL-R1..R5 (scope: legacy Tokenkeg only, SPL3-S1). -/
def TheoremA5SplStatement {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (nPre nCamp : Nat) (state : S) (padding : EntryContext)
    (Q k : Nat)
    (pool token system master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (deployState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (spls : List SplVaultSpec)
    (Q_P_ext : Nat)
    (g : Bytes → State) : Prop :=
  let driver := canonicalShaCampaign dc lc select step (nPre + nCamp) state []
  let contexts := receiptContexts (R := Unit) dc lc padding
  let adv := replayAdversary (project driver contexts) padding
  let fullProject := campaignTxLog pool runner deployState
  let campProject := fun stream => (campaignTxLog pool runner deployState stream).drop nPre
  let fullTs := fun H => visibleTransactions fullProject (eval H driver).2
  let campTxs := fun H => visibleTransactions campProject (eval H driver).2
  let initialState := fun H =>
    campaignFinalState pool runner deployState (((eval H driver).2.map ShaFrame.visible).take nPre)
  let after := fun H =>
    campaignFinalState pool runner deployState ((eval H driver).2.map ShaFrame.visible)
  let Q_P_tot := Q_P_ext + f1CollisionAllowance nPre nCamp
  AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact →
  StdBoxArrayFromVec8Preserve AspisRefine.BorrowFix12.Lane12 →
  1 ≤ nCamp →
  1 ≤ k →
  (∀ H, (eval H driver).1.length ≤ Q) →
  (∀ H, ((eval H driver).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ k) →
  (∀ H, ∀ t ∈ fullTs H, AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports []
    rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H) t) →
  (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    AgaveExecutesPoolEntrypointRow pool (rootEnv H r) r) →
  (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
    ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
      OnReplies log (CpiReturnDataAttributionRow dc lc)) →
  (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
    ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
      SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost r.pre log) →
  (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
    ix.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8] →
    ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
      SignedCopyOwnerAndAccountReadbackRow32 rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost r.pre log) →
  -- Adopted 11/13 Dec 2026 Solana runtime rows used to discharge SPL-R2(c) empty-data on `AS8I`:
  AspisE2E.PortH.L5.UnseededWritableRow →
  AspisE2E.Adopted20261213.CopyOwnerAndAccountFrame rows.signed →
  (∀ ac, AspisE2E.Adopted20261213.DataIsEmptyLink (cellBytes1 ∘ dc) ac) →
  (∀ st (log : List (AspisRefine.Pool.Combined30.Entry processor.SolanaPoolCpiRuntimeV1)),
    AspisE2E.PortH.L5.TransferPreservesRow system rows.unsigned rows.signed rows.verifier rows.writePost st log) →
  -- ADOPTED (owner, 20 Dec 2026) SPL-R1: Agave signed-CPI two-account readback (and `invoke_copy_v1`) on committed Pool roots
  (∀ H, ∀ t ∈ campTxs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
    ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
      SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost r.pre log) →
  -- ADOPTED (owner, 20 Dec 2026) SPL-R2: Agave System-CPI non-owner write exclusion & SafeAuthorityOwner preservation
  TokenCpiOwnerWriteRow pool token system rows.unsigned rows.signed →
  -- ADOPTED (owner, 20 Dec 2026) SPL-R3: Legacy SPL Token program semantics on Pool CPIs
  SplTokenProgramPoolCpiRow pool token system rows.unsigned rows.signed →
  -- ADOPTED (owner, 20 Dec 2026; scope SPL3-S1) SPL-R4: Non-Pool root SPL Token custody on committed roots
  (∀ H, ∀ t ∈ campTxs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    NonPoolSplTokenCustodyRow pool token system r) →
  -- ADOPTED (owner, 20 Dec 2026) SPL-R5: Root PDA authority non-signer on committed roots
  (∀ H, ∀ t ∈ campTxs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    RootPdaNonSignerRow pool token system r) →
  -- Clean deployment-history premise (`SourceStartClean`; covers 14-account SPL `AS8I` init):
  (∀ H, ∃ pre initTx rest, fullTs H = pre ++ initTx :: rest ∧
    Nonempty (SourceStartClean pool master masterBytes initTx)) →
  (∀ sv ∈ spls, SplVaultSpecValid pool token system sv) →
  (∀ sv ∈ spls, ∀ H, SplVaultShape pool token system sv (initialState H)) →
  Bounded.CollisionBound (campaignMassPair (domV D d adv k) g)
    NotePreimage.commit 3 Q_P_ext (f1CollisionAllowance nPre nCamp)
    (f1CollisionStrategy D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports fullTs nPre nCamp) →
  -- Conclusions (exact mirror of `TheoremA5Statement`):
  (∀ H, ∀ m : solana_pubkey.Pubkey,
    (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (fullTs H)).Nodup) ∧
  (∀ sv ∈ spls, ∀ H, SplVaultShape pool token system sv (after H)) ∧
  (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ env ix accounts sg b a ok body log,
      r = .call ix accounts sg b a ok body → ix.program_id = pool →
      processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
      OnReplies log (fun _ infos' _ =>
        (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
        (AspisE2E.ReleaseIds.ReturnedIds →
          AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
          AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId))) ∧
  campaignMass (domV D d adv k) g
    (TheoremA3BadSpl D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs spls) ≤
    ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
    BinCombinedMerkleCollision.kappa (Q + k * 1111) +
    epsP2Coll Q_P_tot ∧
  campaignMass (domV D d adv k) g
    (TheoremA3BadSpl D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs spls) ≤
    ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
    epsP2Coll Q_P_tot ∧
  (∀ H, ∃ pre initTx rest, fullTs H = pre ++ initTx :: rest ∧
    Nonempty { L : Reached.PathLedger D d adv k dc lc cellBytes1 pool token system
        (cellBytes1 ∘ dc) cellLamports H //
      L.master = master ∧ L.masterBytes = masterBytes ∧ L.initTx = initTx ∧ L.rest = rest }) ∧
  (∀ H (m : solana_pubkey.Pubkey) (mB : Array U8 32#usize)
      (pre : List ObservedTransaction13) (initTx : ObservedTransaction13) (rest : List ObservedTransaction13),
    fullTs H = pre ++ initTx :: rest →
    SourceStartClean pool m mB initTx →
    Nonempty { L : Reached.PathLedger D d adv k dc lc cellBytes1 pool token system
        (cellBytes1 ∘ dc) cellLamports H //
      L.master = m ∧ L.masterBytes = mB ∧ L.initTx = initTx ∧ L.rest = rest }) ∧
  campaignMass (domV D d adv k) g
    (TheoremA3BadSpl D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs spls) ≤
    exactSoundCost Q k + epsP2Coll Q_P_tot

/-- **Theorem A5-SPL (`theoremA5_SPL`)**: proves `TheoremA5SplStatement`. -/
theorem theoremA5_SPL {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (nPre nCamp : Nat) (state : S) (padding : EntryContext)
    (Q k : Nat)
    (pool token system master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (deployState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (spls : List SplVaultSpec)
    (Q_P_ext : Nat)
    (g : Bytes → State) :
    TheoremA5SplStatement dc lc D d ContractAny cellBytes1 refBytes borrow deref
      select step nPre nCamp state padding Q k pool token system master masterBytes cellLamports
      rows deployState runner rootEnv spls Q_P_ext g := by
  intro ContractReserve hBox8 _hnCamp1 hk hSha hCalls adoptedTx hPoolExec hRetAttr hCopyVis
    hInitCopyVis hUnseeded hCopyOA hDataEmpty hTransferPres hCopyTwo hTokOwner hSplCpi hNonPool hNonSig
    hInit hSplValid hSplInit hP2Coll
  let driver := canonicalShaCampaign dc lc select step (nPre + nCamp) state []
  let adv := replayAdversary (project driver (receiptContexts (R := Unit) dc lc padding)) padding
  let fullTs := fun H => visibleTransactions (campaignTxLog pool runner deployState) (eval H driver).2
  let collision := fun H coins => Bounded.wins NotePreimage.commit 3 (f1CollisionAllowance nPre nCamp)
    (f1CollisionStrategy D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports fullTs nPre nCamp (H, coins))
  obtain ⟨hNodup, hVaults, hIds, hIncl⟩ :=
    theoremA4_SPL_imp_badExtract_or_boundedWins dc lc D d ContractAny cellBytes1 refBytes
      borrow deref select step nPre nCamp state padding k pool token system cellLamports rows
      deployState runner rootEnv spls hCalls adoptedTx hPoolExec hRetAttr hCopyVis
      hUnseeded hCopyOA hDataEmpty hTransferPres hCopyTwo hTokOwner hSplCpi hNonPool hNonSig hSplValid hSplInit
  have hUnion :
      campaignMass (domV D d adv k) g
        (TheoremA3BadSpl D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
          pool token system (cellBytes1 ∘ dc) cellLamports fullTs
          (fun H => visibleTransactions (fun s => (campaignTxLog pool runner deployState s).drop nPre) (eval H driver).2)
          spls) ≤
      campaignMass (domV D d adv k) g (BadExtractV D d adv k) +
      epsP2Coll (Q_P_ext + f1CollisionAllowance nPre nCamp) := by
    refine (campaignMass_mono (domV D d adv k) g hIncl).trans ?_
    refine (campaignMass_union_le (domV D d adv k) g (BadExtractV D d adv k) collision).trans ?_
    exact add_le_add le_rfl hP2Coll
  have hFinal := badExtract_bound_final_of_shared_sha dc lc D d ContractAny ContractReserve
    select step (nPre + nCamp) state padding Q k hk hSha g
  have hD4 := badExtract_bound_d4_of_shared_sha dc lc D d ContractAny ContractReserve
    select step (nPre + nCamp) state padding Q k hk hSha g
  have hSharp :
      campaignMass (domV D d adv k) g
        (TheoremA3BadSpl D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
          pool token system (cellBytes1 ∘ dc) cellLamports fullTs
          (fun H => visibleTransactions (fun s => (campaignTxLog pool runner deployState s).drop nPre) (eval H driver).2)
          spls) ≤
      exactSoundCost Q k + epsP2Coll (Q_P_ext + f1CollisionAllowance nPre nCamp) := by
    refine hUnion.trans (add_le_add ?_ le_rfl)
    rw [campaignMass_eq_rustCampaignMass]
    exact rust_exact_sound D d ContractAny ContractReserve adv k Q
      (replay_adversary_budget_of_shared_counter dc lc select step (nPre + nCamp) state padding Q k hSha) g
  have hUniv : ∀ H (m : solana_pubkey.Pubkey) (mB : Array U8 32#usize)
      (pre : List ObservedTransaction13) (initTx : ObservedTransaction13) (rest : List ObservedTransaction13),
      fullTs H = pre ++ initTx :: rest →
      SourceStartClean pool m mB initTx →
      Nonempty { L : Reached.PathLedger D d adv k dc lc cellBytes1 pool token system
          (cellBytes1 ∘ dc) cellLamports H //
        L.master = m ∧ L.masterBytes = mB ∧ L.initTx = initTx ∧ L.rest = rest } := by
    intro H m mB pre initTx rest hSplit hStart
    exact pathLedger_of_deployed_history_clean dc lc D d cellBytes1 select step nPre nCamp state padding k
      pool token system m mB cellLamports rows hBox8 deployState runner rootEnv [] H pre initTx rest
      hSplit (hCalls H) (adoptedTx H) (hPoolExec H) (hRetAttr H) (hCopyVis H) (hInitCopyVis H) hStart
  have hTracked : ∀ H, ∃ pre initTx rest,
      fullTs H = pre ++ initTx :: rest ∧
      Nonempty { L : Reached.PathLedger D d adv k dc lc cellBytes1 pool token system
          (cellBytes1 ∘ dc) cellLamports H //
        L.master = master ∧ L.masterBytes = masterBytes ∧ L.initTx = initTx ∧ L.rest = rest } := by
    intro H
    obtain ⟨pre, initTx, rest, hSplit, ⟨hStart⟩⟩ := hInit H
    exact ⟨pre, initTx, rest, hSplit, hUniv H master masterBytes pre initTx rest hSplit hStart⟩
  exact ⟨hNodup, hVaults, hIds, by linarith, by linarith, hTracked, hUniv, hSharp⟩

/-- Harmlessness of non-debiting SPL campaigns (mirror of `theoremA4_no_pool_debits_harmless`). -/
theorem theoremA5_SPL_no_pool_debits_harmless
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (pool : solana_pubkey.Pubkey)
    (campTxs : (Bytes → State) → List ObservedTransaction13)
    (spls : List SplVaultSpec)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins)
    (hNoDebit : ∀ sv ∈ spls, ∀ t ∈ campTxs H, t.1.committed = true →
      ∀ e ∈ t.1.instructions, splVaultAmount (e.pre sv.vaultKey) ≤ splVaultAmount (e.post sv.vaultKey)) :
    ¬ UnearnedSplPayout D d adv kV pool campTxs spls H coins := by
  rintro ⟨sv, hsv, t, ht, hc, e, he, hlt, _⟩
  exact Nat.not_lt_of_le (hNoDebit sv hsv t ht hc e he) hlt

/-! ## 5. Genesis-Derived Theorem A5-SPL (SPL2-F4 & SPL2-F2: Discharging `SplVaultSpecValid` and `SplVaultShape` from Pinned `AS8I`) -/

private theorem campaignTxLog_take_spl (pool : solana_pubkey.Pubkey)
    (runner : CampaignValidatorRunner pool)
    (deployState : PhysicalAccountState) (stream : List VisibleCall) (nPre : Nat) :
    (campaignTxLog pool runner deployState stream).take nPre =
      campaignTxLog pool runner deployState (stream.take nPre) := by
  conv_lhs => rw [← List.take_append_drop nPre stream]
  rw [campaignTxLog_append]
  by_cases hle : nPre ≤ stream.length
  · have hlen : (campaignTxLog pool runner deployState (stream.take nPre)).length = nPre := by
      rw [campaignTxLog_length, List.length_take, Nat.min_eq_left hle]
    rw [List.take_append, hlen, Nat.sub_self, List.take_zero, List.append_nil,
      List.take_of_length_le (le_of_eq hlen)]
  · have hlt : stream.length < nPre := Nat.lt_of_not_ge hle
    have hdrop : stream.drop nPre = [] := List.drop_eq_nil_of_le (Nat.le_of_lt hlt)
    have htake : stream.take nPre = stream := List.take_of_length_le (Nat.le_of_lt hlt)
    rw [hdrop, htake]
    simp only [campaignTxLog, campaignRun, List.append_nil]
    apply List.take_of_length_le
    rw [show (campaignRun pool runner deployState stream).1.length = stream.length from
      campaignTxLog_length pool runner deployState stream]
    exact Nat.le_of_lt hlt

private theorem transactions13_append_inv_spl {ts1 ts2 : List ObservedTransaction13}
    {s0 s2 : PhysicalAccountState} (h : Transactions13 (ts1 ++ ts2) s0 s2) :
    ∃ s1, Transactions13 ts1 s0 s1 ∧ Transactions13 ts2 s1 s2 := by
  induction ts1 generalizing s0 with
  | nil => exact ⟨s0, rfl, h⟩
  | cons t rest ih =>
    obtain ⟨hBef, hRest⟩ := h
    obtain ⟨s1, h1, h2⟩ := ih hRest
    exact ⟨s1, ⟨hBef, h1⟩, h2⟩

/-- Helper lemma (shared by `theoremA5_SPL_from_as8i_genesis` and `theoremB6_SPL_*_from_as8i_genesis`):
a committed single-instruction 14-account SPL `AS8I` inside `(fullTs H).take nPre` whose authority PDA
begins System-owned (`authority ≠ system`, `authority ≠ SOLANA_INCINERATOR_ID`) PROVES both
`SplVaultSpecValid pool token system sv` and `SplVaultShape pool token system sv (initialState H)`
directly from the pinned Pool `AS8I` code. -/
theorem as8i_pre_genesis_discharges_vault_spec_and_shape {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (nPre nCamp : Nat) (state : S)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (deployState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : Execution21 → InvocationSyscalls7)
    (H : Bytes → State) (sv : SplVaultSpec)
    (hUnseeded : AspisE2E.PortH.L5.UnseededWritableRow)
    (hCopyOA : AspisE2E.Adopted20261213.CopyOwnerAndAccountFrame rows.signed)
    (hDataEmpty : ∀ ac, AspisE2E.Adopted20261213.DataIsEmptyLink (cellBytes1 ∘ dc) ac)
    (hTransferPres : ∀ st (log : List (AspisRefine.Pool.Combined30.Entry processor.SolanaPoolCpiRuntimeV1)),
      AspisE2E.PortH.L5.TransferPreservesRow system rows.unsigned rows.signed rows.verifier rows.writePost st log)
    (hTokOwner : TokenCpiOwnerWriteRow pool token system rows.unsigned rows.signed)
    (hSplCpi : SplTokenProgramPoolCpiRow pool token system rows.unsigned rows.signed)
    (adoptedTx : ∀ t ∈ visibleTransactions (campaignTxLog pool runner deployState)
        (eval H (canonicalShaCampaign dc lc select step (nPre + nCamp) state [])).2,
      AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports []
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost rootEnv t)
    (hPoolExec : ∀ t ∈ visibleTransactions (campaignTxLog pool runner deployState)
        (eval H (canonicalShaCampaign dc lc select step (nPre + nCamp) state [])).2,
      t.1.committed = true → ∀ r ∈ t.1.instructions, AgaveExecutesPoolEntrypointRow pool (rootEnv r) r)
    (hRetAttr : ∀ t ∈ visibleTransactions (campaignTxLog pool runner deployState)
        (eval H (canonicalShaCampaign dc lc select step (nPre + nCamp) state [])).2,
      t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc))
    (hCopyVis : ∀ t ∈ visibleTransactions (campaignTxLog pool runner deployState)
        (eval H (canonicalShaCampaign dc lc select step (nPre + nCamp) state [])).2,
      t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log)
    (hCopyTwoFull : ∀ t ∈ visibleTransactions (campaignTxLog pool runner deployState)
        (eval H (canonicalShaCampaign dc lc select step (nPre + nCamp) state [])).2,
      t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log)
    (hNonPoolFull : ∀ t ∈ visibleTransactions (campaignTxLog pool runner deployState)
        (eval H (canonicalShaCampaign dc lc select step (nPre + nCamp) state [])).2,
      t.1.committed = true → ∀ r ∈ t.1.instructions, NonPoolSplTokenCustodyRow pool token system r)
    (hNonSigFull : ∀ t ∈ visibleTransactions (campaignTxLog pool runner deployState)
        (eval H (canonicalShaCampaign dc lc select step (nPre + nCamp) state [])).2,
      t.1.committed = true → ∀ r ∈ t.1.instructions, RootPdaNonSignerRow pool token system r)
    (hAs8i : ∃ pre0 initTx mid0 ixInit infosInit sgInit bInit aInit okInit bodyInit masterAcc mintAcc vaultAcc aBump,
      (visibleTransactions (campaignTxLog pool runner deployState)
        (eval H (canonicalShaCampaign dc lc select step (nPre + nCamp) state [])).2).take nPre =
        pre0 ++ initTx :: mid0 ∧
      initTx.1.committed = true ∧
      initTx.1.instructions = [.call ixInit infosInit sgInit bInit aInit okInit bodyInit] ∧
      ixInit.program_id = pool ∧
      ixInit.data.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8] ∧
      infosInit.val.length = 14 ∧
      Slice.index_usize infosInit 0#usize = .ok masterAcc ∧
      Slice.index_usize infosInit 9#usize = .ok mintAcc ∧
      Slice.index_usize infosInit 10#usize = .ok vaultAcc ∧
      mintAcc.key = sv.mint ∧
      vaultAcc.key = sv.vaultKey ∧
      sv.initial = initTx.1.after sv.vaultKey ∧
      vault.pool_v1_vault_authority_address pool masterAcc.key = .ok (sv.authority, aBump) ∧
      (initTx.1.before sv.authority).copied_owner = system ∧
      sv.authority ≠ system ∧
      (∀ inc, SOLANA_INCINERATOR_ID = .ok inc → sv.authority ≠ inc)) :
    let driver := canonicalShaCampaign dc lc select step (nPre + nCamp) state []
    let initialState := campaignFinalState pool runner deployState (((eval H driver).2.map ShaFrame.visible).take nPre)
    SplVaultSpecValid pool token system sv ∧
    SplVaultShape pool token system sv initialState := by
  intro driver initialState
  let fullProject := campaignTxLog pool runner deployState
  let fullTs := visibleTransactions fullProject (eval H driver).2
  let rowsH := rowsAtOracle rows dc lc H
  have hFullCov : receiptCoverage pool fullTs ((eval H driver).2.map ShaFrame.visible) :=
    campaignTxLog_receiptCoverage pool runner deployState ((eval H driver).2.map ShaFrame.visible)
  have hFullSource : ∀ t ∈ fullTs, ConcreteTx dc lc pool system (cellBytes1 ∘ dc) cellLamports []
      rows.createExecute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost t := fun t ht =>
    concreteTx_of_adopted_and_proposed (adoptedTx t ht)
      (campaignTxLog_committed_thread_and_success pool runner deployState
        ((eval H driver).2.map ShaFrame.visible) t ht)
      (hPoolExec t ht) (hRetAttr t ht) (hCopyVis t ht)
  have hLinkFull := fun t ht =>
    concrete_tx rowsH (concreteTx_at_oracle rows H (hFullSource t ht))
      (frame_from_coverage select step (nPre + nCamp) state fullProject hFullCov t ht)
  have hFullBridge : ∀ t ∈ fullTs, t.1.committed = true → ∀ r ∈ t.1.instructions,
      (∀ ix accounts sg b a ok body,
        r = .call ix accounts sg b a ok body → ix.program_id = pool →
        r.RootSuccess ∧
        PoolRootEntrypointNoG2 (oracleSpec dc lc H) (rootEnv r) pool (cellBytes1 ∘ dc) cellLamports
          rowsH.unsigned rowsH.signed rowsH.verifier rowsH.writePost rowsH.lamportPost r) ∧
      (∀ ix accounts sg b a ok body log,
        r = .call ix accounts sg b a ok body → ix.program_id = pool →
        processTraceAt7S (oracleSpec dc lc H) (rootEnv r) pool accounts ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyTwoCpiReadbackRow32 rowsH.execute rowsH.unsigned rowsH.signed rowsH.verifier
          rowsH.writePost rowsH.lamportPost r.pre log) := by
    intro t ht hCom r hr
    have hAd := adoptedTx t ht
    unfold AdoptedTxRows at hAd
    simp only [hCom, ↓reduceIte] at hAd
    have hThSucc := campaignTxLog_committed_thread_and_success pool runner deployState
      ((eval H driver).2.map ShaFrame.visible) t ht hCom
    have hFr := frame_from_coverage select step (nPre + nCamp) state fullProject hFullCov t ht hCom r hr
    exact adopted_root_spl_oracle_bridge rows (hAd.2 r hr) (hThSucc.2 r hr)
      (hPoolExec t ht hCom r hr) (hRetAttr t ht hCom r hr) hFr (hCopyTwoFull t ht hCom r hr)
  obtain ⟨pre0, initTx, mid0, ixInit, infosInit, sgInit, bInit, aInit, okInit, bodyInit,
    masterAcc, mintAcc, vaultAcc, aBump, hTakeEq, hInitCom, hInitSingle, hInitProg,
    hInitMagic, hInitLen14, hM0, hM9, hV10, hMintEq, hVaultEq, hInitCopyEq, hAuthPda,
    hBefSys, hNeSys, hNeInc⟩ := hAs8i
  have hPreSeq : Transactions13 (fullTs.take nPre) deployState initialState := by
    dsimp only [fullTs, visibleTransactions, fullProject, initialState]
    rw [campaignTxLog_take_spl]
    exact campaignTxLog_transactions13 pool runner deployState (((eval H driver).2.map ShaFrame.visible).take nPre)
  rw [hTakeEq] at hPreSeq
  obtain ⟨_, _, _, hRestSeq⟩ := transactions13_append_inv_spl hPreSeq
  have hInitMem : initTx ∈ fullTs :=
    List.mem_of_mem_take (hTakeEq ▸ List.mem_append_right pre0 List.mem_cons_self)
  have hMidMem : ∀ t ∈ mid0, t ∈ fullTs := fun t ht =>
    List.mem_of_mem_take (hTakeEq ▸ List.mem_append_right pre0 (List.mem_cons_of_mem _ ht))
  let initRoot : Execution21 := .call ixInit infosInit sgInit bInit aInit okInit bodyInit
  have hInitRootMem : initRoot ∈ initTx.1.instructions := by rw [hInitSingle]; exact List.mem_cons_self
  have hInitAtEnv := (hFullBridge initTx hInitMem hInitCom initRoot hInitRootMem).1
    ixInit infosInit sgInit bInit aInit okInit bodyInit rfl hInitProg
  have hInitRB := fun log hLog => (hFullBridge initTx hInitMem hInitCom initRoot hInitRootMem).2
    ixInit infosInit sgInit bInit aInit okInit bodyInit log rfl hInitProg hLog
  have hGenSys : ∀ mA auth b,
      Slice.index_usize infosInit 0#usize = .ok mA →
      vault.pool_v1_vault_authority_address pool mA.key = .ok (auth, b) →
      (initTx.1.before auth).copied_owner = system ∧ auth ≠ system ∧
        (∀ inc, SOLANA_INCINERATOR_ID = .ok inc → auth ≠ inc) := by
    intro mA auth b hMA hPA
    have hMEq : mA = masterAcc := Result.ok_injective (hMA.symm.trans hM0)
    subst mA
    have hAEq : auth = sv.authority := (Prod.mk.inj (Result.ok_injective (hPA.symm.trans hAuthPda))).1
    subst auth
    exact ⟨hBefSys, hNeSys, hNeInc⟩
  obtain ⟨mA', mintA', vaultA', auth', _, _, hM0', hM9', hV10', _, hAuthAddr', hValid', _, hShapeInitSt, _, _⟩ :=
    as8i_spl_third_program_attack_impossible rowsH hUnseeded hCopyOA hDataEmpty
      (fun st log => transferPreservesRow_change_v hTransferPres st log) hTokOwner hSplCpi rootEnv initTx initRoot
      ixInit infosInit sgInit bInit aInit okInit bodyInit
      hInitCom hInitSingle (hLinkFull initTx hInitMem).1 rfl hInitProg hInitAtEnv hInitRB
      hInitMagic hInitLen14 hGenSys mid0 initialState hRestSeq
      (fun t ht => hNonPoolFull t (hMidMem t ht))
      (fun t ht => hNonSigFull t (hMidMem t ht))
      (fun t ht => (hLinkFull t (hMidMem t ht)).1)
      (fun t ht hc r hr => (hFullBridge t (hMidMem t ht) hc r hr).1)
      (fun t ht hc r hr => (hFullBridge t (hMidMem t ht) hc r hr).2)
  have hmEq : mA' = masterAcc := Result.ok_injective (hM0'.symm.trans hM0); subst mA'
  have hmiEq : mintA' = mintAcc := Result.ok_injective (hM9'.symm.trans hM9); subst mintA'
  have hvEq : vaultA' = vaultAcc := Result.ok_injective (hV10'.symm.trans hV10); subst vaultA'
  have haEq : auth' = sv.authority := (Prod.mk.inj (Result.ok_injective (hAuthAddr'.symm.trans hAuthPda))).1
  subst auth'
  have hSvEq : (⟨vaultAcc.key, mintAcc.key, sv.authority, initTx.1.after vaultAcc.key⟩ : SplVaultSpec) = sv := by
    cases sv with
    | mk vk mk_ auth_ ini_ =>
      dsimp only at hVaultEq hMintEq hInitCopyEq
      subst hVaultEq; subst hMintEq; subst hInitCopyEq; rfl
  rw [hSvEq] at hValid' hShapeInitSt
  exact ⟨hValid', hShapeInitSt⟩

/-- **Genesis-Derived Theorem A5-SPL (`theoremA5_SPL_from_as8i_genesis`, closing SPL2-F4 & SPL2-F2)**:
Proves ALL 8 conclusions of `TheoremA5SplStatement` WITHOUT assuming `SplVaultSpecValid` (`Initial11`,
`Canonical11`) or `SplVaultShape ... (initialState H)`! Instead, those are proved directly from a
committed 14-account SPL `AS8I` inside `(fullTs H).take nPre` whose canonical vault authority PDA
begins System-owned at Solana genesis (`authority ≠ system`, `authority ≠ SOLANA_INCINERATOR_ID`). -/
theorem theoremA5_SPL_from_as8i_genesis {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (nPre nCamp : Nat) (state : S) (padding : EntryContext)
    (Q k : Nat)
    (pool token system master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (deployState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (spls : List SplVaultSpec)
    (Q_P_ext : Nat)
    (g : Bytes → State) :
    let driver := canonicalShaCampaign dc lc select step (nPre + nCamp) state []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := replayAdversary (project driver contexts) padding
    let fullProject := campaignTxLog pool runner deployState
    let campProject := fun stream => (campaignTxLog pool runner deployState stream).drop nPre
    let fullTs := fun H => visibleTransactions fullProject (eval H driver).2
    let campTxs := fun H => visibleTransactions campProject (eval H driver).2
    let after := fun H =>
      campaignFinalState pool runner deployState ((eval H driver).2.map ShaFrame.visible)
    let Q_P_tot := Q_P_ext + f1CollisionAllowance nPre nCamp
    AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact →
    StdBoxArrayFromVec8Preserve AspisRefine.BorrowFix12.Lane12 →
    1 ≤ nCamp →
    1 ≤ k →
    (∀ H, (eval H driver).1.length ≤ Q) →
    (∀ H, ((eval H driver).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ k) →
    (∀ H, ∀ t ∈ fullTs H, AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports []
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H) t) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnv H r) r) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc)) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ix.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8] →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyOwnerAndAccountReadbackRow32 rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    AspisE2E.PortH.L5.UnseededWritableRow →
    AspisE2E.Adopted20261213.CopyOwnerAndAccountFrame rows.signed →
    (∀ ac, AspisE2E.Adopted20261213.DataIsEmptyLink (cellBytes1 ∘ dc) ac) →
    (∀ st (log : List (AspisRefine.Pool.Combined30.Entry processor.SolanaPoolCpiRuntimeV1)),
      AspisE2E.PortH.L5.TransferPreservesRow system rows.unsigned rows.signed rows.verifier rows.writePost st log) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    TokenCpiOwnerWriteRow pool token system rows.unsigned rows.signed →
    SplTokenProgramPoolCpiRow pool token system rows.unsigned rows.signed →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      NonPoolSplTokenCustodyRow pool token system r) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      RootPdaNonSignerRow pool token system r) →
    (∀ H, ∃ pre initTx rest, fullTs H = pre ++ initTx :: rest ∧
      Nonempty (SourceStartClean pool master masterBytes initTx)) →
    -- ZERO assumed `Initial11`/`Canonical11`/`SplVaultShape`: each `sv ∈ spls` is created by a
    -- committed 14-account SPL `AS8I` in `(fullTs H).take nPre` with System-owned genesis authority:
    (∀ sv ∈ spls, ∀ H,
      ∃ pre0 initTx mid0 ixInit infosInit sgInit bInit aInit okInit bodyInit masterAcc mintAcc vaultAcc aBump,
        (fullTs H).take nPre = pre0 ++ initTx :: mid0 ∧
        initTx.1.committed = true ∧
        initTx.1.instructions = [.call ixInit infosInit sgInit bInit aInit okInit bodyInit] ∧
        ixInit.program_id = pool ∧
        ixInit.data.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8] ∧
        infosInit.val.length = 14 ∧
        Slice.index_usize infosInit 0#usize = .ok masterAcc ∧
        Slice.index_usize infosInit 9#usize = .ok mintAcc ∧
        Slice.index_usize infosInit 10#usize = .ok vaultAcc ∧
        mintAcc.key = sv.mint ∧
        vaultAcc.key = sv.vaultKey ∧
        sv.initial = initTx.1.after sv.vaultKey ∧
        vault.pool_v1_vault_authority_address pool masterAcc.key = .ok (sv.authority, aBump) ∧
        (initTx.1.before sv.authority).copied_owner = system ∧
        sv.authority ≠ system ∧
        (∀ inc, SOLANA_INCINERATOR_ID = .ok inc → sv.authority ≠ inc)) →
    Bounded.CollisionBound (campaignMassPair (domV D d adv k) g)
      NotePreimage.commit 3 Q_P_ext (f1CollisionAllowance nPre nCamp)
      (f1CollisionStrategy D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports fullTs nPre nCamp) →
    (∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (fullTs H)).Nodup) ∧
    (∀ sv ∈ spls, ∀ H, SplVaultShape pool token system sv (after H)) ∧
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ env ix accounts sg b a ok body log,
        r = .call ix accounts sg b a ok body → ix.program_id = pool →
        processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (fun _ infos' _ =>
          (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
          (AspisE2E.ReleaseIds.ReturnedIds →
            AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
            AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId))) ∧
    campaignMass (domV D d adv k) g
      (TheoremA3BadSpl D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs spls) ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
      BinCombinedMerkleCollision.kappa (Q + k * 1111) +
      epsP2Coll Q_P_tot ∧
    campaignMass (domV D d adv k) g
      (TheoremA3BadSpl D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs spls) ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
      epsP2Coll Q_P_tot ∧
    (∀ H, ∃ pre initTx rest, fullTs H = pre ++ initTx :: rest ∧
      Nonempty { L : Reached.PathLedger D d adv k dc lc cellBytes1 pool token system
          (cellBytes1 ∘ dc) cellLamports H //
        L.master = master ∧ L.masterBytes = masterBytes ∧ L.initTx = initTx ∧ L.rest = rest }) ∧
    (∀ H (m : solana_pubkey.Pubkey) (mB : Array U8 32#usize)
        (pre : List ObservedTransaction13) (initTx : ObservedTransaction13) (rest : List ObservedTransaction13),
      fullTs H = pre ++ initTx :: rest →
      SourceStartClean pool m mB initTx →
      Nonempty { L : Reached.PathLedger D d adv k dc lc cellBytes1 pool token system
          (cellBytes1 ∘ dc) cellLamports H //
        L.master = m ∧ L.masterBytes = mB ∧ L.initTx = initTx ∧ L.rest = rest }) ∧
    campaignMass (domV D d adv k) g
      (TheoremA3BadSpl D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs spls) ≤
      exactSoundCost Q k + epsP2Coll Q_P_tot := by
  intro driver contexts adv fullProject campProject fullTs campTxs after Q_P_tot
    ContractReserve hBox8 hnCamp1 hk hSha hCalls adoptedTx hPoolExec hRetAttr hCopyVis
    hInitCopyVis hUnseeded hCopyOA hDataEmpty hTransferPres hCopyTwoFull hTokOwner hSplCpi
    hNonPoolFull hNonSigFull hInit hAs8i hP2Coll
  have hDisch : ∀ sv ∈ spls, ∀ H,
      SplVaultSpecValid pool token system sv ∧
      SplVaultShape pool token system sv
        (campaignFinalState pool runner deployState (((eval H driver).2.map ShaFrame.visible).take nPre)) :=
    fun sv hsv H =>
      as8i_pre_genesis_discharges_vault_spec_and_shape dc lc cellBytes1 select step nPre nCamp state
        pool token system cellLamports rows deployState runner (rootEnv H) H sv
        hUnseeded hCopyOA hDataEmpty hTransferPres hTokOwner hSplCpi
        (adoptedTx H) (hPoolExec H) (hRetAttr H) (hCopyVis H)
        (hCopyTwoFull H) (hNonPoolFull H) (hNonSigFull H) (hAs8i sv hsv H)
  exact theoremA5_SPL dc lc D d ContractAny cellBytes1 refBytes borrow deref
    select step nPre nCamp state padding Q k pool token system master masterBytes cellLamports
    rows deployState runner rootEnv spls Q_P_ext g
    ContractReserve hBox8 hnCamp1 hk hSha hCalls adoptedTx hPoolExec hRetAttr hCopyVis hInitCopyVis
    hUnseeded hCopyOA hDataEmpty hTransferPres
    (fun H t ht => hCopyTwoFull H t (List.mem_of_mem_drop ht))
    hTokOwner hSplCpi
    (fun H t ht => hNonPoolFull H t (List.mem_of_mem_drop ht))
    (fun H t ht => hNonSigFull H t (List.mem_of_mem_drop ht))
    hInit
    (fun sv hsv => (hDisch sv hsv g).1)
    (fun sv hsv H => (hDisch sv hsv H).2)
    hP2Coll

#print axioms unearned_spl_payout_imp_badExtract
#print axioms theoremA4_SPL_imp_badExtract_or_boundedWins
#print axioms theoremA5_SPL
#print axioms as8i_pre_genesis_discharges_vault_spec_and_shape
#print axioms theoremA5_SPL_from_as8i_genesis
#print axioms theoremA5_SPL_no_pool_debits_harmless

end AspisE2E.Spl
