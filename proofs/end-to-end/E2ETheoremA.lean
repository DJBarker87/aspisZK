import E2ETheoremAPayoutBinding
import E2ETheoremAShaAccounting
import E2EHarvestReachedPostTx

/-!
# E2ETheoremA — Theorem A: No Unearned Payout (Native SOL, Attacker Only)

Assembles and proves Theorem A ("no unearned payout or same-note double spend") for native SOL
vaults with an unaided attacker on the frozen HVZK release pin (`1b85fbcc301`):

- `theoremA_core` proves `TheoremACoreStatement` (ZERO Poseidon2 assumption):
  deterministically at every oracle `H`:
  1. every master's committed nullifiers are duplicate-free (M-F1-5 `DoubleSpendRowsE2E.nodup`),
  2. every tracked native SOL vault preserves `NativeVaultShape` and `rentMin`, and
  3. every logged verifier CPI reply in every committed Pool root authenticates the opaque
     `r1_pool_adapter.pool_program_id` and `registry_program_id` (and the concrete pinned IDs
     under `ReleaseIds.ReturnedIds`);
  and probabilistically, on `campaignMass (domV D d adv k) g`, `TheoremABadCore` (any unearned or
  unbound native SOL payout violating M-F2-7, any unauthenticated root history on an initialized
  master `PathLedger`, or any duplicate nullifier) has mass at most BOTH
  - `((Q : ℚ) + k) / 2^100 + BinCombinedMerkleCollision.kappa (Q + k * 1111)` (released Rust
    verifier theorem `AspisBlitzRustClean.rust_campaign_soundness_final`, where
    `kappa N = 6 * N^2 / 2^256`), and
  - `((Q : ℚ) + k) / 2^100` (`AspisE2E.Verifier.rust_campaign_soundness_strict_d4`),
  where `Q` is the single shared SHA-256 query counter covering the adversary's own queries, the
  Pool's SHA-256 calls on adversary-chosen inputs (`markerSeed` + `requireDelivery`), and the
  verifier's SHA-256 queries.

- `theoremA` proves `TheoremAStatement` (full Theorem A):
  extends `theoremA_core` to `TheoremABad = TheoremABadCore ∨ SameNoteDoubleSpend` (adding the
  condition that no two distinct committed spends consume the same note commitment) under the
  adopted Poseidon2 collision-resistance assumption `Poseidon2CR3Bound` (`epsP2Coll Q_P_tot`, no
  zero-preimage assumption `NoteCommitmentZeroPreimageBound` and no `runtimeLogReturns` needed).

- `theoremA_decomposed_sha`: corollary explicitly charging adversary own SHA-256 queries `Q_own`,
  Pool SHA-256 queries `2 * kP` (at most 2 per Pool instruction), and verifier SHA-256 queries
  `1585 * kV` into the shared counter `Q = Q_own + 2 * kP + 1585 * kV`.

Duplicate-salt (Faerie Gold) scope note: because this theorem targets the frozen HVZK pin
(`1b85fbcc301`), duplicate-salt notes remain in scope of the covered code (an attacker can create
fake payments that cannot be spent, while Theorem A bounds unearned payouts and double spends).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.TheoremA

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
open AspisE2E.Exhaustiveness AspisE2E.AsmGlue AspisE2E.AsmGlue.Custody
open AspisE2E.FaithfulVaultEffect.PortS
open AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore AspisE2E.F16BoundCorollary
open AspisE2E.UtxoConservation AspisE2E.CampaignConservation AspisE2E.CostK
open AspisE2E.PoolLedgerRefinement AspisE2E.Assembly.DS AspisE2E.Close
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.RuntimeNP
open AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1 AspisE2E.PortH.G3
open AspisE2E.DriverReplay (project)

attribute [local instance] Classical.propDecidable

/-! ## 1. Propagating `NativeVaultShape` to every instruction of every committed transaction -/

private theorem root_preserves_native_shape
    {dc : DataCells} {lc : LamportCells} {H : Bytes → State}
    {pool token system vault : solana_pubkey.Pubkey} {rentMin : Nat}
    {cells : PoolCellBytes} {lamports : PoolCellLamports} {e : Execution21}
    (rows : AspisE2E.Assembly.DS.PortS.DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cells lamports)
    (hRoot : RootClassE2ENoG3 (oracleSpec dc lc H) pool cells lamports
      rows.createExecute rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost e)
    (hRent : invocationRent rows rentMin e)
    (hShape : NativeVaultShape pool (e.pre vault)) :
    NativeVaultShape pool (e.post vault) := by
  by_cases hm : terminalRoot pool e
  · have hSucc : e.RootSuccess := by
      cases hRoot with
      | nonPoolRoot _ _ _ _ _ _ _ hNe _ _ _ _ _ => exact False.elim (hNe hm.1)
      | poolRoot _ _ hs _ _ => exact hs
    obtain ⟨env, hEp, hr⟩ := hRent hm
    cases hEp with
    | mk ix infos sg b a ok body hEq _ hProc hFaith _ hOwner hData hLamports =>
      subst hEq
      have hb := bundle (vault := vault) rows hFaith hOwner hData hLamports hr (fun hd =>
        False.elim ((by decide :
          [65#u8, 83#u8, 81#u8, 56#u8] ≠ [65#u8, 83#u8, 56#u8, 68#u8])
          (hasPoolMagic_eq (asq8_magic hm.2) hd)))
      exact terminal_preserves_shape env pool vault rentMin infos ix.data.slice _
        hSucc hProc hb hm.2 hShape
  · exact (nonterminal_preserves rows hRoot hm hShape).1

private theorem thread_preserves_native_shape
    {pool vault : solana_pubkey.Pubkey}
    {es : List Execution21} {b a : PhysicalAccountState}
    (hTh : Thread21 es b a)
    (hStep : ∀ e ∈ es, NativeVaultShape pool (e.pre vault) → NativeVaultShape pool (e.post vault))
    (hStart : NativeVaultShape pool (b vault)) :
    (∀ e ∈ es, NativeVaultShape pool (e.pre vault)) ∧ NativeVaultShape pool (a vault) := by
  induction hTh with
  | nil => exact ⟨(fun _ hm => by cases hm), hStart⟩
  | cons e rest b a hPre _ ih =>
    subst hPre
    have hPost : NativeVaultShape pool (e.post vault) := hStep e List.mem_cons_self hStart
    obtain ⟨hRest, hEnd⟩ := ih (fun y hy => hStep y (List.mem_cons_of_mem _ hy)) hPost
    refine ⟨fun y hy => ?_, hEnd⟩
    rcases List.mem_cons.mp hy with rfl | hMem
    · exact hStart
    · exact hRest y hMem

private theorem seq_native_shape_at_instruction
    {dc : DataCells} {lc : LamportCells} {H : Bytes → State}
    {pool token system vault : solana_pubkey.Pubkey} {rentMin : Nat}
    {cells : PoolCellBytes} {lamports : PoolCellLamports}
    {ts : List ObservedTransaction13} {before after : PhysicalAccountState}
    (rows : AspisE2E.Assembly.DS.PortS.DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cells lamports)
    (hSeq : Transactions13 ts before after)
    (hShared : ∀ t ∈ ts, TxClassSharedE2ENoG3 (oracleSpec dc lc H)
      pool system cells lamports rows.createExecute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost t)
    (hFees : ∀ t ∈ ts, t.1.committed = true → balanceFootprint system vault t)
    (hRent : ∀ t ∈ ts, t.1.committed = true → ∀ e ∈ t.1.instructions, invocationRent rows rentMin e)
    (hInit : NativeVaultShape pool (before vault)) :
    ∀ t ∈ ts, t.1.committed = true → ∀ e ∈ t.1.instructions, NativeVaultShape pool (e.pre vault) := by
  have hDistinct := rows.hPoolNeSys system rows.systemId
  have hEntryAll := sequence_entry_of_footprint rows hSeq hShared hFees hRent hInit
  induction ts generalizing before with
  | nil => intro _ hm; cases hm
  | cons t rest ih =>
    obtain ⟨hBef, hRestSeq⟩ := hSeq
    subst hBef
    have hS0 := hShared t List.mem_cons_self
    have hEntry0 : t.1.committed = true → t.1.entry vault = t.1.before vault :=
      hEntryAll t List.mem_cons_self
    have hAfterShape : NativeVaultShape pool (t.1.after vault) := by
      have hRb := rollback_of_nonSystem (vault := vault) hS0
        (fun he => hDistinct (hInit.1.symm.trans he))
      cases hS0 with
      | failed hf _ =>
        have eq : t.1.after vault = t.1.before vault := by simp [Transaction21.after, hf, hRb hf]
        rw [eq]; exact hInit
      | committed hc _ thread roots =>
        have hStart : NativeVaultShape pool (t.1.entry vault) := by rw [hEntry0 hc]; exact hInit
        exact (thread_preserves_native_shape thread
          (fun e he => root_preserves_native_shape rows (roots e he) (hRent t List.mem_cons_self hc e he))
          hStart).2
    intro tx hTx hc e he
    rcases List.mem_cons.mp hTx with rfl | hMemRest
    · cases hS0 with
      | failed hf _ => exact False.elim (Bool.false_ne_true (hf.symm.trans hc))
      | committed hc' _ thread roots =>
        have hStart : NativeVaultShape pool (tx.1.entry vault) := by rw [hEntry0 hc']; exact hInit
        exact (thread_preserves_native_shape thread
          (fun e' he' => root_preserves_native_shape rows (roots e' he') (hRent tx List.mem_cons_self hc' e' he'))
          hStart).1 e he
    · exact ih hRestSeq
        (fun x hx => hShared x (List.mem_cons_of_mem _ hx))
        (fun x hx => hFees x (List.mem_cons_of_mem _ hx))
        (fun x hx => hRent x (List.mem_cons_of_mem _ hx))
        hAfterShape
        (fun x hx => hEntryAll x (List.mem_cons_of_mem _ hx))
        tx hMemRest hc e he

/-! ## 2. Pointwise inclusion: `UnearnedNativePayout → BadExtractV` -/

theorem unearned_native_payout_imp_badExtract {S : Type}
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
    (before after : (Bytes → State) → PhysicalAccountState)
    (natives : List NativeVaultSpec)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) :
    let driver := canonicalShaCampaign dc lc select step n state []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := replayAdversary (project driver contexts) padding
    let ts := fun G => visibleTransactions projectTx (eval G driver).2
    ((eval H driver).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ k →
    Transactions13 (ts H) (before H) (after H) →
    (∀ t ∈ ts H, ConcreteTx dc lc pool system (cellBytes1 ∘ dc) cellLamports natives
      rows.createExecute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost t) →
    receiptCoverage pool (ts H) ((eval H driver).2.map ShaFrame.visible) →
    (∀ nv ∈ natives, ∀ t ∈ ts H, t.1.committed = true → balanceFootprint system nv.vaultKey t) →
    (∀ nv ∈ natives, NativeVaultShape pool (before H nv.vaultKey)) →
    UnearnedNativePayout D d adv k pool ts natives H coins →
    BadExtractV D d adv k H coins := by
  intro driver contexts adv ts hCalls hSeq hSource hCov hBal hNatInit hUnearned
  by_contra hNoBad
  obtain ⟨nv, hnv, t, ht, hc, e, he, hDebit, hNotBound⟩ := hUnearned
  let rowsH := rowsAtOracle rows dc lc H
  have hLink := fun t' ht' =>
    concrete_tx rowsH (concreteTx_at_oracle rows H (hSource t' ht'))
      (frame_from_coverage select step n state projectTx hCov t' ht')
  have hShared : ∀ t' ∈ ts H, TxClassSharedE2ENoG3 (oracleSpec dc lc H)
      pool system (cellBytes1 ∘ dc) cellLamports rowsH.createExecute rowsH.unsigned rowsH.signed
      rowsH.verifier rowsH.writePost rowsH.lamportPost t' := fun t' ht' => (hLink t' ht').1
  have hRent : ∀ t' ∈ ts H, t'.1.committed = true → ∀ e' ∈ t'.1.instructions,
      invocationRent rowsH nv.rentMin e' := fun t' ht' => (hLink t' ht').2.2 nv hnv
  have hShape : NativeVaultShape pool (e.pre nv.vaultKey) :=
    seq_native_shape_at_instruction rowsH hSeq hShared (hBal nv hnv) hRent (hNatInit nv hnv) t ht hc e he
  have hRoot : RootClassE2ENoG3 (oracleSpec dc lc H) pool
      (cellBytes1 ∘ dc) cellLamports rowsH.createExecute rowsH.unsigned rowsH.signed
      rowsH.verifier rowsH.writePost rowsH.lamportPost e := by
    cases hS : hShared t ht with
    | failed hf _ => exact False.elim (Bool.false_ne_true (hf.symm.trans hc))
    | committed _ _ _ roots => exact roots e he
  have hTerm : terminalRoot pool e := debit_forces_terminal rowsH hRoot hShape hDebit
  have hSucc : e.RootSuccess := by
    cases hRoot with
    | nonPoolRoot _ _ _ _ _ _ _ hNe _ _ _ _ _ => exact False.elim (hNe hTerm.1)
    | poolRoot _ _ hs _ _ => exact hs
  obtain ⟨env, hEp, hRentAt⟩ := hRent t ht hc e he hTerm
  have hFound : successAt (eval H driver).2 pool e := covered_success hCov ht hc he hTerm
  cases hEp with
  | mk ix accounts sg b a ok body hEq hProg hProc hFaith _ hOwner hData hLamports =>
    subst hEq
    have hBundle := bundle (vault := nv.vaultKey) rowsH hFaith hOwner hData hLamports hRentAt (fun hd =>
      False.elim ((by decide :
        [65#u8, 83#u8, 81#u8, 56#u8] ≠ [65#u8, 83#u8, 56#u8, 68#u8])
        (hasPoolMagic_eq (asq8_magic hTerm.2) hd)))
    have hSub : ∃ r ∈ campaignRunsV D d adv k H,
        OracleTerminalVerifierCall H pool accounts ix.data.slice r.context :=
      successful_frame_receipt (dc := dc) (lc := lc) (H := H) (pool := pool)
        (accounts := accounts) (data := ix.data.slice) rowsH.metas rowsH.clone
        select step n state padding D d k hCalls hFound
    have hShadow : ∀ r ∈ campaignRunsV D d adv k H, r.reply = rustVerdict H r.context :=
      fun r hr => AspisE2E.AsmGlue.Custody.shadow_reply_eq'
        (paddedModelF AspisBlitzRustConvW15.callerFilter2 D d) (rustVerdict H) adv H k [] [] [] r hr
    exact hNotBound (payout_binding_of_debit D d ContractAny H dc lc env pool nv.vaultKey nv.rentMin
      ix accounts sg b a ok body (campaignRunsV D d adv k H) coins
      hProg hSucc hProc hBundle hTerm.2 hShape hDebit hSub hShadow hNoBad)

/-! ## 3. Theorem A Core (zero Poseidon2 assumption) -/

/-- **Theorem A Core (`theoremA_core`)**: proves `TheoremACoreStatement` with zero Poseidon2
assumptions and zero `runtimeLogReturns` assumption. -/
theorem theoremA_core {S : Type}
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
    (n : Nat) (state : S) (padding : EntryContext)
    (projectTx : List VisibleCall → List ObservedTransaction13)
    (Q k : Nat)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (before after : (Bytes → State) → PhysicalAccountState)
    (natives : List NativeVaultSpec)
    (g : Bytes → State) :
    TheoremACoreStatement dc lc D d ContractAny cellBytes1 refBytes borrow deref
      select step n state padding projectTx Q k pool token system cellLamports
      rows before after natives g := by
  intro ContractReserve hk hSha hCalls hSeq hSource hCov hBal hNatRent hNatInit
  let driver := canonicalShaCampaign dc lc select step n state []
  let contexts := receiptContexts (R := Unit) dc lc padding
  let adv := replayAdversary (project driver contexts) padding
  let ts := fun H => visibleTransactions projectTx (eval H driver).2
  have hLink := fun H t ht =>
    concrete_tx (rowsAtOracle rows dc lc H) (concreteTx_at_oracle rows H (hSource H t ht))
      (frame_from_coverage select step n state projectTx (hCov H) t ht)
  have hShared := fun H t ht => (hLink H t ht).1
  -- 1. Deterministic M-F1-5 per-master nullifier uniqueness.
  have hNodup : ∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup :=
    fun H => (rowsAtOracle rows dc lc H).nodup (ts H) (before H) (after H) (hSeq H)
      (fun t ht => (hShared H t ht).toNoG2.toNoG4.toDS8 (rowsAtOracle rows dc lc H).systemId)
  -- 2. Deterministic native vault shape & rent preservation.
  have hVaults : ∀ nv ∈ natives, ∀ H,
      AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val := by
    intro nv hnv H
    let rowsH := rowsAtOracle rows dc lc H
    have hRent := fun t ht => (hLink H t ht).2.2 nv hnv
    obtain ⟨_, _, hS, hR, _, _⟩ :=
      invocation_seq_solvency H rowsH nv.vaultKey nv.rentMin (hNatRent nv hnv)
        (ts H) (campaignRunsV D d adv k H) (before H) (after H)
        (hNatInit nv hnv H).1 (hNatInit nv hnv H).2 (hSeq H) (by
          intro t ht
          refine ⟨hShared H t ht, ?_, ?_⟩
          · intro hc
            rw [sequence_entry_of_footprint rowsH (hSeq H) (hShared H) (hBal H nv hnv) hRent
              (hNatInit nv hnv H).1 t ht hc]
          · intro hc e he
            refine ⟨hRent t ht hc e he, ?_⟩
            intro shape debit
            have hMagic : terminalRoot pool e := by
              cases hShared H t ht with
              | failed hf _ => exact False.elim (Bool.false_ne_true (hf.symm.trans hc))
              | committed _ _ _ roots => exact debit_forces_terminal rowsH (roots e he) shape debit
            have hFound := covered_success (hCov H) ht hc he hMagic
            cases e with
            | atom _ _ => exact False.elim hFound
            | seq _ _ => exact False.elim hFound
            | call ix accounts sg b a ok body =>
              exact successful_frame_receipt (dc := dc) (lc := lc) (H := H) (pool := pool)
                (accounts := accounts) (data := ix.data.slice) rowsH.metas rowsH.clone
                select step n state padding D d k (hCalls H) hFound)
    exact ⟨hS, hR⟩
  -- 3. Deterministic Pool-to-Verifier program-ID snapshot binding (HVZK pin 1b85fbcc301).
  have hIds : ∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ env ix accounts sg b a ok body log,
        r = .call ix accounts sg b a ok body → ix.program_id = pool →
        processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (fun _ infos' _ =>
          (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
          (AspisE2E.ReleaseIds.ReturnedIds →
            AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
            AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId)) := by
    intro H t ht hcom r hr env ix accounts sg b a ok body log hEq hProg hTrace ix' infos' ret' hMem hRet
    have hFrame := frame_from_coverage select step n state projectTx (hCov H) t ht hcom r hr
    rw [hEq] at hFrame
    have hSnap : SnapshotAccepted dc lc H ix' infos' :=
      source_log_snapshots rows.metas hTrace (hFrame hProg) ix' infos' ret' hMem hRet
    exact ⟨AspisE2E.ReleaseIds.accepted_snapshot hSnap, fun pin => AspisE2E.ReleaseIds.pinned_snapshot pin hSnap⟩
  -- 4. Pointwise inclusion `TheoremABadCore → BadExtractV`.
  have hIncl : ∀ H coins,
      TheoremABadCore D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports ts natives H coins →
      BadExtractV D d adv k H coins := by
    intro H coins hBad
    rcases hBad with hUnearned | hRootHist | hDup
    · exact unearned_native_payout_imp_badExtract dc lc D d ContractAny cellBytes1
        select step n state padding projectTx k pool token system cellLamports rows
        before after natives H coins (hCalls H) (hSeq H) (hSource H) (hCov H) (hBal H)
        (fun nv hnv => (hNatInit nv hnv H).1) hUnearned
    · exact unauthenticated_root_history_imp_badExtract D d ContractAny adv k dc lc
        cellBytes1 refBytes borrow deref pool token system (cellBytes1 ∘ dc) cellLamports
        ts H coins hRootHist
    · obtain ⟨m, hm⟩ := hDup
      exact False.elim (hm (hNodup H m))
  have hMono := campaignMass_mono (domV D d adv k) g hIncl
  exact ⟨hNodup, hVaults, hIds,
    hMono.trans (badExtract_bound_final_of_shared_sha dc lc D d ContractAny ContractReserve
      select step n state padding Q k hk hSha g),
    hMono.trans (badExtract_bound_d4_of_shared_sha dc lc D d ContractAny ContractReserve
      select step n state padding Q k hk hSha g)⟩

/-! ## 4. Full Theorem A ("no unearned payout or same-note double spend") -/

/-- **Theorem A (`theoremA`)**: proves `TheoremAStatement`, combining `theoremA_core` with
`same_note_double_spend_imp_p2coll` and adopted `Poseidon2CR3Bound` (`epsP2Coll Q_P_tot`). -/
theorem theoremA {S : Type}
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
    (n : Nat) (state : S) (padding : EntryContext)
    (projectTx : List VisibleCall → List ObservedTransaction13)
    (Q k : Nat)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (before after : (Bytes → State) → PhysicalAccountState)
    (natives : List NativeVaultSpec)
    (Q_P_tot : Nat) (collFound : CampaignSample → Prop)
    (g : Bytes → State) :
    TheoremAStatement dc lc D d ContractAny cellBytes1 refBytes borrow deref
      select step n state padding projectTx Q k pool token system cellLamports
      rows before after natives Q_P_tot collFound g := by
  intro ContractReserve hk hSha hCalls hSeq hSource hCov hBal hNatRent hNatInit hP2Coll hReduceColl
  let driver := canonicalShaCampaign dc lc select step n state []
  let contexts := receiptContexts (R := Unit) dc lc padding
  let adv := replayAdversary (project driver contexts) padding
  let ts := fun H => visibleTransactions projectTx (eval H driver).2
  obtain ⟨hNodup, hVaults, hIds, _, _⟩ :=
    theoremA_core dc lc D d ContractAny cellBytes1 refBytes borrow deref
      select step n state padding projectTx Q k pool token system cellLamports
      rows before after natives g
      ContractReserve hk hSha hCalls hSeq hSource hCov hBal hNatRent hNatInit
  have hIncl : ∀ H coins,
      TheoremABad D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports ts natives H coins →
      BadExtractV D d adv k H coins ∨ collFound (H, coins) := by
    intro H coins hBad
    rcases hBad with hCore | hSame
    · left
      rcases hCore with hUnearned | hRootHist | hDup
      · exact unearned_native_payout_imp_badExtract dc lc D d ContractAny cellBytes1
          select step n state padding projectTx k pool token system cellLamports rows
          before after natives H coins (hCalls H) (hSeq H) (hSource H) (hCov H) (hBal H)
          (fun nv hnv => (hNatInit nv hnv H).1) hUnearned
      · exact unauthenticated_root_history_imp_badExtract D d ContractAny adv k dc lc
          cellBytes1 refBytes borrow deref pool token system (cellBytes1 ∘ dc) cellLamports
          ts H coins hRootHist
      · obtain ⟨m, hm⟩ := hDup
        exact False.elim (hm (hNodup H m))
    · by_cases hB : BadExtractV D d adv k H coins
      · exact Or.inl hB
      · right
        obtain ⟨L, hPre, hColl⟩ := same_note_double_spend_imp_p2coll D d ContractAny adv k
          dc lc cellBytes1 refBytes borrow deref pool token system (cellBytes1 ∘ dc) cellLamports
          ts H coins (hNodup H) hB hSame
        exact hReduceColl H coins L hPre hColl
  have hUnion :
      campaignMass (domV D d adv k) g
        (TheoremABad D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
          pool token system (cellBytes1 ∘ dc) cellLamports ts natives) ≤
      campaignMass (domV D d adv k) g (BadExtractV D d adv k) + epsP2Coll Q_P_tot := by
    refine (campaignMass_mono (domV D d adv k) g hIncl).trans ?_
    refine (campaignMass_union_le (domV D d adv k) g
      (BadExtractV D d adv k) (fun H coins => collFound (H, coins))).trans ?_
    exact add_le_add le_rfl hP2Coll.2.2
  have hFinal := badExtract_bound_final_of_shared_sha dc lc D d ContractAny ContractReserve
    select step n state padding Q k hk hSha g
  have hD4 := badExtract_bound_d4_of_shared_sha dc lc D d ContractAny ContractReserve
    select step n state padding Q k hk hSha g
  exact ⟨hNodup, hVaults, hIds, by linarith, by linarith⟩

/-! ## 5. Corollary with decomposed SHA-256 budgets (Pool SHA-256 calls charged into `Q`) -/

/-- **Theorem A with Decomposed SHA-256 Counts (`theoremA_decomposed_sha`)**:
When an adversary makes at most `Q_own` direct SHA-256 queries, invokes the Pool at most `kP`
times (each charged at most 2 Pool SHA-256 queries for `markerSeed` and `requireDelivery`), and
reaches at most `kV` verifier invocations (each charged at most 1,585 SHA-256 queries), setting
`Q := Q_own + 2 * kP + 1585 * kV` satisfies the shared SHA-256 budget and yields full Theorem A. -/
theorem theoremA_decomposed_sha {S : Type}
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
    (n : Nat) (state : S) (padding : EntryContext)
    (projectTx : List VisibleCall → List ObservedTransaction13)
    (Q_own kP kV : Nat)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (before after : (Bytes → State) → PhysicalAccountState)
    (natives : List NativeVaultSpec)
    (Q_P_tot : Nat) (collFound : CampaignSample → Prop)
    (g : Bytes → State)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hkV : 1 ≤ kV)
    (hCaps : ∀ H,
      let fs := (eval H (canonicalShaCampaign dc lc select step n state [])).2
      (fs.map (fun f => f.own.length)).sum ≤ Q_own ∧
      (fs.map (fun f => f.call.isPool.toNat)).sum ≤ kP ∧
      (fs.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ kV)
    (hSeq : ∀ H, Transactions13 (visibleTransactions projectTx (eval H (canonicalShaCampaign dc lc select step n state [])).2) (before H) (after H))
    (hSource : ∀ H, ∀ t ∈ visibleTransactions projectTx (eval H (canonicalShaCampaign dc lc select step n state [])).2,
      ConcreteTx dc lc pool system (cellBytes1 ∘ dc) cellLamports natives
        rows.createExecute rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost t)
    (hCov : ∀ H, receiptCoverage pool
      (visibleTransactions projectTx (eval H (canonicalShaCampaign dc lc select step n state [])).2)
      ((eval H (canonicalShaCampaign dc lc select step n state [])).2.map ShaFrame.visible))
    (hBal : ∀ H, ∀ nv ∈ natives, ∀ t ∈ visibleTransactions projectTx (eval H (canonicalShaCampaign dc lc select step n state [])).2,
      t.1.committed = true → balanceFootprint system nv.vaultKey t)
    (hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin)
    (hNatInit : ∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (before H nv.vaultKey) ∧
      nv.rentMin ≤ (before H nv.vaultKey).copied_lamports.val) :
    let driver := canonicalShaCampaign dc lc select step n state []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := replayAdversary (project driver contexts) padding
    let ts := fun H => visibleTransactions projectTx (eval H driver).2
    let Q := Q_own + 2 * kP + 1585 * kV
    Poseidon2CR3Bound (campaignMassPair (domV D d adv kV) g) Q_P_tot epsP2Coll collFound →
    (∀ H coins
      (L : Reached.PathLedger D d adv kV dc lc cellBytes1 pool token system (cellBytes1 ∘ dc) cellLamports H),
      (∃ pre, ts H = pre ++ (L.initTx :: L.rest)) →
      SeqPoseidon2Collision (L.events ContractAny borrow deref H)
        (extWOf D d adv kV (L.events ContractAny borrow deref) H coins) →
      collFound (H, coins)) →
    (∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup) ∧
    (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
    (∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ env ix accounts sg b a ok body log,
        r = .call ix accounts sg b a ok body → ix.program_id = pool →
        processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (fun _ infos' _ =>
          (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
          (AspisE2E.ReleaseIds.ReturnedIds →
            AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
            AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId))) ∧
    campaignMass (domV D d adv kV) g
      (TheoremABad D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports ts natives) ≤
      ((Q : ℚ) + (kV : ℚ)) / (2 : ℚ) ^ 100 +
      BinCombinedMerkleCollision.kappa (Q + kV * 1111) +
      epsP2Coll Q_P_tot ∧
    campaignMass (domV D d adv kV) g
      (TheoremABad D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports ts natives) ≤
      ((Q : ℚ) + (kV : ℚ)) / (2 : ℚ) ^ 100 +
      epsP2Coll Q_P_tot := by
  intro driver contexts adv ts Q hP2Coll hReduceColl
  exact theoremA dc lc D d ContractAny cellBytes1 refBytes borrow deref
    select step n state padding projectTx Q kV pool token system cellLamports
    rows before after natives Q_P_tot collFound g
    ContractReserve hkV
    (shared_sha_budget_of_decomposed dc lc select step n state Q_own kP kV hCaps)
    (fun H => (hCaps H).2.2)
    hSeq hSource hCov hBal hNatRent hNatInit hP2Coll hReduceColl

#print axioms unearned_native_payout_imp_badExtract
#print axioms theoremA_core
#print axioms theoremA
#print axioms theoremA_decomposed_sha

end AspisE2E.TheoremA
