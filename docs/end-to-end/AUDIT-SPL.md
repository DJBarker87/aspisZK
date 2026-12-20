# Independent Audit: End-to-End Soundness for Legacy SPL Token Pools (`e2e-spl` at `fb14b13a16b`)

- **Audit branch**: `e2e-splaudit` (branched from `e2e-spl`, commit `fb14b13a16b70dabc4387106b78b22e2318ebda7`)
- **Native-SOL baseline**: `e2e-sound` commit `0cc6729ce69` (`AUDIT-FINAL-2.md`, release-ready for native SOL)
- **Pinned release baseline**: frozen HVZK `main` line commit `1b85fbcc3012a1ca8d856d671a4f215c82cd5d79` (`10,335` replayed base modules)
- **Pinned legacy SPL Token reference**: `solana-program/token` commit `3d53b934b90d5b5d5716553fbcbf63aa20a07c70`, `program/src/processor.rs` (`1,347` lines, SHA-256 `400cdf9d6d5d18cb3cade83abda7ad4ffb3894ede5e29c189cf8fa2dfa5160a1`)
- **Targets audited**:
  1. `AspisE2E.Spl.theoremA5_SPL` and `TheoremA5SplStatement` (`proofs/end-to-end/E2ESplTheoremA5.lean:465-672`)
  2. `AspisE2E.Spl.theoremB6_SPL_unified` and `theoremB6_SPL_inMemory` (`proofs/end-to-end/E2ESplTheoremB6.lean:197-861`)
  3. Supporting SPL proof modules: `proofs/end-to-end/E2ESplRows.lean`, `E2ESplDispatchExhaustiveness.lean`, `E2ESplVaultCustody.lean`
  4. Non-vacuity module: `proofs/end-to-end/E2ESplNonVacuity.lean` (`nonvacuity_theoremA5_SPL_conditional`, `spl_rows_jointly_satisfiable_unconditional`)
  5. Worker documentation: `docs/end-to-end/SPL.md`, `docs/end-to-end/SPL-ROWS-PROPOSED.md`
- **Independent probe module**: `proofs/end-to-end/audit/AuditSplIndep.lean` (SHA-256 `3cc7f3b4e3fef3ce7225540aa78bccaeca551286eee35eb046aff7e08d279863`; `.olean` SHA-256 `bbeb788b6bf1e387b5774a21308ad451b5dbc1bfcedd5d2337a5a39159e285ff`, `1,021,264 B`; imports zero prior audit files)
- **Probe compile receipt** (against the freshly compiled six `E2ESpl` objects plus the pinned `1b85fbcc301` and `0cc6729ce69` objects, `Lean 4.36.0-rc2`, `-j1 -M7000 -DElab.async=false`, cgroup `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`): exit status `0`, `0` errors, `0` warnings, `0` `sorryAx`, wall time `5.39 s`, peak RSS `6,974,808 KiB` (`6.65 GiB`), swaps `0`.

---

## Executive Verdict and Ranked Findings

**Verdict: HOLD**

The proof engineering, exhaustive `AspisX2` Pool dispatch classification, terminal withdrawal and fee settlement accounting, M-F2-7 payout binding, F1+F2 composition, sharp security bounds (`104.141939` bits for `theoremA5_SPL` and `103.102108` bits for `theoremB6_SPL_*`), clean compilation (`6/6` modules compiled from an empty object directory with `0` errors, `0` warnings, `0` swaps), and axiom footprints (`89` axioms on `theoremA5_SPL` and `114` axioms on `theoremB6_SPL_*`, matching native SOL identically) all check out. No hypothesis is circular or implies the conclusion, and no hidden unapproved premise was added outside the four explicitly proposed SPL rows (`SPL-R1`..`SPL-R4`) and B6's previously disclosed `HonestProverAllocSucceeds`.

The hold is caused by two blocking trust-row faithfulness findings (**SPL-F1** and **SPL-F2**): three of the four proposed runtime rows (`SPL-R2`, `SPL-R3` clause (b), and `SPL-R4`) are strictly too broad and are falsified by real Agave or real legacy `Tokenkeg` (`3d53b934...`) behaviour, as machine-checked by counterexamples in `AuditSplIndep.lean`. Adopting those three rows verbatim would adopt false runtime statements. Narrowing them as specified below is a surgical repair that preserves the proof structure and makes every proposed row faithful to Agave and legacy `Tokenkeg`.

| ID | Severity | Status | Summary | Primary location(s) |
|---|---|---|---|---|
| **SPL-F1** | **HIGH (Blocking)** | **CONFIRMED** | **`SPL-R2` (`TokenCpiOwnerWriteRow`) is false on real Agave.** Quantifies over every CPI `ix` with `ix.program_id ≠ token` and every `token`-owned account `key`. Unlike `PoolCpiOwnerWriteRow` (where `pool` is already on the call stack so Agave's `ReentrancyNotAllowed` blocks `pool → X → pool`), `token` is not on the call stack when `pool` calls `X ≠ token`. Any foreign program `X ≠ token` can CPI into `Tokenkeg` and mutate `copied_data` or `copied_owner`. The `v` clause is also dead weight. Machine-checked counterexample: `AuditSplIndep.probe4_splR2_counterexample_proxy_cpi`. Narrow to `ix.program_id = system` (`system ≠ token`) and prove `ix.program_id = token` for tag-12/18 Pool CPIs from `AspisX2`. | `proofs/end-to-end/E2ESplRows.lean:444-456`, `proofs/end-to-end/E2ESplDispatchExhaustiveness.lean:150-205`, `proofs/end-to-end/E2ESplVaultCustody.lean:572-585`, `proofs/end-to-end/audit/AuditSplIndep.lean:331-370` |
| **SPL-F2** | **HIGH (Blocking)** | **CONFIRMED** | **`SPL-R3(b)` and `SPL-R4` omit `ordinaryVaultAuthority` (non-Multisig and non-system/incinerator), and `SPL-R3(b)` omits non-signer `sv.authority` in `infos`.** In real legacy `Tokenkeg` (`processor.rs:998-1018`), `validate_owner` bypasses `owner_account_info.is_signer` when `sv.authority` is a 355-byte `Tokenkeg` Multisig account, and `process_burn` (`:620`) and `process_close_account` (`:689`) bypass `validate_owner` if `sv.authority` is `system_program` or `incinerator`. In real Agave, unsigned `invoke` (`u`) also forwards any `is_signer = true` already present in `infos`. Neither `SplVaultSpecValid` nor `SplVaultShape` constrains `(st sv.authority)`. Machine-checked counterexamples: `AuditSplIndep.probe4_splR4_counterexample_multisig_authority` and `probe4_splR3b_counterexample_multisig_or_signer`. Narrow both rows and carry `(a sv.authority).copied_owner ≠ token` plus `sv.authority ≠ system ∧ sv.authority ≠ incinerator` in `SplVaultShape`/`SplVaultSpecValid`. | `proofs/end-to-end/E2ESplRows.lean:70-82,530-534,604-608`, `proofs/end-to-end/audit/AuditSplIndep.lean:372-492` |
| **SPL-F3** | **MEDIUM (Non-blocking)** | **CONFIRMED** | **`BoundSplPayoutWitness` omits mint-address and mint-decimals bindings that are already proved internally.** `spl_terminal_shape_and_debit` proves `m0.key = Pubkey.new_from_array inputs.master.identity.asset_mint = sv.mint` and `ms.decimals = decimals` from `root.pre sv.mint` (`spl_plan_decimals_from_mint`, `spl_fee_plan_mint_decimals`), but `splPaid` and `BoundSplPayoutWitness` quantify `∃ decimals unit, value_unit_from_decimals decimals = .ok (.Ok unit)` without binding `asset_mint = sv.mint` or `ms.decimals = decimals` in the exported statement. | `proofs/end-to-end/E2ESplVaultCustody.lean:933-943,1697-1762` |
| **SPL-F4** | **LOW (Non-blocking)** | **CONFIRMED** | **Non-vacuity completeness and witness tightness notes.** (a) `nonvacuity_theoremA5_SPL_conditional` is non-degenerate, but `spl_rows_jointly_satisfiable_unconditional` uses `execute := fun _ _ _ _ _ => .ok (.Err InvalidArgument)`, which satisfies `SPL-R1` vacuously (our `AuditSplIndep.probe4_nonvacuous_spl_rows_joint_sat` supplies a non-vacuous joint satisfier). (b) No conditional non-vacuity theorem exists yet for `theoremB6_SPL_unified` or `theoremB6_SPL_inMemory` (native SOL has `E2ETheoremB6ConditionalNonVacuity`). (c) Round-0 vault creation and Round-1 deposit credit are assumed inside `ValidSplWithdrawalExecutes` (while Round-4 debit, Round-5 double-spend rejection, and Round-6 forgery rejection are proved). | `proofs/end-to-end/E2ESplNonVacuity.lean:283,288,832-962,1345-1382`, `proofs/end-to-end/audit/AuditSplIndep.lean:494-565` |
| **SPL-F5** | **INFO (Scope)** | **CONFIRMED** | **Legacy `Tokenkeg` scope, frozen-vault linkage boundary, and lamport omission.** Scope is strictly legacy `Tokenkeg` (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`); Token-2022 and its extensions (transfer fees, permanent delegates, hooks) are out of scope and fail closed in Rust. Mints with freeze authority are handled cleanly by `Live11` (state byte `1` or `2`), though the auxiliary lemma `nonPoolSplTokenCustodyRow_of_rawRules16` covers `Initialized` (`1`) inputs only (`AmountDomain6` / `NonNative3`). `SplVaultShape` does not track the vault's SOL lamports (on mainnet Agave without rent collection, non-native `Tokenkeg` account lamports can only decrease via `CloseAccount`). | `proofs/end-to-end/E2ESplRows.lean:78-82,614-635`, `programs/aspis-pool/src/vault.rs:25-26,182-242` |

---

## 1. Full Theorem Statements, Complete Hypothesis Inventory, and Circularity Check

### 1.1 Exact Full Statements

#### `AspisE2E.Spl.TheoremA5SplStatement` and `AspisE2E.Spl.theoremA5_SPL` (`proofs/end-to-end/E2ESplTheoremA5.lean:465-613`)

```lean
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
  (∀ H, ∀ t ∈ campTxs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
    ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
      SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost r.pre log) →
  TokenCpiOwnerWriteRow token rows.unsigned rows.signed rows.verifier →
  SplTokenProgramPoolCpiRow pool token rows.unsigned rows.signed →
  (∀ H, ∀ t ∈ campTxs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    NonPoolSplTokenCustodyRow pool token r) →
  (∀ H, ∃ pre initTx rest, fullTs H = pre ++ initTx :: rest ∧
    Nonempty (SourceStartClean pool master masterBytes initTx)) →
  (∀ sv ∈ spls, SplVaultSpecValid pool token sv) →
  (∀ sv ∈ spls, ∀ H, SplVaultShape token sv (initialState H sv.vaultKey)) →
  Bounded.CollisionBound (campaignMassPair (domV D d adv k) g)
    NotePreimage.commit 3 Q_P_ext (f1CollisionAllowance nPre nCamp)
    (f1CollisionStrategy D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports fullTs nPre nCamp) →
  -- 8 Conclusions:
  (∀ H, ∀ m : solana_pubkey.Pubkey,
    (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (fullTs H)).Nodup) ∧
  (∀ sv ∈ spls, ∀ H, SplVaultShape token sv (after H sv.vaultKey)) ∧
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

theorem theoremA5_SPL {S : Type} (dc : DataCells) ... (g : Bytes → State) :
    TheoremA5SplStatement dc lc D d ContractAny cellBytes1 refBytes borrow deref
      select step nPre nCamp state padding Q k pool token system master masterBytes cellLamports
      rows deployState runner rootEnv spls Q_P_ext g
```

#### `AspisE2E.Spl.theoremB6_SPL_unified` and `AspisE2E.Spl.theoremB6_SPL_inMemory` (`proofs/end-to-end/E2ESplTheoremB6.lean:197-529,781-861`)

```lean
theorem theoremB6_SPL_unified
    {Base I S_pre S_st UA W ViewAux Aux : Type}
    (NU : Nat) (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (pool token system master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize) (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (hBox8 : StdBoxArrayFromVec8Preserve AspisRefine.BorrowFix12.Lane12)
    (deployState : PhysicalAccountState) (spls : List SplVaultSpec)
    (Phi_real : Law I) (baseLaw : Law Base) (mkI : Base × (Fin NU → Key) → I)
    (sched : I → List CompiledPayment) (hnonempty : ∀ i : I, 0 < (sched i).length)
    (ownerOf : ∀ i : I, Fin (sched i).length → Fin NU) (key : I → Fin NU → Key)
    (extra : I → List (Key × Key)) (nNotes : Nat)
    (view : Fin NU → I → ViewAux) (saltsOf : ViewAux → List Key)
    (planOf : ViewAux → Key → PreparedWalletPlan) (aux : I → Aux)
    (preSelect : I → S_pre → ShaHistory → Program Bytes State (ShaCall Unit))
    (preStep : I → S_pre → (c : ShaCall Unit) → c.Answer → S_pre)
    (sPre0 : I → S_pre) (nPre nCamp : Nat) (padding : EntryContext)
    (runner : I → CampaignValidatorRunner pool)
    (rootEnv : I → (Bytes → State) → Execution21 → InvocationSyscalls7)
    (stStore : StateOnlyMaskNonceStore S_st) (seen : S_st → Finset State)
    (availState : S_st → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (s0 : S_st) (hseen0 : (seen s0).card ≤ 2 ^ 80)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (hco : I3.StdU16CountOnesAdopted16Nov) (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total) (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total) (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (zRow : ZeroizingArray32Row) (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32) (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc : HonestProverAllocSucceeds)
    (avail : Nat → Fin 8 → Fin 16 → Bool) (failure : I → Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool) (initHist simInitHist : AspisRR.History)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes) (x0 : AspisRR.Public)
    (interp : _root_.Array (AspisWideTower.WideExact × AspisWideTower.WideExact) →
      Option (CompPoly.CBivariate AspisWideTower.WideExact))
    (hok : InterpOK interp)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (ownDrv : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W → Script Bytes State (Reply WireI))
    (uadv : List TypedPublic → Aux → UnifiedAdversary4 W)
    (b : Budget) (dom : Finset Bytes) (outside : Bytes → State)
    (base program : I → Fin b.calls → State) (t Q_hkdf QA Q_P_adv Q_P_hon : Nat) :
    -- let Q_P_f1_ext, Q_P_f1, Q_P_theft_ext, Q_P_theft, Q := b.work + honestCallShaCap * b.calls,
    --     kV := b.submissions, Phi_ideal, inSupp, own, fullAdv, fullDrv, rngCap, select, driver,
    --     contexts, adv, fullProject, campProject, fullTs, campTxs, initialState, after, calls,
    --     protectedKeys, serialize, initial, simInitial, lawPage, lawSeed, f1Strat
    1 ≤ NU → 1 ≤ nCamp → b.submissions = nPre + nCamp →
    b.work + 1526 * b.calls ≤ 2 ^ 100 → b.submissions ≤ 2 ^ 100 → b.calls ≤ 2 ^ 20 →
    ∀ (hc1 : 1 ≤ b.calls)
      (hNotesCap : ∀ i ∈ Phi_ideal.weights.map Prod.fst, (protectedInputs (sched i) (extra i)).length ≤ nNotes)
      (fullDrvFn : List TypedPublic → Aux → OwnDriver W EntryContext Unit),
    (∀ i, inSupp i → fullDrv i = fullDrvFn (publicSchedule (sched i)) (aux i)) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds,
      ∀ rc ∈ (tapeLaw (PublicCampaign.walletLaw walletMu walletNu wallet_product) b.calls).weights.map Prod.fst,
      domV D d0 (adv i seeds rc) kV ⊆ dom ∪ cwsSet (base i) (program i) seeds) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports []
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv i H) tx) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions, AgaveExecutesPoolEntrypointRow pool (rootEnv i H r) r) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc)) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ix.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8] →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyOwnerAndAccountReadbackRow32 rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    -- SPL-R1..R4 (PROPOSED, NOT ADOPTED):
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ campTxs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    TokenCpiOwnerWriteRow token rows.unsigned rows.signed rows.verifier →
    SplTokenProgramPoolCpiRow pool token rows.unsigned rows.signed →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ campTxs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions, NonPoolSplTokenCustodyRow pool token r) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H,
      ∃ pre initTx rest, fullTs i seeds rc H = pre ++ initTx :: rest ∧
        Nonempty (SourceStartClean pool master masterBytes initTx)) →
    (∀ sv ∈ spls, SplVaultSpecValid pool token sv) →
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc, ∀ sv ∈ spls, ∀ H,
      SplVaultShape token sv (initialState i seeds rc H sv.vaultKey)) →
    Bounded.CollisionBound
      (fun E => unifiedSeedMass b.calls Phi_real lawSeed
        (fun i x coins => E (i, (x.1, x.2.1, x.2.2.oracle, coins))))
      NotePreimage.commit 3 Q_P_f1_ext (f1CollisionAllowance nPre nCamp) f1Strat →
    ∀ hA_avail hdistinct hreturned hwt het hmu hnu hguards hC hdom hWithin
      hKey hRowKey hViewIndep hPlanOf hSaltsOf,
    HKDFKeyIndependence (Law.sigmaD Phi_real lawPage) (Law.sigmaD Phi_ideal lawPage)
      epsSha256Prf NU t Q_hkdf (fun z => theftContractWin z.1 z.2) →
    (∀ s c' u, KDFRandomOracle ... (observeTheftPkProbeQAlg5 ...)) →
    (∀ s c', Bounded.CollisionBound ... nullifierPair 2 Q_P_theft_ext
      (theftCollisionAllowance NU nNotes b.submissions) (observeTheftCollisionStrategy5 ...)) →
    -- 8 Conclusions (matching `theoremB6_unified` on `unifiedBadSpl := TheoremA3BadSpl ∨ poolTheftWin`):
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ m, (committedNullifiersForMaster pool m (fullTs i seeds rc H)).Nodup) ∧
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc, ∀ sv ∈ spls, ∀ H, SplVaultShape token sv (after i seeds rc H sv.vaultKey)) ∧
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H, ... ReleaseIds ...) ∧
    badMassSpl ≤ b5ExactBound NU Q kV Q_P_f1 QA Q_P_theft t Q_hkdf (seen s0).card b ∧
    (NU ≤ 2 ^ 20 → Q_P_theft ≤ 2 ^ 114 → badMassSpl ≤ b5D4Bound NU Q kV Q_P_f1 QA Q_P_theft t Q_hkdf b) ∧
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H, ∃ pre initTx rest, ... PathLedger for master ...) ∧
    (∀ i ∈ Phi_real.weights.map Prod.fst, ∀ seeds rc H m mB pre initTx rest, ... universal PathLedger ...) ∧
    badMassSpl ≤ b6SharpBound NU Q_P_f1 QA Q_P_theft t Q_hkdf (seen s0).card b
```

`theoremB6_SPL_inMemory` (`E2ESplTheoremB6.lean:781-861`) is an `abbrev` instantiating `theoremB6_SPL_unified` with `inMemoryPairKeyStore`, `pairStoreSeen`, `inMemoryPairKeyStore_contractLive`, `([] : List (State × State))`, and `pairStoreSeen_nil_card_le5`, removing `10` binders (`S_st`, `UA`, `stStore`, `seen`, `availState`, `ioOk`, `ioNext`, `wc`, `s0`, `hseen0`: `132` binders vs `142`).

### 1.2 Complete Hypothesis Classification (Including Unpacked Structure Fields)

#### `theoremA5_SPL` (`50` top-level binders in `TheoremA5SplStatement`, unpacked completely)

| Premise / Binder (including structure fields) | Category | Audit notes |
|---|---|---|
| `{S}`, `dc`, `lc`, `D`, `d`, `cellBytes1`, `refBytes`, `select`, `step`, `nPre`, `nCamp`, `state`, `padding`, `Q`, `k`, `pool`, `token`, `system`, `master`, `masterBytes`, `cellLamports`, `deployState`, `runner`, `rootEnv`, `spls`, `Q_P_ext`, `g` | Setting | Reader-chosen carriers, adversary, oracle, and parameters. `CampaignValidatorRunner` (`E2EHarvestCampaignTrace.lean:112-120`) has `8` data fields and `0` `Prop` fields. `SplVaultSpec` (`E2ESplRows.lean:59-63`) has `4` data fields (`vaultKey`, `mint`, `authority`, `initial`) and `0` `Prop` fields. |
| `ContractAny`, `ContractReserve`, `borrow`, `deref`, `StdBoxArrayFromVec8Preserve Lane12` (V1) | Adopted row | Adopted 4/9–12 Nov 2026 (`chunksExactU8`, `tryReserveExact`, `tryBorrowData`, `refDeref`) and 19 Dec 2026 (V1 value preservation only). |
| `rows : DoubleSpendRowsE2E` (`36` fields, `E2EAssembly.lean:78-117`): `systemId`, `tokenId`, `hPoolNeSys`, `hPoolNeTok` (deployment facts); `createExecute`, `unsigned`, `signed`, `VerifierAccepts`, `response`, `verifier`, `execute`, `writePost`, `lamportPost` (`9` carrier functions); `eqRow`, `bytesRow`, `clone`, `metas`, `builders`, `createBoundary`, `createMeta`, `allocateMeta`, `assignMeta`, `transferMeta`, `unsignedFrame`, `signedFrame`, `createFrame`, `verifierBoundary`, `verifierFrame`, `boundary`, `frame`, `writeBoundary`, `writeFrame`, `lamportBoundary`, `ownerRow`, `hBorrowCarried`, `hLamportsCarried` (`23` adopted SDK/CPI/write/owner rows) | Adopted row + Setting + Deployment fact | Identical to `theoremA5` (`AUDIT-FINAL-2.md` §(d).2). Note `rows.tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token` pins `token` to legacy `Tokenkeg`. |
| `1 ≤ nCamp`, `1 ≤ k`, `∀ H, (eval H driver).1.length ≤ Q`, `∀ H, verifierInvocations.sum ≤ k` | Setting | Campaign length, SHA-256 query cap `Q`, and verifier invocation cap `k`. |
| `AdoptedTxRows` (`E2EHarvestProposedRuntimeRows.lean:689-724`, instantiated with `natives := []`): committed branch has `preprocess13` (4 Nov), and for each root either `AdoptedPoolRootRows` (`RuntimeFaithfulPool33S`, `WriteOwnAccountBoundsRow`, `EntryOwner8`, `EntryData`, `EntryLamports`, `ZRowS`, `ClusterRentMinAt` vacuously true on `[]`) or `nonPoolRoot` (`ix.program_id ≠ pool`, `AllCallsSucceeded`, `TreeEndpoints`, `AtomPoolOwnerWrite`, `ZeroAssignAtomRow`, `NestedPoolGateS`); failed branch has `FailedTransactionRow43` | Adopted row + Setting | Identical to `theoremA5`, with native-SOL vault list set to `[]`. `PreprocessFeePayerOwnerRow` is removed (discharged by `preprocess13_nonDebitingSpl`). |
| `AgaveExecutesPoolEntrypointRow`, `OnReplies log (CpiReturnDataAttributionRow dc lc)`, `SignedCopyCpiReadbackRow32`, `SignedCopyOwnerAndAccountReadbackRow32` (V2 on `AS8I`) | Adopted row | Adopted 13–14 Dec and 19 Dec 2026 (`AUDIT-FINAL-2.md` §(d).2). |
| `SignedCopyTwoCpiReadbackRow32` on committed Pool roots in `campTxs H` | **PROPOSED SPL row (SPL-R1)** | **NOT ADOPTED.** Faithful to Agave + `account_write.rs:194-225`. |
| `TokenCpiOwnerWriteRow token rows.unsigned rows.signed rows.verifier` | **PROPOSED SPL row (SPL-R2)** | **NOT ADOPTED. Finding SPL-F1**: too broad (false on real Agave for foreign CPI proxies `ix.program_id ≠ token`). |
| `SplTokenProgramPoolCpiRow pool token rows.unsigned rows.signed` | **PROPOSED SPL row (SPL-R3)** | **NOT ADOPTED. Finding SPL-F2**: clause (b) too broad (omits non-Multisig `sv.authority` and non-signer `sv.authority` in `infos`); clauses (a) and (c) faithful. |
| `NonPoolSplTokenCustodyRow pool token r` on committed roots in `campTxs H` | **PROPOSED SPL row (SPL-R4)** | **NOT ADOPTED. Finding SPL-F2**: too broad (omits non-Multisig `sv.authority` and `sv.authority ≠ system ∧ sv.authority ≠ incinerator`). |
| `∀ H, ∃ pre initTx rest, fullTs H = pre ++ initTx :: rest ∧ Nonempty (SourceStartClean pool master masterBytes initTx)` (`SourceStartClean`: `hMasterBytes`, `hClean : PreInitClean`, `hInitCommitted`, `hInitInsts`, `hInitEq`, `hInitProg`, `hInitMagic`, `hInitMasterKey`) | Deployment fact | Pure deployment-history facts (`0` V1/V2 fields, identical to `theoremA5`). |
| `∀ sv ∈ spls, SplVaultSpecValid pool token sv` (`Initial11 token sv.mint sv.authority sv.initial ∧ Canonical11 pool sv.authority`) and `∀ sv ∈ spls, ∀ H, SplVaultShape token sv (initialState H sv.vaultKey)` (`copied_owner = token`, `custodyConfigurationBytes = custodyConfigurationBytes sv.initial`, `Live11`) | Deployment fact | SPL analogue of `hNatRent` and `hNatInit`. Pins legacy `Tokenkeg`, clean initial vault (`has_delegate = false`, `delegated_amount = 0`, `is_native = false`, `has_close_authority = false`), canonical off-curve Pool PDA authority, and valid initial vault shape at campaign start. |
| `Bounded.CollisionBound (campaignMassPair (domV D d adv k) g) NotePreimage.commit 3 Q_P_ext (f1CollisionAllowance nPre nCamp) (f1CollisionStrategy ...)` + `campaignMass` SHA-256 ROM | Standard crypto assumption | Adopted Poseidon2 CR (9–10 Dec 2026) and SHA-256 random-oracle model. |
| **Other** | **None (`0`)** | Zero hidden or unclassified premises on `theoremA5_SPL`. |

#### Additional Hypotheses on `theoremB6_SPL_unified` (`142` binders) and `theoremB6_SPL_inMemory` (`132` binders)

`theoremB6_SPL_unified` carries every F1/SPL premise above (quantified over `i ∈ Phi_real.weights.map Prod.fst`, `seeds`, `rc`, `H`) plus the exact F2 binders audited in `AUDIT-FINAL-2.md` §(d).2:
- **Setting**: `NU`, `pad`, `Phi_real`, `baseLaw`, `mkI`, `sched`, `hnonempty`, `ownerOf`, `key`, `extra`, `nNotes`, `view`, `saltsOf`, `planOf`, `aux`, `preSelect`, `preStep`, `sPre0`, `stStore`, `seen`, `availState`, `ioOk`, `ioNext`, `wc`, `s0`, `hseen0`, `avail`, `failure`, `dupAbort`, `initHist`, `simInitHist`, `cost`, `charges`, `exposed`, `x0`, `interp`, `hok`, `rest`, `ownDrv`, `uadv`, `b`, `dom`, `outside`, `base`, `program`, `t`, `Q_hkdf`, `QA`, `Q_P_adv`, `Q_P_hon`, budget inequalities (`1 ≤ NU`, `1 ≤ nCamp`, `b.submissions = nPre + nCamp`, `b.work + 1526 * b.calls ≤ 2^100`, `b.submissions ≤ 2^100`, `1 ≤ b.calls ≤ 2^20`), `hNotesCap`, `fullDrvFn`, `hFullDrvEq`, `hDomV`, `hA_avail`, `hdistinct`, `hreturned`, `hwt`, `het`, `hmu`, `hnu`, `hguards`, `hC`, `hdom`, `hWithin`, `hKey`, `hRowKey`, `hViewIndep`, `hPlanOf`, `hSaltsOf` (`wc` and `hseen0` discharged in `theoremB6_SPL_inMemory`).
- **Adopted rows**: `contents_exact`, `hco`, `htz`, `hrange`, `sortTotal`, `sortAdopted`, `dedupTotal`, `dedupAdopted`, `zRow`, `revBits`, `wrap32`, `wrap64`, `row32`, `row64`, `hasref32`.
- **Standard crypto assumptions**: `HKDFKeyIndependence`, `KDFRandomOracle`, F2 `Bounded.CollisionBound ... nullifierPair`, `unifiedSeedMass` SHA-256 ROM.
- **Other (`1`, previously disclosed non-adopted premise)**: `hAlloc : HonestProverAllocSucceeds` (owner 16 & 19 Dec 2026: exact finite prover `try_reserve_exact` allocations from `816 B` to `16 MiB`; explicitly disclosed and inherited unchanged from native-SOL `theoremB6_*`). Zero new "other" premises were introduced by the SPL extension.

### 1.3 Circularity Check

No hypothesis on `theoremA5_SPL`, `theoremB6_SPL_unified`, or `theoremB6_SPL_inMemory` is equivalent to or implies the security conclusion:
- `SPL-R1` states only post-CPI readback for `invoke_signed_copy_two_v1`; it says nothing about token amounts, verifier acceptance, or spend witnesses.
- `SPL-R2` and `SPL-R3` state only per-CPI owner/data preservation and legacy `Tokenkeg` tag-18/tag-12 transitions; they do not forbid Pool debits when `metaKey1 ix 0 = some sv.vaultKey` (signed `TransferChecked` withdrawals are allowed to debit arbitrarily under `SPL-R3(c)`). Exact withdrawal and fee accounting, debit-to-statement matching, and M-F2-7 witness binding are proved from the frozen `AspisX2` translation (`E2ESplDispatchExhaustiveness.lean`, `E2ESplVaultCustody.lean`).
- `SPL-R4` applies strictly to non-Pool roots (`NoPool44 pool root`) and says nothing about Pool roots (`ix.program_id = pool`), where all real withdrawal debits occur.
- `AuditSplIndep.probe4_nonvacuous_spl_rows_joint_sat` and `nonvacuity_theoremA5_SPL_conditional` confirm consistency without degenerate collapse.

---

## 2. Event, Budget, and Security Bound Verification (`104.141939` / `103.102108` Bits)

Programmatic `Lean.Expr` inspection in `AuditSplIndep.lean` confirms:
- `TheoremA5SplStatement` has `8` conjuncts, with `lhs5_eq_lhs8 = true` (conjunct 5 and conjunct 8 bound the definitionally identical `campaignMass (domV D d adv k) g (TheoremA3BadSpl ...)` event) and conjunct 8 RHS equal to `exactSoundCost Q k + epsP2Coll Q_P_tot`, matching `TheoremA5Statement` verbatim.
- `theoremB6_SPL_unified` (and `theoremB6_SPL_inMemory`) has `8` conjuncts, with `lhs4_eq_lhs8 = true` (conjunct 4 and conjunct 8 bound the definitionally identical `unifiedSeedMass b.calls Phi_real lawSeed unifiedBadSpl` event where `unifiedBadSpl := TheoremA3BadSpl ∨ poolTheftWin`) and conjunct 8 RHS equal to `b6SharpBound NU Q_P_f1 QA Q_P_theft t Q_hkdf (seen s0).card b`, matching `theoremB6_unified` verbatim.
- `TheoremA3BadSpl` mirrors `TheoremA3Bad` component-for-component: `UnearnedSplPayout ∨ UnauthenticatedRootHistory ∨ DuplicateNullifier ∨ SameNoteDoubleSpend`. The budget formulas (`Q`, `k`, `Q_P_tot = Q_P_ext + 4*(nPre + nCamp)`, `honestCallShaCap = 28,424,750`, `poseidonBudgetF1B5`, `poseidonBudgetTheftB5`) are reused unchanged from `0cc6729ce69`.

Independent exact rational recomputation (Python `fractions.Fraction` + `decimal.Decimal` at `prec = 60`, corroborated by machine-checked Lean certificates `AuditSplIndep.probe3_a5_spl_exceeds_104_14_bits` and `probe3_b6_spl_exceeds_103_10_bits`) at `Q = b.work = 2^64`, `k = b.calls = b.submissions = NU = nNotes = 2^20`, `nPre = nCamp = 2^19`, `QA = Q_P_adv = t = Q_hkdf = 2^64`, `Q_P_hon = 2^30`:

| Bound / Component | Exact value (decimal) | Binary exponent | Bits (`log2(work / bound)`) | Matches native SOL? |
|---|---:|---:|---:|---|
| `theoremA5_SPL` legacy `(Q + k)/2^100 + epsP2Coll` | `1.455191522837 × 10^-11` | `2^-36.000000` | `100.000000` (`< 100`) | Identical |
| **`theoremA5_SPL` sharp `exactSoundCost + epsP2Coll`** | **`8.242750482171 × 10^-13`** | **`2^-40.141939`** | **`104.141939`** (`> 104.14`) | **Identical** |
| `theoremB6_SPL_*` F1 `exactSoundCost (Q_b6, k)` | `8.242763800477 × 10^-13` | `2^-40.141937` | `104.141937` | Identical |
| `theoremB6_SPL_*` F1 `epsP2Coll (Q_P_f1)` | `1.128474582160 × 10^-36` | `2^-119.415037` | `183.415037` | Identical |
| `theoremB6_SPL_*` F2 `theftSha6 b` | `4.156754584993 × 10^-13` | `2^-41.129608` | `105.129608` | Identical |
| `theoremB6_SPL_*` F2 `epsB4 (NU, QA + 101k)` | `4.276423552103 × 10^-50` | `2^-164.000000` | `228.000000` | Identical |
| `theoremB6_SPL_*` F2 `epsP2Coll (Q_P_theft)` | `1.128474582178 × 10^-36` | `2^-119.415037` | `183.415037` | Identical |
| `theoremB6_SPL_*` F2 `epsHKDFKeyIndepSha256 (2^20, 2^64, 2^64)` | `4.547473508865 × 10^-13` | `2^-41.000000` | `105.000000` | Identical |
| `theoremB6_SPL_*` F2 `freshNzFailBound (2^20, 0)` / `(2^20, 2^80)` | `4.484155 × 10^-44` / `6.462349 × 10^-27` | `2^-144.0` / `2^-87.0` | `208.0` / `151.0` | Identical |
| **`theoremB6_SPL_*` sharp `b6SharpBound` (`seen = 0` or `2^80`)** | **`1.694699189434 × 10^-12`** | **`2^-39.102108`** | **`103.102108`** (`> 103.10`) | **Identical** |
| *Alt: `b6SharpBound` (`t + Q_hkdf = 2^64`, `seen = 2^80`)* | `1.467325513990 × 10^-12` | `2^-39.309948` | `103.309948` (`> 103.30`) | Identical |

---

## 3. Audit of the Four Proposed SPL Runtime Rows (`SPL-R1`..`SPL-R4`)

### Scope Check: Legacy `Tokenkeg` Only, Delegates, Close Authority, Freeze Authority, and Transfer Fees

Both the frozen Rust Pool program (`programs/aspis-pool/src/vault.rs`) and the Lean theorems are explicitly restricted to the legacy SPL Token program (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`). `Initial11` (`AspisVaultCustodyBytes11.lean:80-85`, required by `SplVaultSpecValid`) and `rows.tokenId` bind `token` to `vault.LEGACY_SPL_TOKEN_PROGRAM_ID` (`AspisX2/Funs.lean:14074-14076`: `Pubkey.from_str_const "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"`). `parse_legacy_mint_v1` (`vault.rs:182-197`) rejects any mint whose data length is not `82`, `parse_legacy_token_account_v1` (`vault.rs:199-231`) rejects any token account whose data length is not `165`, and `require_token_owned_account` / `require_token_program_account` reject any owner other than `LEGACY_SPL_TOKEN_PROGRAM_ID`. Token-2022 accounts and extensions (transfer fees, permanent delegates, transfer hooks, confidential transfers) fail closed in Rust and lie outside the scope of `theoremA5_SPL` and `theoremB6_SPL_*`. Legacy `Tokenkeg` (`processor.rs:313-320`) charges zero transfer fees.

Across all four active Pool instructions in `programs/aspis-pool/src/` (`AS8I`, `AS8C`, `AS8D`, `ASQ8`), direct inspection of `pair_forest.rs`, `processor.rs`, and `vault.rs` confirms that `POOL_V1_VAULT_AUTHORITY_SEED` (`b"aspis-pool-vault-authority-v1"`) is used in `invoke_signed` at only one site in the active pair-forest entrypoint (`pair_forest.rs:3299-3306`, `settle_terminal_withdrawal_v1`), where it signs a `Tokenkeg` `TransferChecked` (tag `12`) instruction. No Pool path ever invokes `Tokenkeg` `Approve` (tag `4`), `ApproveChecked` (tag `13`), `SetAuthority` (tag `6`), `Burn`/`BurnChecked` (tags `8`, `15`), or `CloseAccount` (tag `9`), and no Pool path ever signs a System `CreateAccount`/`Allocate`/`Assign` instruction for `sv.authority`. Because `Initial11` requires `Clean parsed` (`has_delegate = false`, `delegated_amount = 0`, `is_native = false`, `has_close_authority = false`) and `SplVaultShape` preserves `custodyConfigurationBytes`, neither a delegate nor a close authority can be set on `sv.vaultKey` by any Pool path, nor by any non-Pool path **provided** `sv.authority` is an ordinary (non-Multisig, non-system/incinerator) account (Finding **SPL-F2**).

Mints with a freeze authority (such as USDC) are accepted by `parse_legacy_mint_v1` (`vault.rs:187`), so the mint freeze authority can legally invoke `FreezeAccount` (tag `10`) or `ThawAccount` (tag `11`) in a non-Pool transaction (`processor.rs:713-754`). `SplVaultShape` accommodates this accurately by excluding state byte `108` from `custodyConfigurationBytes` and using `Live11` (`stateByte11 = some 1 ∨ some 2`). While frozen, deposits and withdrawals fail closed (`parse_legacy_token_account_v1` checks `data[108] == 1` and `Tokenkeg::process_transfer` rejects frozen accounts at `processor.rs:249-251`), causing an availability pause without fund theft.

### Row-by-Row Assessment

#### SPL-R1: `SignedCopyTwoCpiReadbackRow32` (`E2ESplRows.lean:282-324`)

When the Pool program executes an SPL withdrawal or relayer fee settlement, the Pool calls `account_write::invoke_signed_copy_two_v1` (`programs/aspis-pool/src/account_write.rs:194-225`), which invokes `solana_program::program::invoke_signed` and immediately copies the owner, lamports, and data bytes of two accounts (`account_infos[first]` and `account_infos[second]`) into a pair of `AccountCopyV1` values. SPL-R1 states that whenever one of those calls succeeds along a committed Pool root's execution log, the two copied account snapshots returned to the Pool match the actual post-CPI physical account states produced by the Agave runtime at those two account keys. This is the exact two-account analogue of the owner-adopted `SignedCopyCpiReadbackRow32` (13 December 2026) and `SignedCopyOwnerAndAccountReadbackRow32` (19 December 2026), matches Agave's `InvokeContext::update_caller_account` write-back semantics on successful CPIs, and cannot be proved from the frozen translation because `invoke_signed_copy_two_v1` is an opaque Aeneas external axiom.

- **Faithfulness**: Faithful to Agave and `account_write.rs:194-225`; not too broad; not provable from `AspisX2`.
- **Recommendation**: **ADOPT**.

#### SPL-R2: `TokenCpiOwnerWriteRow` (`E2ESplRows.lean:444-456`)

SPL-R2 states that whenever the Pool makes any cross-program invocation (`invoke`, `invoke_signed`, or the verifier call `v`) to any program whose identifier differs from `token`, the owner and data bytes of every `token`-owned account remain completely unchanged. As written, this statement is false on real Agave because `token` is not on the CPI call stack when the Pool calls another program, so Agave's re-entrancy rule does not stop a callee program `proxy ≠ token` from performing a nested CPI into `Tokenkeg` and modifying a `token`-owned account's data bytes or closing it. Native SOL's `PoolCpiOwnerWriteRow` avoided that pitfall only because `pool` itself is already on the call stack during any Pool CPI, so Agave's `ReentrancyNotAllowed` genuinely blocks `pool → X → pool`. In reality, the SPL custody proof only applies SPL-R2 to System program CPIs (the verifier clause `v` is never used, and the only non-System `ix.program_id ≠ token` branches in `fold_nonTermSpl_preserves` and `noTransfer_preserves_spl_owner_data` arise because `NoTransferIx16` and `SafeIx` omitted `ix.program_id = token` from their tag-18 and tag-12 disjuncts, a fact provable directly from `AspisX2`). Machine-checked counterexample: `AuditSplIndep.probe4_splR2_counterexample_proxy_cpi`.

- **Faithfulness**: **Too broad / false on real Agave** (Finding **SPL-F1**); the `ix.program_id = token` tag-12/18 provenance is provable from `AspisX2`, leaving only the System-program case (`ix.program_id = system`, which executes zero CPIs in Agave) as a genuine runtime row.
- **Recommendation**: **NARROW** to `ix.program_id = system` (with `system ≠ token`, dropping the unused `v` conjunct) and prove `ix.program_id = token` on tag-12/18 Pool CPIs from `AspisX2`.

#### SPL-R3: `SplTokenProgramPoolCpiRow` (`E2ESplRows.lean:518-541`)

SPL-R3 collects three properties of legacy `Tokenkeg` instructions invoked by the Pool on a valid live clean vault account: clause (a) states that opcode `18` (`InitializeAccount3`) leaves an already-live vault's owner and data unchanged; clause (b) states that an unsigned opcode `12` (`TransferChecked` via `invoke`) preserves vault shape and never decreases the vault's token balance; and clause (c) states that a signed opcode `12` (`TransferChecked` via `invoke_signed`) preserves vault shape and never decreases the vault's token balance unless the vault is the transfer source at account index `0`. Checking against `solana-program/token` commit `3d53b934...` (`program/src/processor.rs`), clause (a) is faithful because `_process_initialize_account` (`:105-107`) rejects any `Initialized` or `Frozen` account with `AlreadyInUse` and writes only `accounts[0]`, and clause (c) is faithful because `process_transfer` (`:227-341`) rejects frozen accounts, preserves all custody bytes on clean non-native accounts, and debits only `accounts[0]`. Clause (b), however, is too broad as written: on real Agave and `Tokenkeg`, an unsigned `invoke` forwards any `is_signer = true` flag already present in `infos`, and `validate_owner` (`processor.rs:998-1018`) authorises a transfer without any signature from `sv.authority` whenever the account at `sv.authority` is a 355-byte `Tokenkeg` Multisig, neither of which is excluded by `SplVaultSpecValid` or `SplVaultShape`. Machine-checked counterexample: `AuditSplIndep.probe4_splR3b_counterexample_multisig_or_signer`.

- **Faithfulness**: Clauses (a) and (c) are faithful to legacy `Tokenkeg` (`3d53b934...`) and not provable from `AspisX2`; **clause (b) is too broad** (Finding **SPL-F2**).
- **Recommendation**: **NARROW** clause (b) by adding the preconditions `¬ ((st sv.authority).copied_owner = token ∧ (st sv.authority).copied_data.deref.val.length = 355)` (or `(st sv.authority).copied_owner ≠ token`) and `∀ a ∈ infos.val, a.key = sv.authority → a.is_signer = false` (discharged at root Pool calls because off-curve PDAs cannot be transaction signers); keep clauses (a) and (c) unchanged.

#### SPL-R4: `NonPoolSplTokenCustodyRow` (`E2ESplRows.lean:604-608`)

SPL-R4 states that any committed root instruction whose entire call tree excludes the Pool program (`NoPool44 pool root`) preserves `SplVaultShape` and never decreases `splVaultAmount` for every valid SPL vault `sv`. Against `solana-program/token` commit `3d53b934...`, every debiting, closing, delegating, or authority-changing instruction (`process_transfer`, `process_approve`, `process_revoke`, `process_set_authority`, `process_burn`, `process_close_account`) requires authority validation for `sv.authority` on a clean non-native vault, while `process_mint_to` only credits, `process_toggle_freeze_account` only toggles state byte `108` between `1` and `2` (preserving `Live11`, `custodyConfigurationBytes`, and `amount`), and `process_sync_native` rejects non-native accounts. However, SPL-R4 as written omits the `ordinaryVaultAuthority` restriction that the Round-11/16 `SPL-LEGACY-EXEC21` contract explicitly required: if `(root.pre sv.authority)` is a 355-byte `Tokenkeg` Multisig account, `validate_owner` (`processor.rs:998-1018`) succeeds via external multisig signers without any Pool call, and if `sv.authority` equals `system_program` or `incinerator`, `process_burn` (`:620`) and `process_close_account` (`:689`) skip `validate_owner` completely. Machine-checked counterexample: `AuditSplIndep.probe4_splR4_counterexample_multisig_authority`. Because Aspis Pool never assigns `sv.authority` to `Tokenkeg`, adding `(a sv.authority).copied_owner ≠ token` to `SplVaultShape` and `sv.authority ≠ system ∧ sv.authority ≠ incinerator` to `SplVaultSpecValid` makes SPL-R4 faithful to Agave and legacy `Tokenkeg`.

- **Faithfulness**: **Too broad** as written due to omitted `ordinaryVaultAuthority` (non-Multisig and non-system/incinerator) preconditions (Finding **SPL-F2**); not provable from `AspisX2` alone because `Tokenkeg` is an external on-chain program.
- **Recommendation**: **NARROW** by adding `(root.pre sv.authority).copied_owner ≠ token` (preserved in `SplVaultShape` because `NoPool44` cannot sign for `sv.authority` to assign it to `token`, and Pool never assigns `sv.authority` to `token`) and `sv.authority ≠ system ∧ sv.authority ≠ incinerator` (in `SplVaultSpecValid`).

---

## 4. Non-Vacuity Audit (`E2ESplNonVacuity.lean`)

Audit of `nonvacuity_theoremA5_SPL_conditional` (`E2ESplNonVacuity.lean:832-962`) and `spl_rows_jointly_satisfiable_unconditional` (`:1345-1382`):
1. **Non-degeneracy of `nonvacuity_theoremA5_SPL_conditional`**: Verified non-degenerate on a genuine 7-round SPL lifecycle from genesis (`s0_devnetDeploy ks infra`), with `PreInitClean pool masterBytes deployState`, System-owned 0-byte initial vault, strictly positive support `0 < campaignMass (domV D d0 adv 7) H0 (fun H _ => H = H0)`, `AgaveExecutesPoolEntrypointRow` proved across all 7 rounds and all oracles `H`, and direct instantiation of `theoremA5_SPL` (`E2ESplNonVacuity.lean:1204-1212`).
2. **What is proved vs assumed inside `ValidSplWithdrawalExecutes`**:
   - **Proved** (not assumed): Round-4 `ASQ8` SPL withdrawal strictly debits `sv.vaultKey` (`0 < wp.amount.val`, via `value_unit_from_decimals_pos`, and `splVaultAmount (txWdr.1.after sv.vaultKey) < splVaultAmount (txUpload.1.after sv.vaultKey)`), preserves `SplVaultShape`, records `nWdr ∈ committedNullifiersForMaster`, and writes a 208-byte non-zero Pool-owned marker (`txWdr_leaves_occupied_208_marker_spl`, `devnetExecRunner_spl_wdr_commits_and_debits`); Round-5 derived 208-byte occupied-marker replay `cDbl` is rejected under all `H` and `solanaSpec` (`committed = false`, vault balance unchanged); Round-6 fresh-marker forgery `cForged` reaches the verifier CPI with `forgedProof55815` and is rejected (`committed = false`, vault balance unchanged).
   - **Assumed inside `ValidSplWithdrawalExecutes`** (concrete-history hypothesis at one oracle `H0`, zero completeness rows, zero universal quantifiers): trace existence for `cInit`, `cDep`, `cCkpt`, `cWdr`; `SplVaultShape token sv (step0.2 sv.vaultKey)` after `AS8I` (`:283`); `splVaultAmount (step0.2 sv.vaultKey) < splVaultAmount (step1.2 sv.vaultKey)` after `AS8D` (`:288`); `IsSplVaultWithdrawal` on `cWdr` (`:305`); and Round-5/Round-6 cell alignments (`:309-355`).
3. **Vacuous `execute` in `spl_rows_jointly_satisfiable_unconditional` (Finding SPL-F4(a))**: Line `1361` defines `execute := fun _ _ _ _ _ => .ok (.Err InvalidArgument)`, so the `execute ... = .ok (.Ok ...) → ...` implication in `SPL-R1` is satisfied vacuously. `AuditSplIndep.probe4_nonvacuous_spl_rows_joint_sat` demonstrates that `SPL-R1`..`SPL-R4` are genuinely jointly satisfiable with an `execute` that returns `.ok (.Ok (st a1.key, st a2.key))`.
4. **Missing B6-SPL conditional non-vacuity (Finding SPL-F4(b))**: Only `theoremA5_SPL` has a conditional non-vacuity theorem; `theoremB6_SPL_unified` and `theoremB6_SPL_inMemory` do not yet have an SPL analogue of `E2ETheoremB6ConditionalNonVacuity`.

---

## 5. Independent Clean Recompilation Receipts and `#print axioms` Audit

All six `E2ESpl` modules and `AuditSplIndep` were compiled singly (`-j1 -M7000 -DElab.async=false`) on the dedicated Linux x86_64 build host (`Lean 4.36.0-rc2`, commit `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`, binary SHA-256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`) from a verified **empty** object directory (`OBJ_PRE_COUNT = 0`), against strictly the pinned `0cc6729ce69` clean-replay objects, `1b85fbcc301` base objects, and pinned Aeneas/Lake dependencies (zero worker `e2e-spl` objects on `LEAN_PATH`), each inside `systemd-run --user --scope --quiet -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 -p TasksMax=256`.

### Compilation Receipts

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (12) | Clean `.olean` SHA-256 (12) |
|---|---:|---:|---:|---:|---|---|
| `E2ESplRows` | `0` | `5.35` | `5,713,140` | `0` | `0eae4c9f9668` | `ac69ffdd5dfc` |
| `E2ESplDispatchExhaustiveness` | `0` | `25.97` | `5,915,008` | `0` | `3b21f8b48fcf` | `bcf41da28781` |
| `E2ESplVaultCustody` | `0` | `15.60` | `5,909,960` | `0` | `7f43bcc59bed` | `cb03d80b628f` |
| `E2ESplTheoremA5` | `0` | `3.65` | `5,725,332` | `0` | `95f63caf470a` | `025eb4a410e1` |
| `E2ESplTheoremB6` | `0` | `6.91` | `6,943,728` | `0` | `055616f7a184` | `6c36357c1623` |
| `E2ESplNonVacuity` | `0` | `17.16` | `7,072,620` | `0` | `ca69c0112fbd` | `b55be4a72752` |
| `AuditSplIndep` | `0` | `5.39` | `6,974,808` | `0` | `3cc7f3b4e3fe` | `bbeb788b6bf1` |

### `#print axioms` and Per-Module Axiom Audit (`AuditSplIndep`)

| Target | Total | Lean core | `AspisShared` | `AspisX1` | `AspisX2` | `ProverAspis` | Forbidden / Unexpected |
|---|---:|---:|---:|---:|---:|---:|---:|
| `AspisE2E.Spl.theoremA5_SPL` | **`89`** | `3` | `6` | `27` | `53` | `0` | **`0`** |
| `AspisE2E.Spl.theoremB6_SPL_unified` | **`114`** | `3` | `6` | `27` | `53` | `25` | **`0`** |
| `AspisE2E.Spl.theoremB6_SPL_inMemory` | **`114`** | `3` | `6` | `27` | `53` | `25` | **`0`** |
| `AspisE2E.Spl.nonvacuity_theoremA5_SPL_conditional` | **`89`** | `3` | `6` | `27` | `53` | `0` | **`0`** |
| `AspisE2E.Spl.spl_rows_jointly_satisfiable_unconditional` | `10` | `3` | `2` | `0` | `5` | `0` | `0` |
| `AspisE2E.Spl.spl_nonterminal_preserves` | `62` | `3` | `6` | `0` | `53` | `0` | `0` |
| `AspisE2E.Spl.spl_debit_forces_terminal` | `62` | `3` | `6` | `0` | `53` | `0` | `0` |
| `AspisE2E.Spl.spl_settle_single_step` | `20` | `3` | `3` | `0` | `14` | `0` | `0` |
| `AspisE2E.Spl.spl_terminal_frames` / `spl_terminal_shape_and_debit` | `61` | `3` | `6` | `0` | `52` | `0` | `0` |
| `AspisE2E.Spl.spl_payout_binding_of_debit` | `28` | `3` | `4` | `12` | `9` | `0` | `0` |
| `AspisE2E.Spl.nonPoolSplTokenCustodyRow_of_rawRules16` | `64` | `3` | `6` | `0` | `55` | `0` | `0` |
| `AspisE2E.Spl.value_unit_from_decimals_pos` | `3` | `3` | `0` | `0` | `0` | `0` | `0` |

Transitive constant closure verification (`AuditSplIndep`):
- `theoremA5_SPL`: `15,404` constants, `0` forbidden hits (`ProverAllocAvailable`, `FwalletAllocAbort`, `rngCapAllocAbort`, `ValidWithdrawalExecutes`, `ValidSplWithdrawalExecutes`, `SameHashBytes`, `ClaimsBoxOK`, `Completeness*`), `HonestProverAllocSucceeds = false`, `PreprocessFeePayerOwnerRow = false`, `SPL-R1..R4 = (true, true, true, true)`.
- `theoremB6_SPL_unified`: `30,496` constants, `0` forbidden hits, `HonestProverAllocSucceeds = true`, `PreprocessFeePayerOwnerRow = false`, `SPL-R1..R4 = (true, true, true, true)`.
- `theoremB6_SPL_inMemory`: `30,521` constants, `0` forbidden hits, `HonestProverAllocSucceeds = true`, `PreprocessFeePayerOwnerRow = false`, `SPL-R1..R4 = (true, true, true, true)`.

---

## Required Actions Before Owner Adoption

1. **Repair SPL-F1 (`SPL-R2`)**: narrow `TokenCpiOwnerWriteRow` to System program CPIs (`ix.program_id = system`, `system ≠ token`, dropping the unused `v` conjunct) and prove from frozen `AspisX2` that every tag-18 and tag-12 CPI emitted by `AS8I`, `AS8C`, `AS8D`, and `prepare_terminal_marker_v1` has `ix.program_id = token`.
2. **Repair SPL-F2 (`SPL-R3(b)` and `SPL-R4`)**: add `(a sv.authority).copied_owner ≠ token` to `SplVaultShape` (preserved by all Pool and non-Pool paths because Pool never assigns `sv.authority` to `token`), add `sv.authority ≠ system ∧ sv.authority ≠ incinerator` to `SplVaultSpecValid`, and add `∀ a ∈ infos.val, a.key = sv.authority → a.is_signer = false` to `SPL-R3(b)` (discharged on root Pool calls via off-curve PDA signer provenance).
3. **Recommended non-blocking improvements (SPL-F3, SPL-F4)**: expose `asset_mint = sv.mint` and `mint.decimals = decimals` in `BoundSplPayoutWitness`, replace the vacuous `execute` in `spl_rows_jointly_satisfiable_unconditional` with the non-vacuous witness (`probe4_nonvacuous_spl_rows_joint_sat`), and add `nonvacuity_theoremB6_SPL_conditional`.
