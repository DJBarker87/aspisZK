# Round 16 — hybrid root amounts and per-committed-transaction accounting

18 November 2026, continuation of the 17 November lane. **The requested hybrid accounting is proved conditionally on the named source/runtime contracts and the retained G1/ordinary-authority domains.** Pool-root amount change is its computed planned-transfer D/W terms; a non-Pool root has only explicit nonnegative U credits and zero unmatched numeric debit; each committed transaction satisfies **A_post + W = A_pre + D + U**, with both A values observed from physical account bytes. No truncated Nat subtraction is used. This is not the full release/security target or a physical execution instance.

Merged `origin/future-version` first, at `23b27899c6a6d16a02ffb260de4344360086b19a`. Read `/Users/dominic/ZK/AGENTS.md`, the round-15 lead review, COMPLETE CONFIG and ROUND13; inspected the actual `committed_sequence13`, `Transactions13`, `CommittedTrace13`, every `Root13` constructor, and rounds 8/12's source/fold proofs. The requested Round 16 append to VAULT-CONS-20261117.md is the only existing-file lane edit. Lean sources, contracts facades and evidence are new files. No Rust, emission, library, model or adopted endpoint definition is changed.

## Principal statement and what its packages contain

All new theorem names are in `AspisRefine.Pool.VaultCons.Hybrid16`.

```lean
theorem per_committed_transaction16
    (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
    (distinct : token ≠ system) (ts : List ObservedTransaction13) (observations : Observations1)
    (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
    (evidence : List.Forall₂ (TransactionEvidence16 pool system token mint pda key initial) ts observations)
    (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
    (postInitialization : before key = initial) :
    (∀ t ∈ ts, TransactionResult13 token mint key initial t) ∧
    transactionBalances4 pool token key ts observations
```

`transactionBalances4` is the **unchanged round-4 definition**, not a replacement target: at each positional transaction it asserts equal root/receipt-list lengths, a `Balance4` at every root, a `Balance4` from that transaction's actual BEFORE to actual AFTER over the flattened root receipts, and the same property for the remaining transactions. `Balance4` existentially identifies **both physical `vaultAmount1` observations** before stating `b + W = a + D + U`. `totals_eq16` proves the new convenient sum notation equals `totals4` exactly. Amounts remain natural numbers with checked per-account u64 semantics from `RawEffect3`; accumulated flow totals need not be u64.

The first conjunct is taken directly from the accepted `committed_sequence13`, retaining custody/state/Freeze results. The amount proof additionally threads custody and liveness through the ordered root/transaction induction. Its initial invariant is supplied by `postInitialization` and `initial_live13`, not assumed at later raw predecessors. Empty root lists, empty transactions, the empty sequence, repeated instructions, duplicate keys and repeated use of the same vault are covered; no disjoint-account condition is introduced.

`TransactionEvidence16` is `List.Forall₂` over each transaction's actual observed root list and its receipt lists. `AmountEvidence16` has exactly two operational constructors:

* **Pool:** universally supplied `u,s,v,w`; full per-instruction SPL arithmetic specialized at those same unsigned/signed functions; existing-initialization and readonly primitive projections; unchanged `poolAmount12`, `poolForeign12`, `poolFrame12`, `SystemBuilders12`, `poolPubkeyEq`, account-meta and signed-copy-success rows; unsigned-copy-success; actual accounts, data and computed log; System identity and Pool/Token/System distinctness; named pending `EntryOwner`; `ComputedRoot16`; and `PoolDomain16` on the actual fold states. `ComputedRoot16.terminal` contains the actual successful `run` equation and the unchanged **ADOPTED RuntimeFaithful31** for those literal functions and that root. Its other-handler constructor contains the actual successful processor log, the actual nonterminal `SourceLog`, and unchanged **RuntimeFaithfulPool6**. Neither stores an endpoint amount, a safe raw child list or an invariant conclusion.
* **Non-Pool:** raw write/exec interpretations and the actual validator tree; unchanged `traceComplete6` on the observed root; unchanged `amountEffect3` on that SAME exec; unchanged `AmountDomain6`; current-program interpretation and its non-Token fact; and the recursive raw projections `RawRules16` on that SAME tree. Those projections are expanded below. No later custody, no PDA-signer absence, no account amount or nonnegative residual is supplied as evidence.

Root13 and these amount packages must describe the same physical occurrences. Their source equations/primitive interpretations are not chosen to fit an endpoint. The theorem is conditional on their physical interpretation, just as CONFIG is; it does not construct a validator/deployed-program instance.

## (A) Pool root: computed source fold and full arithmetic

`pool_root_accounting16` applies the adopted endpoint to the actual computed source log and proves

```lean
ledgerValue3 (root.post key) + debits16 pool token key (computedReceipts16 pool out) =
  ledgerValue3 (root.pre key) + deposits16 pool token key (computedReceipts16 pool out)
```

and `credits16 ... = 0`. `root_accounting16` then supplies the complete raw `Balance4` witnesses; the temporary `.getD 0` notation cannot turn a deleted account into the final statement's surviving zero account. `custody_amount16` derives length 165 from the initial parser, custody equality and a live byte, and proves `vaultAmount1 a = some (ledgerValue3 a)` at the physical endpoints.

`NoTransferSource16` strengthens the accepted source proofs: every preparation/creation helper used here issues only a System-built instruction or InitializeAccount3. Its statements retain returned errors. `PoolSource16` proves the actual successful AS8I, AS8C, AS8D and terminal combined logs have `GoodEntries16`: each Pool call is one of those helpers, or is an actually successful source-planned transfer; every verifier entry has source-derived readonly metas; WRITEs remain separate. The deposit settlement is the exact successful unsigned copy-two occurrence, and the terminal settlement is the exact successful signed copy-two occurrence or the source's absent-plan case. The planner equations come from emitted source. These shape/success facts are **proved**, not fields added to the final evidence.

`pool_fold_accounting16` advances the exact `effect u s v w` at each step. A non-Token call preserves data/owner through the existing foreign frame; InitializeAccount3 on the existing initialized vault rejects without a mutation; readonly verifier effects and source-excluded WRITEs are framed. Successful Token transfers use `call_rawEffect16`, which is literally the round-3 `amountEffect3` projection at the same successful unsigned/signed primitive interpretation. `allowed_op16` proves tag 12 yields a transfer and tag 18 is unchanged; `pool_ledger16` applies the prefix-corrected round-4 decoder accounting and proves U and unmatched debit zero. Thus each encoded planned transfer contributes its actual D/W amount, including self-transfers/zero values. The byte-only `poolAmount12` is used for custody/state, never substituted for amount arithmetic.

Every WRITE key exclusion is discharged by the accepted `every_write_ne_vault`, the actual handler `SourceLog`, the current entry owner derived from custody and initialization, and the unchanged named pending `EntryOwner`. No WRITE-vault-exclusion hypothesis remains on `pool_root_accounting16`. The generic fold's helper shape/exclusion premises are discharged there. No raw Pool CPI translation is needed for this endpoint route.

## (B) Non-Pool root: effective cuts, custody induction and U

`nonPool_accounting16` is the raw-tree induction. `nonPool_physical_amount16` exposes its physical statement:

```text
there exist a,b with vaultAmount1(pre key)=some a and vaultAmount1(post key)=some b,
b = a + credits16(pool,token,key,scopedReceipts16 token [] root),
0 ≤ credits16(...),
and every retained Token receipt has a decoded op with unmatchedDebit4 = 0.
```

U is the sum of the **decoded incoming external Transfer/TransferChecked and MintTo/MintToChecked credits**, including accepted suffix encodings from round 4. It is not defined from the final amount. No positive endpoint residual is postulated. The theorem also proves D=W=0 for these receipts. Zero unmatched numeric debit does not assert the stronger global raw-operation exclusion from round 6; zero/unchanged classes remain harmless numeric cases.

At a Pool node under the non-Pool root, the raw per-occurrence height observations and the **NAMED PENDING RuntimePoolNestedOutcome15** are applied to that very node's accounts and instruction bytes. Reused `nested_effective_identity15` proves its success flag false, effective post=pre, and suppression of its complete committed-effect receipt subtree. Its raw body may be arbitrary, including forwarded descendants; no empty-raw-child assumption is used. At a surviving foreign node the induction enters its actual child body and extends the complete ancestry. At a surviving Token node it counts the full instruction effect once using the same exec as `Raw6` and `amountEffect3`, rather than adding its inclusive delta to implementation-atom deltas.

The raw origin projection, round-13 (iii), says PDA signer privilege implies a Pool ancestor. This includes forwarded privilege. The cut means no retained path has a Pool ancestor, so the PDA signer is absent there. The raw Token authority projection, round-13 (i), then excludes every **positive encoded vault debit** on the clean ordinary-authority domain. The SPL custody projection classifies a Token endpoint as amount/state packing with a live state, or requires that same PDA privilege. Packing retains custody; the signer alternative is impossible. Foreign raw atoms preserve data under the adopted owner-only-data rule, and owner changes are separately excluded by **NAMED PENDING RuntimeOwnerChange8**. This derives custody at each retained successor rather than presupposing it.

`Raw6` still validates and retains the complete raw tree, including tentative failed bodies. `RawRules16` recurses only through successful foreign scopes consumed by this accounting fold; it imposes no ordinary-authority, custody or amount condition inside a discarded failed/Pool subtree or inside a summarized Token implementation. The original `occurrences6`/`receipts6` remain unchanged. The accounting receipts are the explicitly indexed **hybrid** lists: computed Pool primitive instructions, and scoped effective Token receipts below non-Pool roots. This result does not claim a positional equality between a Pool's raw children and its computed calls, or silently claim all-raw `receipts6` linkage. That stronger global raw exclusion/linkage remains out of scope.

## Named semantic projections, domains and justifications

Eight keyed `contracts/*16.lean` facades print their full definitions and axiom sets. As in CONFIG rounds 8/12, the Prop definitions live in top-level implementation modules inside **namespace AspisX2**, because the earlier read-only re-key `contracts` directories shadow missing children. No read-only overlay was modified. These are conditional projections of the existing named rows, **not new adoption requests**, and none states a root or transaction balance.

| Projection | Exact raw content / supporting row |
|---|---|
| `SPL_LEGACY_EXEC21.poolArithmetic16` | For each actual infos/seeds, `amountEffect3` on the unsigned/signed post-function gated by the actual successful `program.invoke` / `invoke_signed` result. This retains the SAME `u,s` as the endpoint. Existing full SPL semantics and RuntimeCpi callee/read-back semantics supply it. |
| `SPL_LEGACY_EXEC21.existingInit16` | On Initial11, custody-equal live predecessor, actual Token id and opcode 18, full owner/data unchanged for the selected already initialized account, including rejected-call rollback. This is the AlreadyInUse branch of full SPL semantics; it does not assert a fold invariant. |
| `RuntimeCpi.readonly16` | An effective primitive cannot mutate any key outside its instruction's writable set, including rejected calls. Source proves every verifier meta readonly. This is the adopted runtime writable-privilege/rollback frame. |
| `RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16` | Actual successful `invoke_copy_two_v1` implies the SAME underlying unsigned `program.invoke` succeeded. It is the unsigned counterpart of CONFIG round 8's accepted signedCopySuccess, in the same adopted account-write boundary class. |
| `SPL_LEGACY_EXEC21.rawCustody16` | Canonical/Initial11 domain, actual successful Token node, live/custody-equal selected input and ordinary-authority raw observation: packed amount/state with live successor, or PDA signer privilege. This is custodySplit11's full SPL mutation classification applied to the identical raw node; no per-predecessor equality is assumed. |
| `SPL_LEGACY_EXEC21.rawAuthority16` | On the same canonical clean **ordinary-authority**, Initialized/non-native domain, a decoded positive vault debit at a successful Token node implies PDA signer privilege. Arithmetic remains supplied independently by amountEffect3. |
| `RUNTIME_CUSTODY21.rawForeignWrite16` | **DATA ONLY:** for the current executing foreign program and a Token-owned raw atom input, copied data are unchanged. It supplies no owner equality. |
| `RUNTIME_CUSTODY21.rawOrigin16` | PDA in this actual callee's signer list implies Pool in its complete raw ancestor list, including forwarding. Canonical11 is the principal theorem's named domain. |

The adopted SPL text quoted verbatim in unchanged `AspisVaultFreezeGap10.lean:11–25` begins: **“its successful instructions have the SPL Token state-transition semantics”** and specifies **“For this non-multisig authority, validation requires the runtime signer privilege.”** It requires decoded deployed-image linkage and the canonical non-multisig, non-special-owner domain. Full semantics, not the strict-decrease sentence alone, supplies initialization rejection, packing and Close authorization. Source references remain the accepted Token reference `3d53b934b90d5b5d5716553fbcbf63aa20a07c70`: processor Transfer 227–341, MintTo 521–582, Burn 586–667, Close 671–709, authority validation 989–1024; InitializeAccount 83–171. Accepted CONFIG ROUND12-SOURCES also records AlreadyInUse before packing at 84–138, state packing 151–183 and optional payload packing 253–285.

The adopted runtime text at `FreezeGap10:27–47` states **“account data writes are permitted only to the account's owning program and through runtime writable privileges”**, preserves forwarded signer origins under the calling program id, and states that nested failed calls roll back to their entry states. RuntimeCpi's full adopted text is quoted verbatim in the unchanged `contracts/RuntimeCpi_poolTokenTransferChecked.lean` / `poolSystem.lean`; it includes the callee semantics and refreshed account read-back. The new unsigned wrapper clause is directly checked at Pool pin **25693841f3e**, `programs/aspis-pool/src/account_write.rs:77–109`: invoke Err is returned before either copy/borrow. These source checks support the projection wording, not a measurement of the deployed Token/runtime image.

**The raw owner clause is deliberately separate and pending.** At each retained foreign atom with an actual owner change, RawRules16 requires the existing `RuntimeOwnerChange8 current oldOwner writable oldData` for an observed writable Bool. This is exactly the old row's three necessary conditions (current program=old owner, writable=true, zeroed old data). At a Token-owned input and a foreign current program its first condition is contradictory, so the induction derives owner equality. The final audit corrected an earlier draft which bundled owner equality into the adopted data-only frame. That superseded draft's receipts are retained; it is not credited as the final pending-row discipline. No owner adoption is inferred from the data wording.

**Every domain/observation premise is retained explicitly:**

1. Initial11 is the accepted clean existing physical Token image: owner/Token constant, successful emitted parser, mint and PDA authority, no delegate/allowance/close authority/native reserve. Canonical11, System/Token and Pool/Token identities/distinctness are the named target domain. `postInitialization` identifies the physical starting image. No new amount-zero, account-distinctness, signer-absence or platform-width premise is added.
2. `PoolDomain16` repeats `NonNative3` at each Token primitive's **actual computed fold state**. `AmountDomain6` is the unchanged G1 domain at effective raw Token nodes. They assert owner, complete legacy size, Initialized byte and non-native tag; neither states any amount relation. **Frozen-input coverage remains out of scope.** CONFIG's wider Initialized/Frozen custody result is retained, not presented as discharging G1's narrower amount domain. No initial freeze-authority None is assumed.
3. `OrdinaryAuthority16` is the raw decoder observation for the already named non-multisig SPL domain: the authority PDA's actual copied account is not both Token-owned and length 355. This is the byte-level form of the ordinary-vault-authority observation retained by CONFIG; its physical decoder linkage must be supplied at the same raw node. It is **not derived from boundary-only Root13 events or silently inferred from the label “PDA”**. Canonical/non-special authority and deployed decoder linkage remain the full adopted row's instance obligations.
4. `RawRules16` bundles only those raw projections, the ordinary-domain observation, the explicit pending owner-change necessary condition and pending nested outcome/height observations. It derives neither arithmetic from a signer list nor a signer list from receipts. `Raw6`/traceComplete6, actual programs/infos/signers/current program, physical atom granularity and outcome/height linkage must be supplied from the identical validator execution. The principal packages contain no invariant or requested D/W/U equation.
5. CommittedTrace13/Transactions13, actual source success and root success, before/entry/after threading and the inherited raw preprocess13 row are unchanged. `preprocessing_amount16` derives amount equality from owner/data preprocessing plus Token≠System; it never assumes before=entry. Fees/nonce lamports are not claimed unchanged. Failure is not a committed successful root.
6. The SDK builder/equality/meta rows, account-write unrelated-key frame, old Pool byte/foreign projections and source equations listed in AmountEvidence16 are exactly the primitive input families already accepted by CONFIG. Helper `GoodEntries16`, WRITE exclusions, prefix custody/live, zero D/W/U and final numeric equations are proved and discharged at the source/root/transaction callers. Interpretation functions stay literally shared inside each corresponding endpoint/callee application.

**Pending status:** `RuntimePoolNestedOutcome15` is USED and still **NAMED PENDING** at nested Pool frames; its compiled round-15 satisfier/violator and source rejection are reused. `RuntimeOwnerChange8` is USED and still **NAMED PENDING** at retained raw owner-changing mutations. `EntryOwner` is USED and still **NAMED PENDING** in source WRITE exclusion/CONFIG. `RuntimeAtomic6` stays **NAMED PENDING**, inherited only by CONFIG's separate failed-transaction theorem; the new committed amount theorem does not use it. **RuntimeCpiExact13 is UNUSED**, neither imported nor assumed by the hybrid proof; its existing row remains a named unused pending historical record, with round-15's lead withdrawal request unchanged. No RuntimePoolNestedNoCpi14 row is installed.

## Theorem ledger

Every complete quantified statement, every new definition/constructor and all final axiom output are in [ROUND16-STATEMENTS](VAULT-CONS-ROUND16-STATEMENTS.md). This ledger distinguishes source, primitive and endpoint claims; inherited definitions are expanded in CONFIG ROUND13 and the earlier CONS records cited above.

| Theorem | File:line | Establishes / limit |
|---|---|---|
| `append_noTransfer16` | [AspisVaultNoTransferSource16.lean:17](../lean/refine/AspisVaultNoTransferSource16.lean#L17) | Local/source log classification as System or opcode 18, retaining errors; no account-effect conclusion. |
| `init_bytes_noTransfer16` | [AspisVaultNoTransferSource16.lean:32](../lean/refine/AspisVaultNoTransferSource16.lean#L32) | Local/source log classification as System or opcode 18, retaining errors; no account-effect conclusion. |
| `invoke_nt16` | [AspisVaultNoTransferSource16.lean:46](../lean/refine/AspisVaultNoTransferSource16.lean#L46) | Local/source log classification as System or opcode 18, retaining errors; no account-effect conclusion. |
| `invoke_signed_nt16` | [AspisVaultNoTransferSource16.lean:57](../lean/refine/AspisVaultNoTransferSource16.lean#L57) | Local/source log classification as System or opcode 18, retaining errors; no account-effect conclusion. |
| `invoke_copy_v1_nt16` | [AspisVaultNoTransferSource16.lean:68](../lean/refine/AspisVaultNoTransferSource16.lean#L68) | Local/source log classification as System or opcode 18, retaining errors; no account-effect conclusion. |
| `invoke_copy_two_v1_nt16` | [AspisVaultNoTransferSource16.lean:79](../lean/refine/AspisVaultNoTransferSource16.lean#L79) | Local/source log classification as System or opcode 18, retaining errors; no account-effect conclusion. |
| `invoke_signed_copy_v1_nt16` | [AspisVaultNoTransferSource16.lean:90](../lean/refine/AspisVaultNoTransferSource16.lean#L90) | Local/source log classification as System or opcode 18, retaining errors; no account-effect conclusion. |
| `invoke_signed_copy_owner_and_account_v1_nt16` | [AspisVaultNoTransferSource16.lean:101](../lean/refine/AspisVaultNoTransferSource16.lean#L101) | Local/source log classification as System or opcode 18, retaining errors; no account-effect conclusion. |
| `invoke_signed_copy_two_v1_nt16` | [AspisVaultNoTransferSource16.lean:112](../lean/refine/AspisVaultNoTransferSource16.lean#L112) | Local/source log classification as System or opcode 18, retaining errors; no account-effect conclusion. |
| `nt_create_pda` | [AspisVaultNoTransferSource16.lean:220](../lean/refine/AspisVaultNoTransferSource16.lean#L220) | Local/source log classification as System or opcode 18, retaining errors; no account-effect conclusion. |
| `nt_processor_create_or_allocate_pda_copy_owner_and_account_v1` | [AspisVaultNoTransferSource16.lean:238](../lean/refine/AspisVaultNoTransferSource16.lean#L238) | Local/source log classification as System or opcode 18, retaining errors; no account-effect conclusion. |
| `nt_processor_create_or_allocate_pda_copy_v1` | [AspisVaultNoTransferSource16.lean:254](../lean/refine/AspisVaultNoTransferSource16.lean#L254) | Local/source log classification as System or opcode 18, retaining errors; no account-effect conclusion. |
| `nt_processor_create_or_allocate_with_seed_copy_with_rent_v1` | [AspisVaultNoTransferSource16.lean:270](../lean/refine/AspisVaultNoTransferSource16.lean#L270) | Local/source log classification as System or opcode 18, retaining errors; no account-effect conclusion. |
| `nt_processor_initialize_vault_account` | [AspisVaultNoTransferSource16.lean:287](../lean/refine/AspisVaultNoTransferSource16.lean#L287) | Local/source log classification as System or opcode 18, retaining errors; no account-effect conclusion. |
| `nt_pair_forest_create_initialize_lane_if_needed_v1` | [AspisVaultNoTransferSource16.lean:302](../lean/refine/AspisVaultNoTransferSource16.lean#L302) | Local/source log classification as System or opcode 18, retaining errors; no account-effect conclusion. |
| `nt_pair_forest_create_initialize_accounts_v1` | [AspisVaultNoTransferSource16.lean:318](../lean/refine/AspisVaultNoTransferSource16.lean#L318) | Local/source log classification as System or opcode 18, retaining errors; no account-effect conclusion. |
| `nt_pair_forest_create_checkpoint_account_if_needed_v1` | [AspisVaultNoTransferSource16.lean:334](../lean/refine/AspisVaultNoTransferSource16.lean#L334) | Local/source log classification as System or opcode 18, retaining errors; no account-effect conclusion. |
| `nt_pair_forest_prepare_deposit_writable_page_v1` | [AspisVaultNoTransferSource16.lean:350](../lean/refine/AspisVaultNoTransferSource16.lean#L350) | Local/source log classification as System or opcode 18, retaining errors; no account-effect conclusion. |
| `nt_processor_create_pair_forest_nullifier_marker_if_needed_v1` | [AspisVaultNoTransferSource16.lean:365](../lean/refine/AspisVaultNoTransferSource16.lean#L365) | Local/source log classification as System or opcode 18, retaining errors; no account-effect conclusion. |
| `nt_pair_forest_prepare_terminal_marker_v1` | [AspisVaultNoTransferSource16.lean:381](../lean/refine/AspisVaultNoTransferSource16.lean#L381) | Local/source log classification as System or opcode 18, retaining errors; no account-effect conclusion. |
| `unsigned_ledger16` | [AspisVaultNonPoolAccounting16.lean:128](../lean/refine/AspisVaultNonPoolAccounting16.lean#L128) | One decoded unsigned Token effect with derived zero debit gives U-only numeric accounting; local helper. |
| `nonPool_accounting16` | [AspisVaultNonPoolAccounting16.lean:148](../lean/refine/AspisVaultNonPoolAccounting16.lean#L148) | Conditional full scoped raw-tree custody/live and U-only amount induction; pending owner/outcome and named domains retained. |
| `noTransfer_contribution16` | [AspisVaultPoolAccounting16.lean:37](../lean/refine/AspisVaultPoolAccounting16.lean#L37) | System/InitializeAccount3 source instructions have zero D/W/U; pure decoder accounting. |
| `data_ledger16` | [AspisVaultPoolAccounting16.lean:50](../lean/refine/AspisVaultPoolAccounting16.lean#L50) | Owner/data equality projects to numeric amount equality; local observation lemma. |
| `pool_fold_accounting16` | [AspisVaultPoolAccounting16.lean:58](../lean/refine/AspisVaultPoolAccounting16.lean#L58) | Conditional ordered primitive-fold amount equation plus custody/live; source shape and WRITE exclusion discharged at root. |
| `call_rawEffect16` | [AspisVaultPoolArithmetic16.lean:60](../lean/refine/AspisVaultPoolArithmetic16.lean#L60) | Primitive amountEffect3 on the same successful unsigned/signed fold interpretation; not a whole-root theorem. |
| `allowed_op16` | [AspisVaultPoolArithmetic16.lean:106](../lean/refine/AspisVaultPoolArithmetic16.lean#L106) | Pure decoder tag classification: transfer or unchanged; no execution assumption. |
| `pool_ledger16` | [AspisVaultPoolArithmetic16.lean:126](../lean/refine/AspisVaultPoolArithmetic16.lean#L126) | One allowed Pool-ancestry Token effect gives D/W and zero U/unmatched debit; primitive arithmetic. |
| `noTransfer_step16` | [AspisVaultPoolArithmetic16.lean:145](../lean/refine/AspisVaultPoolArithmetic16.lean#L145) | One source helper preserves actual data/owner under adopted primitive semantics; not a preservation callback. |
| `good_append16` | [AspisVaultPoolSource16.lean:28](../lean/refine/AspisVaultPoolSource16.lean#L28) | Local/emitted source shape and actual settlement success / readonly verifier metadata; no amount-effect conclusion. |
| `good_pool16` | [AspisVaultPoolSource16.lean:32](../lean/refine/AspisVaultPoolSource16.lean#L32) | Local/emitted source shape and actual settlement success / readonly verifier metadata; no amount-effect conclusion. |
| `root_shape16` | [AspisVaultPoolSource16.lean:51](../lean/refine/AspisVaultPoolSource16.lean#L51) | Local/emitted source shape and actual settlement success / readonly verifier metadata; no amount-effect conclusion. |
| `initialize_writes_shape16` | [AspisVaultPoolSource16.lean:58](../lean/refine/AspisVaultPoolSource16.lean#L58) | Local/emitted source shape and actual settlement success / readonly verifier metadata; no amount-effect conclusion. |
| `checkpoint_writes_shape16` | [AspisVaultPoolSource16.lean:66](../lean/refine/AspisVaultPoolSource16.lean#L66) | Local/emitted source shape and actual settlement success / readonly verifier metadata; no amount-effect conclusion. |
| `deposit_writes_shape16` | [AspisVaultPoolSource16.lean:74](../lean/refine/AspisVaultPoolSource16.lean#L74) | Local/emitted source shape and actual settlement success / readonly verifier metadata; no amount-effect conclusion. |
| `initialize_shape16` | [AspisVaultPoolSource16.lean:88](../lean/refine/AspisVaultPoolSource16.lean#L88) | Local/emitted source shape and actual settlement success / readonly verifier metadata; no amount-effect conclusion. |
| `checkpoint_shape16` | [AspisVaultPoolSource16.lean:111](../lean/refine/AspisVaultPoolSource16.lean#L111) | Local/emitted source shape and actual settlement success / readonly verifier metadata; no amount-effect conclusion. |
| `unsigned_copy_shape16` | [AspisVaultPoolSource16.lean:134](../lean/refine/AspisVaultPoolSource16.lean#L134) | Local/emitted source shape and actual settlement success / readonly verifier metadata; no amount-effect conclusion. |
| `deposit_settlement_shape16` | [AspisVaultPoolSource16.lean:153](../lean/refine/AspisVaultPoolSource16.lean#L153) | Local/emitted source shape and actual settlement success / readonly verifier metadata; no amount-effect conclusion. |
| `deposit_shape16` | [AspisVaultPoolSource16.lean:170](../lean/refine/AspisVaultPoolSource16.lean#L170) | Local/emitted source shape and actual settlement success / readonly verifier metadata; no amount-effect conclusion. |
| `terminal_shape16` | [AspisVaultPoolSource16.lean:197](../lean/refine/AspisVaultPoolSource16.lean#L197) | Local/emitted source shape and actual settlement success / readonly verifier metadata; no amount-effect conclusion. |
| `computed_source16` | [AspisVaultRootAccounting16.lean:28](../lean/refine/AspisVaultRootAccounting16.lean#L28) | Actual source-log classification and unchanged adopted endpoint application; no amount relation assumed. |
| `pool_root_accounting16` | [AspisVaultRootAccounting16.lean:57](../lean/refine/AspisVaultRootAccounting16.lean#L57) | (A), successful Pool root D/W equation and U=0 from actual computed log and adopted endpoint. |
| `custody_amount16` | [AspisVaultTransactionAccounting16.lean:50](../lean/refine/AspisVaultTransactionAccounting16.lean#L50) | Live custody-equal physical image has legacy size and a genuine Some amount; no deleted-default endpoint. |
| `nonPool_physical_amount16` | [AspisVaultTransactionAccounting16.lean:66](../lean/refine/AspisVaultTransactionAccounting16.lean#L66) | (B), both physical amount observations, b=a+explicit U, U≥0 and zero unmatched numeric debit. |
| `totals_eq16` | [AspisVaultTransactionAccounting16.lean:90](../lean/refine/AspisVaultTransactionAccounting16.lean#L90) | New sum notation equals unchanged totals4; no specification replacement. |
| `zero_dw16` | [AspisVaultTransactionAccounting16.lean:105](../lean/refine/AspisVaultTransactionAccounting16.lean#L105) | Pointwise zero D/W implies zero sums; local list arithmetic. |
| `root_accounting16` | [AspisVaultTransactionAccounting16.lean:124](../lean/refine/AspisVaultTransactionAccounting16.lean#L124) | Physical Balance4 for either hybrid root case, with custody/live inherited/derived from CONFIG. |
| `balance_equation16` | [AspisVaultTransactionAccounting16.lean:154](../lean/refine/AspisVaultTransactionAccounting16.lean#L154) | Projects unchanged Balance4 witnesses to the equivalent sum equation; local arithmetic. |
| `roots_accounting16` | [AspisVaultTransactionAccounting16.lean:163](../lean/refine/AspisVaultTransactionAccounting16.lean#L163) | Ordered root/receipt induction, physical root balances and summed root equation; no disjointness. |
| `preprocessing_amount16` | [AspisVaultTransactionAccounting16.lean:199](../lean/refine/AspisVaultTransactionAccounting16.lean#L199) | Raw preprocess13 implies amount equality for Token≠System; no before=entry premise. |
| `committed_transaction16` | [AspisVaultTransactionAccounting16.lean:209](../lean/refine/AspisVaultTransactionAccounting16.lean#L209) | Per-committed-transaction physical Balance4 and each root balance, from a derived initial custody/live input. |
| `accounting_transactions16` | [AspisVaultTransactionAccounting16.lean:237](../lean/refine/AspisVaultTransactionAccounting16.lean#L237) | Supplies positional transactionBalances4 along CONFIG-threaded transactions; intermediate initial invariant. |
| `per_committed_transaction16` | [AspisVaultTransactionAccounting16.lean:260](../lean/refine/AspisVaultTransactionAccounting16.lean#L260) | Principal conditional source/runtime result from post-initialization: CONFIG results and every transaction/root Balance4; no full security or deployment claim. |

## Validation and exact receipts

[ROUND16-COMPILES](VAULT-CONS-ROUND16-COMPILES.json) retains **all 44 attempts**: exact target/command, source snapshot revision and SHA256, expanded LEAN_PATH, exit, wall time, peak RSS, swap, admission/cgroup evidence and complete stdout/stderr. 15 final sources are clean in X21. [ROUND16-AXIOMS](VAULT-CONS-ROUND16-AXIOMS.json) retains 62 final theorem/definition audits with mappings to **72 pinned external declarations**. Only propext, Classical.choice, Quot.sound and those pinned emitted externals occur; no forbidden/unmapped final axiom occurs. Failed elaborations/partial audits remain failure evidence only.

| Final attempt under W/receipts | Exit | Wall | Peak RSS KiB | Swaps |
|---|---:|---:|---:|---:|
| VAULT-CONS-r16-source-03 | 0 | 0:09.98 | 4971184 | 0 |
| VAULT-CONS-r16-nonpool-05 | 0 | 0:02.08 | 4735792 | 0 |
| VAULT-CONS-r16-fold-05 | 0 | 0:02.35 | 4733888 | 0 |
| VAULT-CONS-r16-arithmetic-04 | 0 | 0:02.34 | 4726372 | 0 |
| VAULT-CONS-r16-shapes-06 | 0 | 0:16.91 | 4876676 | 0 |
| VAULT-CONS-r16-root-03 | 0 | 0:01.82 | 4716132 | 0 |
| VAULT-CONS-r16-transactions-03 | 0 | 0:02.09 | 4732844 | 0 |
| VAULT-CONS-r16-facade-RUNTIME_CUSTODY21_rawForeignWrite16-02 | 0 | 0:01.67 | 4696344 | 0 |
| VAULT-CONS-r16-facade-RUNTIME_CUSTODY21_rawOrigin16-02 | 0 | 0:01.69 | 4695940 | 0 |
| VAULT-CONS-r16-facade-RuntimeCpi_S2TrustedSdkBorrow_unsignedCopySuccess16-01 | 0 | 0:01.71 | 4694920 | 0 |
| VAULT-CONS-r16-facade-RuntimeCpi_readonly16-02 | 0 | 0:01.65 | 4698376 | 0 |
| VAULT-CONS-r16-facade-SPL_LEGACY_EXEC21_existingInit16-02 | 0 | 0:01.67 | 4698308 | 0 |
| VAULT-CONS-r16-facade-SPL_LEGACY_EXEC21_poolArithmetic16-02 | 0 | 0:01.74 | 4698444 | 0 |
| VAULT-CONS-r16-facade-SPL_LEGACY_EXEC21_rawAuthority16-02 | 0 | 0:01.69 | 4698732 | 0 |
| VAULT-CONS-r16-facade-SPL_LEGACY_EXEC21_rawCustody16-02 | 0 | 0:01.67 | 4696496 | 0 |

Failure summary: nonpool-01 exposed the read-only contracts-namespace shadow; -02 had small symbolic tuple/observation goals. source-01 needed the explicit Vec/slice observation; arithmetic-01 needed exact infos/seeds for each invoke form. shapes-01..05 refined inversion of the unsigned copy record, product/result splitting and error propagation. fold-01..02 needed explicit symbolic fold/data projection reduction. Final nonpool-05 separates the pending owner-change rule from adopted data-only semantics; dependent arithmetic/fold/root/transaction modules and their affected facades were recompiled after that source/dependency change. No job was memory-killed, no cap raised and no swap used. No unchanged full regression, runtime/adversarial gate, cold dependency build or package-wide replay was run.

Every launch checked `W/p0/HOLD` absent immediately before its own `FV_CAP_G=8 bash W/fv_slot.sh` call; lane scopes were serialized. Each compile used `lean -j1 -M7000 -DElab.async=false`, MemoryHigh=6 GiB, MemoryMax=8 GiB and MemorySwapMax=0. Exact X21 path:

```text
W/state-rekey/objs-x21 : W/p0/rekey/objs-x21 : W/p0/vault/objs-x21 : W/p0/vcons/objs-x21 : $(cat W/x21env/env/lean_path_joint.txt)
```

The first three overlays stayed read-only and before ours; our fresh overlay precedes x21env/joint/out. The previous lane overlay was retained as `quarantine/objs-x21-before-r16-23b27899c6a`; individual accepted artifacts were referenced by resolved symlinks, never by copying an object tree. An initial fingerprint audit found one omitted historical nested facade reference; that exact immutable reference was restored from quarantine, after which every inherited fingerprint matched. This was an overlay inventory correction, not a missing source proof or a gate rerun. Sources were uploaded/staged and renamed. The final compile script stages each new object before renaming it and retains replaced objects in quarantine. Lane footprint: 42474865 bytes, below 3 GB. `x20/aeneas-objs` on the sealed X21 path is its library root, not a retired Pool overlay.

[ROUND16-REUSE](VAULT-CONS-ROUND16-REUSE.json) freshly checks all **1,390 inherited source/object fingerprints**, all matching, plus the prior round-15 sources/resolved objects and all new source/object pairs. It cites the accepted round-15 and CONFIG ROUND13 compile records. The sealed path hash is `f622813c50e1b0cbf0055854cd0ef93a2f3619084e0254638e54e0672a905a5d`. Pool emission **4d5140e0925**, pin **25693841f3e**, raw Pool Funs `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc`, Types `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`, and the unchanged verifier source hashes all match accepted evidence. This is focused X21 validation with fingerprinted accepted-cache reuse, not a coherent full frozen-release replay.

Landing review: [ROUND16-LANDING](VAULT-CONS-ROUND16-LANDING.txt), `python3 -I /Users/dominic/aspis-lead-infra/review_landing.py HEAD origin/future-version`. Pool-dependent credit uses the exact-source X21 receipts above. The review checks landing/evidence consistency, not a physical runtime instance or establishment of the security target. Reviewed source/evidence commit `0203d949104`: **15/15 clean exact-source X21 entries**, no missing X21 source/hash evidence, no unsound constructs, no raised limits, no changes outside the permitted directories, and only the requested master-record append as a non-addition. The printed older bind/X20 counters are retired diagnostics; Pool-dependent credit is the explicit X21 result. The subsequent landing-receipt commit changes documentation only.

## Scope, remaining obligations and handoff

**Out of scope: custody exclusion of unmatched debits (round 6); Frozen-input coverage; composition; the composed conservation proof; the deployment observation; NULLIFIER and double-spend.** The requested per-transaction amount composition is proved here; the broader listed composition/security theorem is not claimed. In particular, the existing all-raw receipt exclusion/Pool child linkage target is not silently replaced by these explicitly hybrid receipts.

Established: conditional (A) Pool computed-log D/W accounting, (B) full effective non-Pool U-only physical amount accounting with zero unmatched numeric debit, and the per-committed-transaction physical equation in the accepted finite CONFIG sequence domain. Retained: all named adopted primitive/source/trace contracts, ordinary-authority/G1 domains, physical instance obligations, pending EntryOwner, USED pending RuntimeOwnerChange8 and RuntimePoolNestedOutcome15; RuntimeAtomic6 stays pending in the separate inherited failure case. RuntimeCpiExact13 remains unused. Validation: 15 final exact-source X21 modules, 62 final audits, all attempts preserved, 1,390 accepted artifacts freshly fingerprinted; no unchanged gates. Remaining blocker: instantiation/discharge of those pending/runtime/deployment/decoder observations and the explicitly out-of-scope coverage/composition targets. Next concrete deliverable: lead review of the named raw projections and physical instance obligations; no further D/W/U equality is postulated to obtain this result. No key, wallet, account or deployment operation was performed.

Status: target not yet established.
