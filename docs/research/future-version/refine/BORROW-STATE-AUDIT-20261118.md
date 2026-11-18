# Stateless external / physical-state instantiation audit

18 November 2026. Records-only source audit; no source edits, merge, commit, build, replay, runtime test, or new proof. Read /Users/dominic/ZK/AGENTS.md and the worktree AGENTS.md. The only created artifact is this report.

## Verdict and scope

The reported borrow defect is confirmed. A global success-only equation for a pure opaque operation cannot be used as a fresh physical snapshot at each root. Multiple instances freeze the data projection of **every successfully borrowed handle**, including handles absent from all but the first root. Distinct handles or disjoint later account lists do not avoid a universal quantifier.

“VACUOUS” below means: the premise conjunction has no model **for the specified changing physical execution**, not that the Lean theorem is false, that all abstract instances are inconsistent, or that every nonempty sequence is excluded. Empty, one-row, and unchanged-readable-data cases can survive. Distinct state variables alone do not prove different data. SAFE means safe from this particular temporal-instantiation defect; it is not release or whole-premise satisfiability credit.

All short Lean paths in this report are relative to
`docs/research/future-version/lean/refine/` in
`/Users/dominic/ZK/.worktrees/future-version`.
A citation is `REF:path:line`; resolve with
`git show REF:docs/research/future-version/lean/refine/path | nl -ba`.
Evidence outside that directory has its full repository-relative path.

Audited immutable snapshots:

| Label | Requested ref | Resolved revision |
|---|---|---|
| F | future-version / final observed HEAD | dc85553c353267896cb8630a8e10c6ae66ac11c7 |
| VC | aspis/vault-config-20261117 | bcee7b778b3a88aad8c031c27ab5b0dcfa59c861 |
| VN | aspis/vault-cons-20261117 | 688ebaf2bf9edcdacd7798d2344836be0f7d0fcc |
| SR | aspis/state-raw-20261118 | fad9ed0f563f7b74d45809e8d14cae1fc84b7e65 |
| P | aspis/p1-acc-20261116 | 0a89a725537e2ad8ac35047ea2eaf6b677a1edc2 |
| R15 | explicitly requested round-15 pin | 37347c71f1b |

F began at 70b5e81f0395e1028b8f4e02a577d7d7899b8d56 and advanced concurrently to the records-only commit shown above. The entire requested Lean subtree is identical between those revisions (git diff is empty), so the F source index applies to both. This audit made no commit or merge.

SR has a later lead-review record commit than the supplied R15 pin. `git diff 37347c71f1b SR -- docs/research/future-version/lean/refine` is empty. The obstruction file is present on SR/R15, absent on F; it must not be attributed to F.

## 1. Contract inventory and mathematical effect

### The four state-observation forms requiring attention

These definitions have the same relevant formulas across the five branch snapshots.

| ID | Contract and file:line | Quantifiers / physical projection | Verdict |
|---|---|---|---|
| B | `AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes`, `contracts/S2TrustedSdkBorrow_poolTryBorrowDataBytes.lean:13`, universal clause :15–18 | All a, guards, releases, bytes; successful pure `try_borrow_data a` and `deref guard` imply `bytes = data a.key`. Consumers choose data = before/root.pre copied_data.deref. | One physical snapshot: SAFE. Two different readable-data snapshots: VACUOUS. No membership or occurrence guard. |
| C2 | `AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoData`, `contracts/RuntimeCpi_S2TrustedSdkBorrow_copyTwoData.lean:20` | All instruction/infos/seeds/indices/copied values/selected accounts; fixed executeAndCopy result fixes both selected postData bytes (:22–27). postData has no predecessor-state argument (:16–18). | One postData interpretation: SAFE for this defect. Multiple physical instantiations of the same execute require equality of those post-data projections. |
| C1 | `AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState`, `contracts/RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyOne.lean:21` | All instruction/infos/seeds/index/copy/account/**before** (:23–26); execute has no before argument (:11–13). `post ... before account.key = copy`. | The row **itself** installs the same full AccountCopy result at every before. VACUOUS whenever the same successful selected call must have different physical post-copy values across those instantiations. Covers owner, lamports and data, not bytes alone. |
| CO | `AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6`, `contracts/RuntimeCpi_S2TrustedSdkBorrow_ownerCopy6.lean:11` | All ix/infos/seeds/owner-index/copy-index/owner/copy/account/**before** (:13–17); pure invoke_signed_copy_owner_and_account_v1 result fixes full post copy at every before. | Same all-before full-copy restriction as C1. The returned owner-index value is not separately linked here; the copied account's owner, lamports and data are linked by full-copy equality. |

C1 and CO are broader interface restrictions, not additional proofs that *any* differing entry state causes contradiction: the compared **post** images must differ for the same successful call arguments. Different arguments can have different pure outputs. A call that overwrites an account with a constant image need not violate C1. B, in contrast, compares root-entry data and does not require reuse of call arguments across roots.

Concrete external signature evidence, F:
`evidence/aspis-extraction-20261112/x21-install/host-record/joint/src/AspisX2/FunsExternal.lean:255`
defines try_borrow_data as AccountInfo → Result(...), without state or occurrence;
the same file :541 and :549 declares the one-copy and owner/account-copy boundaries.
`.../AspisX2/Types.lean:1157` carries key, lamports cell, data cell, owner and flags in AccountInfo.
C1's boundary equates execute with that opaque helper at
`contracts/RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyOne.lean:15–19`;
C2's analogous boundary is
`contracts/RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyTwo.lean:18–23`.
An arbitrary execute parameter is not automatically a concrete source call until that boundary is supplied.

### Owner, cell, key and frame clauses: why they are different

| Contract / definition | Evidence (F, with inherited copies on the branches where present) | Classification and reason |
|---|---|---|
| Adopted EntryOwner | `contracts/EntryOwner.lean:17–20`; same X21 definition `EntryOwnerX21.lean:17–20` | SAFE: only accounts selected from **this** accounts slice, and their carried a.owner equals **this** root.pre owner. No global accessor-result-to-every-state equation. Different entry AccountInfos may carry different owners. Reusing the exact same immutable a at two entries does require its owner unchanged; that is an explicit representational constraint, not universal contamination by unrelated handles. |
| Primitive3.EntryOwner | `AspisVaultPrimitive3.lean:13–17` | Same occurrence/slice-scoped owner formula; SAFE on correctly reconstructed handles. |
| Fold8.EntryOwner8 | `AspisStatePayerBoundary8.lean:15–18` | Same slice-scoped owner equality with explicit state; SAFE. |
| S2 tryBorrowData | `contracts/S2TrustedSdkBorrow_tryBorrowData.lean:14–20` | Relates successful guard's refBytes to **a.data** via cellBytes, with entryDomain guard. No PhysicalAccountState/root/before parameter. SAFE as a carried-cell contract; does not supply EntryData. A globally fixed cellBytes must not later be silently reinterpreted at several times. |
| S2 refDeref | `contracts/S2TrustedSdkBorrow_refDeref.lean:12–14` | Pure guard interpretation; no physical-state binding. SAFE. |
| S2 entry domain and clone | `contracts/S2TrustedSdkBorrow_entryDomain.lean:14–17`; `contracts/S2TrustedSdkBorrow_poolAccountInfoClone.lean:11–16` | Success-domain existence / carried-field and sharing preservation, no state-to-key contents equation. SAFE. |
| SDK key equality / bytes | `contracts/SdkTypeModels_poolPubkeyEq.lean:10–11`; `contracts/SdkTypeModels_poolPubkeyBytes.lean:9–13` | Properties of the key value itself, no physical-state parameter. SAFE. No independent universal physical-state lamports-read or key-read contract was found in the requested directories. Full lamports observation occurs in C1/CO. |
| Copy/write/CPI frames | `contracts/RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyOne.lean:28–33`; `...ownerCopy6.lean:19–24`; `...unsignedCopyFrame6.lean:9–16`; `contracts/RuntimeCpi_poolFrame.lean:20`; `...poolInvokeFrame.lean:13`; `...poolInvokeUnsignedFrame.lean:9`; `...poolInvokeSignedFrame.lean:9` | SAFE from fixed-result freezing: post takes before and preserves only unwritable keys. These clauses do not equate a fixed read result to a varying before value. |
| Write boundary | `contracts/AccountWriteBoundary_poolWriteData.lean:16–28`; `AspisVaultPoolEffects12.lean:45` (poolFrame12) | State-indexed update with explicit before; bytes update the target, other keys are framed. SAFE from this defect. |
| System / token effects | `contracts/RuntimeCpi_poolSystem.lean:69–80`; `contracts/RuntimeCpi_poolTokenTransferChecked.lean:77`; `AspisVaultPoolEffects12.lean:23,36`; `AspisVaultPoolArithmetic16.lean:30,37,45` | State-indexed transition/footprint/arithmetic clauses, not fixed external read results equated to arbitrary state fields. SAFE from the audited equality defect; their independent feasibility conditions still require validation. |
| Local funding owner | `AspisStateSystemFundingGap10.lean:25–32` | Actual CallRecord + its predecessor; payer is derived from instruction provenance. SAFE when linked to its actual occurrence. The comment :8–13 expressly disclaims universalizing the pure emitted success over arbitrary states. |
| Raw owner / custody / preprocessing | `contracts/RuntimeOwnerChange8.lean:28`; `contracts/SPL_LEGACY_EXEC21_ownerChange8.lean:23,34`; `AspisVaultAmountEffect3.lean:132`; `AspisVaultCustodyProjections11.lean:12,27`; `AspisVaultNonPoolAccounting16.lean:47,61,75,82`; `AspisVaultTransactionSequence13.lean:16` | Explicit raw states, events, authority or per-key transition relations, not a timeless opaque accessor's output. SAFE from B/C freezing. |
| Runtime endpoint/outcome/atomicity | `contracts/RuntimeFaithful31.lean:52,68`; `AspisStateRuntime6.lean:28,41`; `AspisStateRawPoolOutcome4.lean:19`; `AspisVaultTraceComplete6.lean:44` | Explicit root/log/transaction relations. They do not reconstruct entry cell bytes, and cannot restrict B's universal handle quantifier retroactively. |

The inventory distinguishes physical state observations from runtime transition relations. Counting every formula mentioning “before” as the same defect would incorrectly condemn ordinary state threading.

## 2. Exact freezing argument and round-15 evidence

Let B(b) and B(c) be the byte-row instances. For any fixed successful pure read
`try_borrow_data a = ok (Ok guard,release)` and `deref guard = ok bytes`,
B(b) gives bytes = b[a.key].data and B(c) gives bytes = c[a.key].data.
Transitivity forces their equality. Only one successful read is needed, at any handle; the later root need not read it.

F:`AspisPoolBorrowSnapshotScope.lean:10–21` already proves this as
`borrow_snapshots_agree`. It is SAFE as a diagnostic equality theorem; using its premise pair for a changed readable key is VACUOUS.

R15/SR:`AspisStateRawBorrowObstruction15.lean:18` projects B from RootRows11;
:31 proves `borrow_rows_freeze15`; :52, :66, :79 and :112 extract the successful
AS8D lane read from the actual emitted decode/load/dispatch and outcome.
:129 proves `changed_read_excludes_rows15`;
:143 `deposit_change_excludes_root_rows15`;
:165 separates counter bytes;
:176 `lane_0_to_1_stop15` excludes the exact two RootRows11 instances for a
768-byte lane whose low counter byte at offset 88 changes 0→1.
These are SAFE diagnostic/negative results: they prove the obstruction, not a positive state-sequence guarantee.

R15:`docs/research/future-version/refine/STATE-RAW-ROUND15-RECORD.md:14`
identifies no_double_spend_solvency13 and the per-root borrow field.
Its “Exact checked scope versus source audit” section distinguishes the symbolic
image obstruction from construction of a complete real three-call execution.
This audit reuses that recorded result; it does not claim a fresh Lean replay.

For C2, `AspisPoolPhysicalSettlement.lean:9–11` defines
physicalPostData post before = the data projection of post(...,before).
Two C2 instances for the same execute imply equality of post(...,b) and
post(...,c) **at each successfully copied selected account**. C1/CO give
the corresponding full-copy equality by universally quantifying before internally.
This is a narrower key/call domain than B's all-AccountInfo domain.

## 3. Theorem impact, including hidden premise packages

The exhaustive consumer appendix below records theorem declaration locations and branch presence. This section explains the multi-state classes and prevents single-state results from being mistaken for sequence closure.

### STATE-RAW: explicit pairs and sequences

F/SR:`AspisStateRawSequence11.lean:21–68` defines PoolRows11; :55 existentially
stores B(before), while :43 and :46 store CO/C1.
RootRows11 (:72–76) selects PoolRows11 for **every successful Pool root**.
F/SR:`AspisStateRawFinal12.lean:17–24` defines Primitives12 with B(before).
F/SR:`AspisStateRawDesign1.lean:79–88` defines Domain1 with the CONFIG
CommittedTrace13 source condition, in addition to the other operational evidence.

Explicit two-borrow or two-root hypotheses (all F/SR):

| Theorem | Evidence | Classification |
|---|---|---|
| public_scope_master9 | `AspisStateRawAuthenticated9.lean:39`, borrow₁/₂ :43–44 | VACUOUS-B on changed readable data between before₁/before₂. |
| equal_authenticated_withdrawals9 | same file :67, borrow₁/₂ :80–81 | VACUOUS-B under the same condition. Equal selected master keys do not establish unchanged data at **every** globally readable key. |
| equal_withdrawals9 | `AspisStateRawWithdrawal9.lean:65`, borrow₁/₂ :78–79 | VACUOUS-B under that condition. |
| equal_spends13 | `AspisStateRawSpendSelection13.lean:45`, borrow₁/₂ :58–59 | VACUOUS-B under that condition. |
| equal_marker12 | `AspisStateRawFinal12.lean:148–150` | Two RootRows11 instances; successful withdrawals select B at both pre-states. VACUOUS-B under that condition. |
| equal_marker13 | `AspisStateRawSpendFinal13.lean:100–104` | Same with Spend1; VACUOUS-B under that condition. |

The following theorem families quantify RootRows11 over multiple roots and are
VACUOUS-B for a sequence containing two successful Pool entries separated by a
change to any successfully readable key:

- `AspisStateRawInduction11.lean:84` roots_induction11;
  :110 committed_induction11; :151 f8_marker_safety11.
- `AspisStateRawCommitted11.lean:15` f8_from_domain11;
  :41 attempts_induction11 (through its committed branch).
- `AspisStateRawFinal12.lean:67` state_solvency12;
  :177 no_double_spend_solvency12.
- `AspisStateRawSpendInduction13.lean:81` roots_induction13;
  :107 committed_induction13; :148 f8_marker_safety13.
- `AspisStateRawSpendCommitted13.lean:13` f8_from_domain13;
  :39 attempts_induction13 (committed branch).
- `AspisStateRawSpendFinal13.lean:57` state_solvency13;
  :129 no_double_spend_solvency13.

The one-root steps/projections are **SAFE-B singly**: root_step11/13,
root_interval11/13, primitives12/13, publication12/13, f6_spend13.
Some retain C1/CO through RootRows11; see the independent C qualification below.
Pure interval-composition lemmas that take already-derived preservation/admission
results rather than primitive borrow rows do not themselves add B at another state.

### VAULT-CONFIG / VAULT-CONS

`AspisVaultRootSequence13.lean:18` defines Root13.
Its **terminal** constructor carries C1 (:27) and B(root.pre) (:46–47).
Its handler (:60) and nonPool (:77) constructors do **not** carry B.
`AspisVaultTransactionSequence13.lean:39–47` CommittedTrace13 requires Root13
for each observed root; the outer sequence source repeats that condition.

Consequently these theorems are VACUOUS-B when **at least two terminal-constructor**
entries differ at any globally successfully readable data key:

| Theorems | Evidence | Branches |
|---|---|---|
| committed_roots13 | `AspisVaultCommittedRoots13.lean:20` | F, VC, VN, SR, P |
| transactions_fold13; committed_sequence13; committed_sequence_initial_none13 | `AspisVaultTransactionSequence13.lean:67,122,142` | all five |
| roots_accounting16; committed_transaction16; accounting_transactions16; per_committed_transaction16 | `AspisVaultTransactionAccounting16.lean:163,209,237,260` | F, VN, SR, P |
| committed_sequence_conservation17; committed_sequence_solvency17 | `AspisVaultSequenceSolvency17.lean:57,85` | F, VN, SR, P |
| committed_root_prefix10 | `AspisVaultClosePrefix10.lean:266` | F, VN, SR, P |
| transaction_receipts6 | `AspisVaultTraceComplete6.lean:255` | F, VN, SR, P |

Even a theorem only projecting root receipt lists retains all hypotheses of
CommittedTrace13; an unused inconsistent component still prevents real applicability.
AmountEvidence16 does not itself add a global borrowed-bytes premise
(`AspisVaultTransactionAccounting16.lean:18–46`); the CONFIG source premise does.

**Do not overstate this finding:** a CONFIG sequence with nonterminal
initialize/checkpoint/deposit roots and **at most one** terminal constructor has
at most one B instance from Root13: SAFE-B on that count. There is no separate
transfer HandlerKind: `AspisVaultEveryWrite6.lean:11–12` lists initialize,
checkpoint, deposit and terminal; an ASQ8 transfer uses the terminal path.
Thus deposit/transfer/withdrawal may have two terminal B instances in CONFIG,
at the transfer and withdrawal entries, and is VACUOUS-B if a readable key's
data differs between those entries. The deposit's change **before both** such
entries alone does not prove that difference. STATE-RAW additionally installs
B at the deposit entry, so its deposit/transfer pair is already excluded by the
persisted deposit change. Two terminal withdrawals in CONFIG can already have
different vault amount bytes at their entry states, and the global row also
compares unrelated previously readable lanes. Preserving custodyConfigurationBytes
excludes the amount field (`AspisVaultPrimitive3.lean:19–24`); it does not prove
all borrowed bytes unchanged. Neither initial-none freeze authority nor account
uniqueness supplies that missing global unchanged-data theorem.

root_split13 and root_accounting16 concern one Root13: SAFE-B singly.
failed_transaction13 / failed_transaction_amount17 use RuntimeAtomic6, not B:
SAFE from this issue. telescope17 and pure balance-equation lemmas consume
arithmetic equations, not another stateless read contract: SAFE.

### P1-ACC and full-copy contracts

The P1-specific marker results
`AspisMarkerFullFold33.lean:15,153` (full_fold_marker, root_marker_size),
`AspisMarkerOwner35.lean:15` and
`AspisMarkerOwner35X21.lean:15` (root_marker_size)
each take **one** B at before/root.pre: SAFE-B as individual root statements.
No separate P1-specific theorem with two B(root.pre) hypotheses was found.
P includes the inherited VAULT-CONFIG/CONS multi-root results listed above;
the branch name does not make all its marker lemmas multi-root.

`AspisMarkerEntryOwner32.lean:15` owner_change_preserves_borrow is SAFE:
withOwner changes owners but definitionally preserves **all data**, so the same
B can be transported. `AspisStateOwnerEndpoint7.lean:41`
previous_endpoint_owner_not_identified7 is also SAFE-B: its output borrow row
is at a data-identical owner-modified entry, not at the successor's changed data.

However P1's root marker results also take C1. C1 already quantifies every
predecessor internally. They therefore retain a **VACUOUS-C possibility**:
for a successful fixed copied call, two required physical post copies may differ
in lamports, owner or data. This audit does not infer such a difference solely
from the existence of two different roots. It records the exact conditional
obstruction, and does not certify all C1 interpretations satisfiable.

The four explicit all-state C2 consumers (all five branches) are:

| Theorem | Declaration | All-state premise |
|---|---|---|
| terminal_handler_final_step | `AspisPoolWholeHandlerStep.lean:21` | visibility :55–56 |
| terminal_process_final_step | `AspisPoolWholeProcessStep.lean:10` | visibility :44–45 |
| payment_process_final_step | `AspisPaymentProcess.lean:15` | visibility :49–50 |
| physical_payout_without_extraction_bound19 | `AspisPaymentPhysicalBound19.lean:27` | settleVisible :97–98 |

Each is VACUOUS-C if two predecessor instantiations require different selected
post bytes for the same successful execute arguments. The quantifier is over
**all physical states**, not just the actual preCpi. PhysicalBound19 additionally
has `poolBorrow : ∀ H, physicalPayout19 ... H ... → B(before H)` (:71–73):
VACUOUS-B if two payout-event instances have differing globally readable pre-data.
These may be different experiment outcomes rather than chronological roots;
the fixed pure function conflict is the same. An event with no such pair is not
excluded by this argument. Its proof does not use these extra source premises
(:169 onward), but unused premises remain in its stated domain.

C1/CO's complete theorem-consumer list is in the appendix. A single contract
hypothesis is not an escape when its **definition** already binds every before.
The appendix marks these independently of the number of explicit B premises.

## 4. Corrected per-call form and required runtime row

Proposed interface shape (design sketch, not installed Lean):

```lean
-- SDK semantics: relate a read to this AccountInfo's carried cell.
PoolBorrowCarried cellBytes :=
  ∀ a guard release bytes,
    try_borrow_data a = .ok (.Ok guard, release) →
    Ref.deref guard = .ok bytes →
    bytes = cellBytes a.data

-- Runtime entry/deserialization: only this occurrence's actual entries.
EntryData cellBytes accounts root :=
  ∀ i a, Slice.index_usize accounts i = .ok a →
    cellBytes a.data = (root.pre a.key).copied_data.deref

-- Analogous lamports clause if a consumer needs physical balances.
EntryLamports cellLamports accounts root :=
  ∀ i a, Slice.index_usize accounts i = .ok a →
    cellLamports a.lamports = (root.pre a.key).copied_lamports
```

Use the carried a.owner and a.key directly, with adopted EntryOwner for owner
agreement. Derive a physical borrow equation **for a passed/read account in that
occurrence** from PoolBorrowCarried + EntryData + membership. Do not reconstitute
`∀ a, ... = root.pre[a.key]` as a convenience lemma. Where source reads clones,
prove clone/sharing and membership/provenance transport to the entry AccountInfo.

AccountInfo/Rc identity is not a clock. A single globally fixed cellBytes cannot
describe the same cell's changing contents across intra-handler CPIs. For such
reads use an occurrence-indexed cell interpretation/snapshot or an explicit
stateful read relation whose occurrence links the handle to the physical state
at that time. If immutable entry handles are reused at distinct entries, prove
their carried snapshots agree or reconstruct fresh occurrence handles; do not
assume distinct keys alone solves this. Fresh nonduplicate Rc cells at handler
entry can support inter-entry reconstruction, but do not justify stale reads
across calls within one handler.

For C1/CO/C2, require a reached call occurrence with its actual input slice,
predecessor, result and successor. State the copied-value equality at that
occurrence's **post**, with the next call's pre equal to its predecessor's post.
Either add state/occurrence to execute/read semantics or restrict the physical
linkage by a reached-occurrence relation. The current `∀ before` clauses and
`∀ state, copyTwoData ...` must not survive as unguarded formulas. Keep writable
frames and success/failure behavior separate; a local per-call result must not
be promoted to a law for arbitrary physical predecessors.

**Coverage decision: a new explicit runtime entry-data row is needed.**
EntryOwner covers OWNER only:
`contracts/EntryOwner.lean:9–11,17–20` explicitly limits the clause;
`OWNER-DECISIONS-20261118.md:30–39` adopts exactly the four named runtime rows,
including that owner-only wording. EntryData/EntryLamports is not among them.
The S2-ENTRY text at
`evidence/aspis-extraction-20261112/effects-audit/inputs/ASPIS-TRUST-ROWS-20261112.md:140–146`
supplies fresh cells, aliasing and no outstanding borrow, not serialized
byte/lamport equality with root.pre.
The SDK borrowed-cell relation concerns cell access, not input deserialization.
The RuntimeCpi refresh and successive-call clauses (:103 and :130–132 in that
inventory) describe **post-CPI** fields, not the original root-entry data.

The earlier coverage audit
`docs/research/future-version/refine/P1-ACC-ROUND34-ENTRY-OWNER.md:19–64`
also distinguishes S2-ENTRY, SDK accessors, RuntimeFaithful endpoints and
SourceCall21 from physical entry reconstruction. RuntimeFaithful31's equation
starts from root.pre; it never proves the input cells contain root.pre.
Thus EntryData must be stated and adopted explicitly as runtime
input-deserialization/reconstruction, with EntryLamports added if needed;
it cannot be credited to EntryOwner. Correct per-occurrence CPI refresh is a
repair to the realization of existing RuntimeCpi/S2 semantics, not permission
to assume a new whole-handler or security conclusion.

Required next evidence after a repair: local carried-read lemmas; each affected
root consumer; sequence bridges; one coherent axioms audit; a **joint** real-shaped
deposit/transfer/withdrawal satisfier with changing lane bytes and all remaining
premises. None of that proof work is claimed by this read-only report.

## 5. Exhaustive theorem-consumer index

The index includes single-state consumers as controls and the negative diagnostic
theorems, not only the headline sequence results. It scans theorem/lemma statements
and unfolds the relevant predicate packages (PoolRows11, RootRows11, Primitives12,
Root13, CommittedTrace13 and Domain1); MarkerStage and SeedCreationShape are also indexed as single-occurrence execution-shape controls.
Branch labels refer to the immutable revisions above; no branch checkout was made.

Codes:

- **V-B**: VACUOUS for a changed globally readable data projection between the
  two-or-more B states demanded by that instance. For Root13/CommittedTrace13,
  count only terminal constructors. Empty/single-terminal cases are SAFE-B.
- **V-C1 / V-CO**: VACUOUS when a fixed successful copy call requires different
  physical post AccountCopy values across the internally universal before states.
- **V-C2**: VACUOUS when the all-state C2 premise requires different copied
  post-data projections for the same successful call arguments.
- **S-B / S-C2**: SAFE single interpretation for that row. This does not cancel
  another V-C code in the same row.
- **S-D**: SAFE diagnostic/negative or data-preserving transport statement.
- **V-B(term)**: B is nested in a Root13 terminal constructor; the restriction
  is conditional on having at least two such instances.
- A row retaining one RootRows11/Root13 also retains their C1/CO restrictions
  where their constructors apply. The codes make these visible.

| Evidence | Theorem | Branches | Classification | Row / package in statement |
|---|---|---|---|---|
| `AspisMarkerCreationFold32.lean:13` | `seed_log_copy` | F, VC, VN, SR, P, R15 | V-C1 | copyOneState |
| `AspisMarkerCreationFold32.lean:51` | `created_marker_log_fields` | F, VC, VN, SR, P, R15 | V-C1 | copyOneState |
| `AspisMarkerEntryOwner32.lean:15` | `owner_change_preserves_borrow` | F, VC, VN, SR, P, R15 | S-D | poolTryBorrowDataBytes |
| `AspisMarkerFullFold33.lean:15` | `full_fold_marker` | F, VC, VN, SR, P, R15 | S-B, V-C1 | copyOneState, poolTryBorrowDataBytes |
| `AspisMarkerFullFold33.lean:153` | `root_marker_size` | F, VC, VN, SR, P, R15 | S-B, V-C1 | copyOneState, poolTryBorrowDataBytes |
| `AspisMarkerOwner35.lean:15` | `root_marker_size` | F, SR, P, R15 | S-B, V-C1 | copyOneState, poolTryBorrowDataBytes |
| `AspisMarkerOwner35X21.lean:15` | `root_marker_size` | F, SR, P, R15 | S-B, V-C1 | copyOneState, poolTryBorrowDataBytes |
| `AspisMarkerPrepareFold33.lean:92` | `marker_log_fields` | F, VC, VN, SR, P, R15 | S-B, V-C1 | copyOneState, poolTryBorrowDataBytes |
| `AspisMarkerSize32.lean:35` | `populated_account` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisPaymentPhysicalBound19.lean:27` | `physical_payout_without_extraction_bound19` | F, VC, VN, SR, P, R15 | V-B, V-C1, V-C2 | copyOneState, copyTwoData, poolTryBorrowDataBytes |
| `AspisPaymentProcess.lean:15` | `payment_process_final_step` | F, VC, VN, SR, P, R15 | S-B, V-C1, V-C2 | MarkerStage, copyOneState, copyTwoData, poolTryBorrowDataBytes |
| `AspisPoolBorrowSnapshotScope.lean:10` | `borrow_snapshots_agree` | F, VC, VN, SR, P, R15 | S-D | poolTryBorrowDataBytes |
| `AspisPoolCopiedDeltaPhysical.lean:9` | `copied_delta_physical` | F, VC, VN, SR, P, R15 | S-C2 | copyTwoData |
| `AspisPoolDirectoryScope.lean:39` | `identity_plan_shared_model` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisPoolHandlerPhysicalSettlement.lean:15` | `terminal_handler_physical_settlement` | F, VC, VN, SR, P, R15 | S-B, S-C2 | copyTwoData, poolTryBorrowDataBytes |
| `AspisPoolHandlerStep.lean:15` | `terminal_handler_settlement_step` | F, VC, VN, SR, P, R15 | S-B, S-C2 | copyTwoData, poolTryBorrowDataBytes |
| `AspisPoolLoadedDirectory.lean:52` | `terminal_master_data` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisPoolMarkerCreationPhysical.lean:11` | `marker_creation_physical` | F, VC, VN, SR, P, R15 | V-C1 | SeedCreationShape, copyOneState |
| `AspisPoolMarkerStage.lean:28` | `marker_stage_thread` | F, VC, VN, SR, P, R15 | V-C1 | MarkerStage, copyOneState |
| `AspisPoolPhysicalSettlement.lean:17` | `identity_settlement_physical_paid` | F, VC, VN, SR, P, R15 | S-B, S-C2 | copyTwoData, poolTryBorrowDataBytes |
| `AspisPoolPlanWorld.lean:10` | `identity_plan_prestate` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisPoolPlanWorld.lean:91` | `identity_plan_model` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisPoolPublicPhysicalSettlement.lean:10` | `terminal_process_physical_settlement` | F, VC, VN, SR, P, R15 | S-B, S-C2 | copyTwoData, poolTryBorrowDataBytes |
| `AspisPoolRuntimeWorld.lean:57` | `settle_delta_runtime_world` | F, VC, VN, SR, P, R15 | S-C2 | copyTwoData |
| `AspisPoolSeedCreationFrame.lean:15` | `seed_trace_frame` | F, VC, VN, SR, P, R15 | SAFE (state-indexed frame only) | SeedCreationShape |
| `AspisPoolSeedCreationPhysical.lean:50` | `seed_creation_physical` | F, VC, VN, SR, P, R15 | V-C1 | SeedCreationShape, copyOneState |
| `AspisPoolStepWorld.lean:16` | `identity_settlement_step` | F, VC, VN, SR, P, R15 | S-B, S-C2 | copyTwoData, poolTryBorrowDataBytes |
| `AspisPoolTerminalRequestTransport.lean:78` | `loaded_request_transport` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisPoolTerminalWritePhysical.lean:9` | `created_or_read_length` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisPoolTerminalWritePhysical.lean:41` | `terminal_writes_physical` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisPoolWholeHandlerStep.lean:21` | `terminal_handler_final_step` | F, VC, VN, SR, P, R15 | S-B, V-C1, V-C2 | MarkerStage, copyOneState, copyTwoData, poolTryBorrowDataBytes |
| `AspisPoolWholeProcessStep.lean:10` | `terminal_process_final_step` | F, VC, VN, SR, P, R15 | S-B, V-C1, V-C2 | MarkerStage, copyOneState, copyTwoData, poolTryBorrowDataBytes |
| `AspisPoolWriteSourceChecks.lean:9` | `account_data_length` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateEntryOwner11.lean:22` | `initialize_root_vault_exclusion11` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateFreshExclusion6.lean:13` | `fresh_plan_excludes_occupied` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateInitializeExclusion11.lean:36` | `vault_plan_excludes_marker11` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateInitializeLog11.lean:36` | `initialize_computed_marker_exclusion11` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateMarkerAdmission.lean:21` | `classifier_excludes_occupied` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateMarkerAdmission.lean:103` | `terminal_admission` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateOwnerEndpoint7.lean:41` | `previous_endpoint_owner_not_identified7` | F, VC, VN, SR, P, R15 | S-D | poolTryBorrowDataBytes |
| `AspisStatePayerBoundary8.lean:29` | `fresh_target_excludes_marker8` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStatePayerBoundary8.lean:69` | `borrowed_token_excludes_marker8` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawAdmission9.lean:14` | `terminal_selection9` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawAdmission9.lean:47` | `raw_selection9` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawAuthenticated9.lean:12` | `authenticated_scope9` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawAuthenticated9.lean:39` | `public_scope_master9` | F, SR, R15 | V-B | poolTryBorrowDataBytes |
| `AspisStateRawAuthenticated9.lean:67` | `equal_authenticated_withdrawals9` | F, SR, R15 | V-B | poolTryBorrowDataBytes |
| `AspisStateRawBorrowObstruction15.lean:18` | `root_borrow15` | SR, R15 | S-B, V-C1, V-CO | RootRows11, poolTryBorrowDataBytes |
| `AspisStateRawBorrowObstruction15.lean:31` | `borrow_rows_freeze15` | SR, R15 | S-D | poolTryBorrowDataBytes |
| `AspisStateRawBorrowObstruction15.lean:129` | `changed_read_excludes_rows15` | SR, R15 | S-D | poolTryBorrowDataBytes |
| `AspisStateRawBorrowObstruction15.lean:143` | `deposit_change_excludes_root_rows15` | SR, R15 | S-D | RootRows11 |
| `AspisStateRawBorrowObstruction15.lean:176` | `lane_0_to_1_stop15` | SR, R15 | S-D | RootRows11 |
| `AspisStateRawBounds6.lean:19` | `all_source_bounds6` | F, SR, R15 | S-B, V-C1, V-CO | copyOneState, ownerCopyState6, poolTryBorrowDataBytes |
| `AspisStateRawBounds6.lean:74` | `f3_same_frame6` | F, SR, R15 | S-B, V-C1, V-CO | copyOneState, ownerCopyState6, poolTryBorrowDataBytes |
| `AspisStateRawCheckpoint5.lean:15` | `checkpoint_length5` | F, SR, R15 | S-B, V-C1 | copyOneState, poolTryBorrowDataBytes |
| `AspisStateRawCheckpoint6.lean:16` | `checkpoint_length6` | F, SR, R15 | S-B, V-C1 | copyOneState, poolTryBorrowDataBytes |
| `AspisStateRawCheckpointJoin6.lean:32` | `checkpoint_computed_bounds6` | F, SR, R15 | S-B, V-C1 | copyOneState, poolTryBorrowDataBytes |
| `AspisStateRawCommitted11.lean:15` | `f8_from_domain11` | F, SR, R15 | V-B, V-C1, V-CO, V-B(term), V-C1(term) | Domain1, RootRows11 |
| `AspisStateRawCommitted11.lean:41` | `attempts_induction11` | F, SR, R15 | V-B, V-C1, V-CO, V-B(term), V-C1(term) | CommittedTrace13, RootRows11 |
| `AspisStateRawCpiShapes8.lean:142` | `deposit_shape8` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawCpiTerminal8.lean:48` | `terminal_scope8` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawDeposit6.lean:13` | `prepared_copy_length6` | F, SR, R15 | V-C1 | copyOneState |
| `AspisStateRawDepositJoin6.lean:32` | `deposit_computed_bounds6` | F, SR, R15 | S-B, V-C1 | copyOneState, poolTryBorrowDataBytes |
| `AspisStateRawDesign1.lean:92` | `solvency_from_domain1` | F, SR, R15 | V-B(term), V-C1(term) | Domain1 |
| `AspisStateRawFinal12.lean:27` | `primitives12` | F, SR, R15 | S-B, V-C1, V-CO | Primitives12, RootRows11 |
| `AspisStateRawFinal12.lean:43` | `publication12` | F, SR, R15 | S-B, V-C1, V-CO | RootRows11 |
| `AspisStateRawFinal12.lean:67` | `state_solvency12` | F, SR, R15 | V-B, V-C1, V-CO, V-B(term), V-C1(term) | Domain1, RootRows11 |
| `AspisStateRawFinal12.lean:148` | `equal_marker12` | F, SR, R15 | V-B, V-C1, V-CO | RootRows11 |
| `AspisStateRawFinal12.lean:177` | `no_double_spend_solvency12` | F, SR, R15 | V-B, V-C1, V-CO, V-B(term), V-C1(term) | Domain1, RootRows11 |
| `AspisStateRawInduction11.lean:62` | `root_interval11` | F, SR, R15 | S-B, V-C1, V-CO | RootRows11 |
| `AspisStateRawInduction11.lean:84` | `roots_induction11` | F, SR, R15 | V-B, V-C1, V-CO | RootRows11 |
| `AspisStateRawInduction11.lean:110` | `committed_induction11` | F, SR, R15 | V-B, V-C1, V-CO, V-B(term), V-C1(term) | CommittedTrace13, RootRows11 |
| `AspisStateRawInduction11.lean:151` | `f8_marker_safety11` | F, SR, R15 | V-B, V-C1, V-CO, V-B(term), V-C1(term) | CommittedTrace13, RootRows11 |
| `AspisStateRawInitialize6.lean:19` | `lane_retained6` | F, SR, R15 | V-CO | ownerCopyState6 |
| `AspisStateRawInitializeBounds6.lean:32` | `initialize_computed_bounds6` | F, SR, R15 | S-B, V-CO | ownerCopyState6, poolTryBorrowDataBytes |
| `AspisStateRawInitializeJoin6.lean:72` | `initialize_retained_copies6` | F, SR, R15 | V-CO | ownerCopyState6 |
| `AspisStateRawMarkerEndpoint8.lean:9` | `new_endpoint8` | F, SR, R15 | S-B, V-C1 | copyOneState, poolTryBorrowDataBytes |
| `AspisStateRawOccurrence4.lean:29` | `frame_reads4` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawOccurrence4.lean:91` | `f2_same_frame4` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawPdaCopy5.lean:27` | `pda_copy_endpoint5` | F, SR, R15 | V-C1 | copyOneState |
| `AspisStateRawPoolFields8.lean:15` | `all_source_scope8` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawPoolOld8.lean:9` | `old_same_frame8` | F, SR, R15 | S-B, V-C1, V-CO | copyOneState, ownerCopyState6, poolTryBorrowDataBytes |
| `AspisStateRawPoolScope8.lean:16` | `f5_same_frame8` | F, SR, R15 | S-B, V-C1, V-CO | copyOneState, ownerCopyState6, poolTryBorrowDataBytes |
| `AspisStateRawRetained6.lean:15` | `owner_copy_endpoint6` | F, SR, R15 | V-CO | ownerCopyState6 |
| `AspisStateRawScope9.lean:13` | `f6_same_frame9` | F, SR, R15 | S-B, V-C1, V-CO | copyOneState, ownerCopyState6, poolTryBorrowDataBytes |
| `AspisStateRawSequence11.lean:79` | `root_step11` | F, SR, R15 | S-B, V-C1, V-CO | RootRows11 |
| `AspisStateRawSpendCommitted13.lean:13` | `f8_from_domain13` | F, SR, R15 | V-B, V-C1, V-CO, V-B(term), V-C1(term) | Domain1, RootRows11 |
| `AspisStateRawSpendCommitted13.lean:39` | `attempts_induction13` | F, SR, R15 | V-B, V-C1, V-CO, V-B(term), V-C1(term) | CommittedTrace13, RootRows11 |
| `AspisStateRawSpendFinal13.lean:17` | `primitives13` | F, SR, R15 | S-B, V-C1, V-CO | Primitives12, RootRows11 |
| `AspisStateRawSpendFinal13.lean:33` | `publication13` | F, SR, R15 | S-B, V-C1, V-CO | RootRows11 |
| `AspisStateRawSpendFinal13.lean:57` | `state_solvency13` | F, SR, R15 | V-B, V-C1, V-CO, V-B(term), V-C1(term) | Domain1, RootRows11 |
| `AspisStateRawSpendFinal13.lean:100` | `equal_marker13` | F, SR, R15 | V-B, V-C1, V-CO | RootRows11 |
| `AspisStateRawSpendFinal13.lean:129` | `no_double_spend_solvency13` | F, SR, R15 | V-B, V-C1, V-CO, V-B(term), V-C1(term) | Domain1, RootRows11 |
| `AspisStateRawSpendInduction13.lean:59` | `root_interval13` | F, SR, R15 | S-B, V-C1, V-CO | RootRows11 |
| `AspisStateRawSpendInduction13.lean:81` | `roots_induction13` | F, SR, R15 | V-B, V-C1, V-CO | RootRows11 |
| `AspisStateRawSpendInduction13.lean:107` | `committed_induction13` | F, SR, R15 | V-B, V-C1, V-CO, V-B(term), V-C1(term) | CommittedTrace13, RootRows11 |
| `AspisStateRawSpendInduction13.lean:148` | `f8_marker_safety13` | F, SR, R15 | V-B, V-C1, V-CO, V-B(term), V-C1(term) | CommittedTrace13, RootRows11 |
| `AspisStateRawSpendScope13.lean:11` | `f6_spend13` | F, SR, R15 | S-B, V-C1, V-CO | RootRows11 |
| `AspisStateRawSpendSelection13.lean:13` | `spend_selection13` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawSpendSelection13.lean:45` | `equal_spends13` | F, SR, R15 | V-B | poolTryBorrowDataBytes |
| `AspisStateRawSpendStep13.lean:15` | `root_step13` | F, SR, R15 | S-B, V-C1, V-CO | RootRows11 |
| `AspisStateRawTargetChecks7.lean:18` | `fresh_safe7` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawTargetChecks7.lean:30` | `zeroed_safe7` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawTargetChecks7.lean:81` | `validated_page_safe7` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawTargetMarker7.lean:14` | `planned_marker_safe_seeded7` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawTargetMarker7.lean:37` | `prepare_marker_safe_seeded7` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawTargetTerminal7.lean:13` | `terminal_targets7` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawTargets7.lean:15` | `all_source_targets7` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawTargets7.lean:36` | `f4_same_frame7` | F, SR, R15 | S-B, V-C1, V-CO | copyOneState, ownerCopyState6, poolTryBorrowDataBytes |
| `AspisStateRawWithdrawal9.lean:30` | `withdrawal_selection9` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawWithdrawal9.lean:65` | `equal_withdrawals9` | F, SR, R15 | V-B | poolTryBorrowDataBytes |
| `AspisStateRawWriteStage5.lean:86` | `checkpoint_stage5` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateRawWriteStage5.lean:112` | `deposit_stage5` | F, SR, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateTerminalBounds9.lean:102` | `terminal_computed_write_bounds9` | F, VC, VN, SR, P, R15 | S-B, V-C1 | copyOneState, poolTryBorrowDataBytes |
| `AspisStateTokenExtraction9.lean:36` | `read_token_not_marker9` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateTokenExtraction9.lean:138` | `deposit_plan_marker_frame9` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateTokenStage9.lean:77` | `deposit_root_writable_exclusion9` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateTokenStage9.lean:94` | `withdrawal_root_writable_exclusion9` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisStateWriteExclusion8.lean:13` | `checked_write_marker_frame8` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisVaultClosePrefix10.lean:266` | `committed_root_prefix10` | F, VN, SR, P, R15 | V-B(term), V-C1(term) | CommittedTrace13 |
| `AspisVaultCommittedRoots13.lean:20` | `committed_roots13` | F, VC, VN, SR, P, R15 | V-B(term), V-C1(term) | Root13 |
| `AspisVaultCustodyExclusionGap11.lean:18` | `root13_body_unconstrained11` | F, VN, SR, P, R15 | S-D | Root13 |
| `AspisVaultCustodyExclusionGap11.lean:57` | `root13_insertion11` | F, VN, SR, P, R15 | S-D | Root13 |
| `AspisVaultCustodyExclusionGap11.lean:131` | `inserted_burn11` | F, VN, SR, P, R15 | S-D | Root13 |
| `AspisVaultCustodyExclusionGap11.lean:178` | `committed_trace_body_unconstrained11` | F, VN, SR, P, R15 | S-D | CommittedTrace13 |
| `AspisVaultOperationalBridgeStop12.lean:25` | `empty_nonPool_evidence12` | F, VN, SR, P, R15 | S-D | Root13 |
| `AspisVaultOperationalBridgeStop12.lean:59` | `no_operational_bridge12` | F, VN, SR, P, R15 | S-D | Root13 |
| `AspisVaultOperationalBridgeStop12.lean:76` | `selected_vault_counterexample12` | F, VN, SR, P, R15 | S-D | Root13 |
| `AspisVaultRootSequence13.lean:106` | `root_split13` | F, VC, VN, SR, P, R15 | S-B, V-C1(term) | Root13 |
| `AspisVaultSequenceSolvency17.lean:57` | `committed_sequence_conservation17` | F, VN, SR, P, R15 | V-B(term), V-C1(term) | CommittedTrace13 |
| `AspisVaultSequenceSolvency17.lean:85` | `committed_sequence_solvency17` | F, VN, SR, P, R15 | V-B(term), V-C1(term) | CommittedTrace13 |
| `AspisVaultTerminalConfig8.lean:14` | `terminal_cpi_prefix8` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisVaultTerminalConfig8.lean:76` | `terminal_configuration8` | F, VC, VN, SR, P, R15 | S-B, V-C1 | copyOneState, poolTryBorrowDataBytes |
| `AspisVaultTerminalPrefix8.lean:73` | `settlement_config8` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisVaultTerminalToken8.lean:158` | `physical_domain8` | F, VC, VN, SR, P, R15 | S-B | poolTryBorrowDataBytes |
| `AspisVaultTerminalWrite7.lean:43` | `terminal_write_suffix7` | F, VC, VN, SR, P, R15 | S-B, V-C1 | copyOneState, poolTryBorrowDataBytes |
| `AspisVaultTraceComplete6.lean:255` | `transaction_receipts6` | F, VN, SR, P, R15 | V-B(term), V-C1(term) | CommittedTrace13 |
| `AspisVaultTransactionAccounting16.lean:124` | `root_accounting16` | F, VN, SR, P, R15 | S-B, V-C1(term) | Root13 |
| `AspisVaultTransactionAccounting16.lean:163` | `roots_accounting16` | F, VN, SR, P, R15 | V-B(term), V-C1(term) | Root13 |
| `AspisVaultTransactionAccounting16.lean:209` | `committed_transaction16` | F, VN, SR, P, R15 | V-B(term), V-C1(term) | CommittedTrace13 |
| `AspisVaultTransactionAccounting16.lean:237` | `accounting_transactions16` | F, VN, SR, P, R15 | V-B(term), V-C1(term) | CommittedTrace13 |
| `AspisVaultTransactionAccounting16.lean:260` | `per_committed_transaction16` | F, VN, SR, P, R15 | V-B(term), V-C1(term) | CommittedTrace13 |
| `AspisVaultTransactionSequence13.lean:67` | `transactions_fold13` | F, VC, VN, SR, P, R15 | V-B(term), V-C1(term) | CommittedTrace13 |
| `AspisVaultTransactionSequence13.lean:122` | `committed_sequence13` | F, VC, VN, SR, P, R15 | V-B(term), V-C1(term) | CommittedTrace13 |
| `AspisVaultTransactionSequence13.lean:142` | `committed_sequence_initial_none13` | F, VC, VN, SR, P, R15 | V-B(term), V-C1(term) | CommittedTrace13 |
| `AspisVaultWriteReduction7.lean:255` | `root_body_irrelevant7` | F, VN, SR, P, R15 | S-D | Root13 |

The same short theorem name can occur in different namespaces; the file and declaration line disambiguate it. V-C1(term) has the C1 condition only when the supplied Root13 evidence uses its terminal constructor. Index entries include contracts in conclusions for diagnostic completeness; S-D entries are not positive execution applicability claims.

## 6. Audit procedure and limits

Read-only inspection used rg, git grep, git show, git ls-tree, git archive to an in-memory reader, and git diff. The source scan covered all direct lean/refine/*.lean files and all lean/refine/contracts/*.lean files at each pinned snapshot. Predicate tracing was supplemented by inspection of complete statements and definitions; no theorem-name-only security credit was used. The consumer index does not enumerate every downstream theorem that merely imports one of these modules or uses a derived arithmetic/model fact without retaining a primitive state-observation premise.

Scan counts (Lean files in the requested directories; matching theorem statements in this index):

| Snapshot | Lean files | Indexed theorem statements |
|---|---:|---:|
| F | 3215 | 141 |
| VC | 2921 | 53 |
| VN | 2983 | 70 |
| SR | 3215 | 146 |
| P | 3087 | 72 |
| R15 | 3215 | 146 |

Validation was source-level only. No compilation, #print axioms execution, runtime satisfier, or release result was produced. Round-15 compilation/axiom evidence is historical reuse as explicitly attributed above. Mathematical conclusions here follow from the displayed formulas; no opaque external axiom was executed or assumed to succeed without a stated source-success condition.

The repository initially had one untracked file, evidence/aspis-extraction-20261112/native-library/uses/top_closure.tsv; it was left untouched. No wallet, key, balance, authority, deployment, or external messaging action was performed.

Remaining blocker: occurrence-correct SDK/runtime state linkage and a joint real changing-sequence satisfier for the repaired premise conjunction.

Status: target not yet established.
