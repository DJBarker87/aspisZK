# STATE-RAW round 6 — F3 complete on one raw frame, conditionally

18 November 2026. The ONE requested deliverable is proved: **AS8I retained-copy
transport, AS8D settlement transport, and their same-raw-frame composition**.
F4 is not started. Lead acceptance and the wider target remain separate.

## Principal result and exact scope

`AspisRefine.State.RawBounds6.f3_same_frame6`,
`AspisStateRawBounds6.lean:74`, takes ONE
`Execution21.call ix accounts signers before after true body`, its named
`RUNTIME_CUSTODY21.traceComplete6`, `RuntimePoolOutcome3` and
`RuntimeFaithfulPool6` instances, and the elementary adopted boundaries listed
below. The accounts, Pool program and instruction bytes are those of THAT
constructor. Source success and the log are derived, not supplied independently.

It concludes raw execution success and a single computed handler/log with:

- `after = fold u s v w before log`;
- `AllWriteBounds9 u s v w before log`, for AS8I, AS8C, AS8D, and unchanged
  STATE round-9 ASQ8;
- for every split `log = prior ++ WRITE account start stop bytes answer :: tail`,
  `after = fold u s v w (w account start stop bytes (fold u s v w before prior)) tail`.

Expanded `AllWriteBounds9` says `answer = Ok ()`, `start.val ≤ stop.val`,
`stop.val - start.val = bytes.val.length`,
`stop.val ≤ (fold u s v w before prior account.key).copied_data.deref.val.length`,
and the corresponding emitted account-write call returns `ok (Ok ())`.
Thus every bound and every suffix equation uses the SAME ordered predecessor,
not root-entry length substituted after a CPI. It makes no claim that raw
children literally equal source log entries; no such bridge is needed by this
single-carrier endpoint method.

[STATEMENTS](STATE-RAW-ROUND6-STATEMENTS.md) contains all **28 full elaborated
signatures without ellipses**, every new primitive contract expanded, every
exact source/proof and file:line. Its audit module only prints declarations;
it adds no theorem or assumption. [AXIOMS](STATE-RAW-ROUND6-AXIOMS.json) maps
every one of the **72 pinned externals** appearing in the **28** final audits.
Only these and propext/Classical.choice/Quot.sound occur. No new axiom or
unmapped/forbidden final axiom occurs.

## Round-5 premises actually discharged

Round 5 had local stage lemmas, not a raw-root theorem. This is not advertised
as a formal weakening of an already proved raw-root statement. The stage
carrier remains the unchanged Logged28/Combined30/Faithful31 source fold.

- AS8I: `initialize_retained_copies6` proves whole-copy visibility at the END
  of creation and vault initialization for master and all eight lanes. For a
  `some` entry it equals the actual returned refreshed AccountCopy; for `none`
  it equals the original account. Source uniqueness supplies each later-call
  exclusion at the exact account index. `initialize_computed_bounds6` inverts
  `initialize_data_len_v1` and discharges round-5 `initialize_stage5.lengths`.
  All nine WRITEs are checked, in order.
- AS8C: `checkpoint_length6` derives empty creation calls in the absent-copy
  branch and uses round-5 final-copy visibility in the present branch.
  `checkpoint_master_frame6` frames the actual master past creation. Root-entry
  borrow supplies the master read. The two-WRITE stage is composed without
  round-5’s globally post-creation borrow premise.
- AS8D: `prepared_copy_length6` derives the created-page shortcut at preparation;
  `deposit_plan_prefix6` derives the transfer writable set and prefix exclusion;
  `deposit_settlement_frame6` carries the exact prepared page through the actual
  unsigned copy-two settlement. The absent-copy branch has empty preparation
  calls. The lane read is framed from entry, and the created/existing page
  cases are joined before `deposit_stage_lengths6`. All three page variants
  are included; AppendOne’s second WRITE is checked after the first’s post-state.
  No stage SDK snapshot or created-length equation remains a root premise.
- `all_source_bounds6` cases on the actual computed SourceLog and cites
  `terminal_computed_write_bounds9` for ASQ8 unchanged. `f3_same_frame6` obtains
  that SourceLog from round 4, applies the adopted endpoint ONCE, and cites
  round-5 `write_position5` for the same-prefix equations.

These are bounds, not target exclusions. In particular the source account-key
uniqueness used to frame creation/settlement is not F4’s exclusion of an
arbitrary old marker from a handler’s WRITE target. F5 marker preservation,
codec/nonzero/authenticated-address joins and the committed-sequence result
are not established here.

## Every premise and adopted boundary

The complete quantifiers are in STATEMENTS. The following is the entire
assertion-premise inventory; typed source values, states, slices, indices,
runtimes and logs are arbitrary parameters, not extra assertions.

| Binder(s) | Justification / exact scope |
| --- | --- |
| `program` | Selected-frame domain `ix.program_id = pool`, named by the brief. There is no independently chosen instruction data or accounts carrier. |
| `complete` | Existing ADOPTED RUNTIME-CUSTODY21 raw complete-trace boundary on this frame, supplied as both trace and selected scope exactly as round 4. |
| `outcome` | Existing named `RuntimePoolOutcome3`, INSTANCE of the owner-adopted compiler/translation class, AllocatorABICompilerSourceToELF plus pin F1/F2. Measured R3A evidence is the LANDED 354/354 result cited in the main lane record, not a newly requested row. |
| `faithful` | Existing ADOPTED `RuntimeFaithfulPool6`, SAME `u/s/v/w`, accounts, bytes and raw frame. Its Endpoint is used once. Faithful31’s primitive interpretation/fold is unchanged. |
| `eqRow`, `clone` | Existing ADOPTED SdkTypeModels Pubkey equality and S2TrustedSdkBorrow AccountInfo clone identity. Source key comparisons/clone aliases only. |
| `metas`, `createMeta`, `allocateMeta`, `assignMeta`, `transfer`, `builders` | ADOPTED SdkInstructionBuilders. Existing account-meta and seeded builder clauses are unchanged. `unseededWritable6` is the elementary forward writable-footprint projection for unseeded create/allocate/assign, detailed below. |
| `ur`, `sr` | Existing ADOPTED RuntimeCpi unsigned/signed nonwritable-account frames. Applied only after deriving the corresponding actual successful primitive call and exact source builder. |
| `createExecute`, `createBoundary`, `createVisible`, `createFrame` | Existing ADOPTED RuntimeCpi + S2TrustedSdkBorrow signed copy-one evaluation, refreshed-copy and nonwritable-frame clauses. They use the SAME signed post function as the fold. |
| `ownerVisible`, `ownerFrame`, `unsignedCopy` | Elementary projections of the SAME ADOPTED RuntimeCpi + S2TrustedSdkBorrow wrapper row, not new kinds of trust. They specify only one primitive’s returned copy or nonwritable footprint; no AS8I/AS8D log, retained copy, length, or WRITE conclusion appears in them. Exact expansions and source checks below. |
| `invoke`, `verifierBoundary`, `verifierFrame` | Existing ADOPTED RuntimeCpi + RuntimeReturnData verifier-call boundary and read-only frame, used by the reused ASQ8 branch. |
| `tokenExecute`, `tokenBoundary`, `tokenFrame` | Existing ADOPTED signed copy-two evaluation/nonwritable frame for the reused terminal settlement branch. AS8D uses the unsigned wrapper projection above. No token amount/solvency conclusion is assumed. |
| `writeBoundary` | Existing ADOPTED AccountWriteBoundary.poolWriteData footprint, used only AFTER numeric range bounds are proved. It supplies no source-success-to-bound implication. |
| `borrow` | Existing ADOPTED poolTryBorrowDataBytes at the ONE physical `before`. No universally quantified all-prefix borrow or post-CPI SDK snapshot is added. |
| Local helper `h`, `creation`, `zeroed`, `planned`, `unique`, `input`, `read`, `bound`, `np`, `nt`, etc. | Displayed emitted evaluations, typed index/size domains and key exclusions for local helper statements. Higher theorems derive them from source success, concrete slots 0–8, source uniqueness, builder outputs and prior local refinements. None is an extra raw-root assumption. |
| Local `laneLength`, `pageLength` in `deposit_stage_lengths6` | Generic mathematical composition inputs ONLY. `deposit_computed_bounds6` derives both before applying this helper. They are not adopted facts or fields of a root package. |
| Local `source` in `all_source_bounds6` | A computed source-log equation in one of the unchanged SourceLog constructors, not a WRITE property. The raw theorem derives it using round-4 `process_source4`. |

No PlatformWord64, new cryptographic assumption, new execution carrier,
RuntimeCpiExact13, source/emission/model edit, or old-marker preservation
callback is introduced. EntryOwner, System funding-owner, RuntimeOwnerChange8
and RuntimeAtomic6 are ADOPTED per the 18 November owner decision. They remain
in their unchanged prior results; this successful-frame bounds theorem needs
no new instance of those clauses. Failed transactions stay in STATE r6.
F3 needs no Pool/System-distinctness observation; the separate F2 payer result
retains its displayed distinction.

## New primitive facades: statement audit and realisers

The files are keyed by their existing trust row, under `lean/refine/contracts/`:

- `RuntimeCpi_S2TrustedSdkBorrow_ownerCopy6.lean`: `ownerCopyState6` and
  `ownerCopyFrame6`. Pool trust-map item **63**, emitted external
  `AspisX2.account_write.invoke_signed_copy_owner_and_account_v1`, read-back
  form 4, maps to RuntimeCpi + S2TrustedSdkBorrow. `owner_index` and copy index
  are kept separate. Pinned Rust `programs/aspis-pool/src/account_write.rs:133–156`
  performs one invoke_signed, propagates errors, borrows the named copy index
  and returns the owner/lamports/data after the call. AS8I derives actual copy
  index 1. No returned owner-of-payer property is needed by F3.
- `RuntimeCpi_S2TrustedSdkBorrow_unsignedCopyFrame6.lean`: trust-map items
  **60/61**, invoke_copy_v1/invoke_copy_two_v1, same read-back form-4 row.
  Both wrappers first perform one invoke and then read copies; the returned
  copies do not mutate any account. The nonwritable frame is the existing
  RuntimeCpi footprint, now displayed for these unsigned wrappers. AS8D’s
  successful source call, exact infos, and copy indices 0 and 2 are derived.
- `SdkInstructionBuilders_unseededWritable6.lean`: trust-map items **50/55/52**
  (create_account/allocate/assign), SdkInstructionBuilders. `Cargo.lock` at
  `25693841f3e` pins **solana-system-interface 1.0.0**, checksum
  `94d7c18cb1a91c6be5f5a8ac9276a1d7c737e39a21beba9ea710ab4b9c63bc90`.
  Its `src/instruction.rs:406` creates only payer and target writable metas;
  `:621` assign and `:1013` allocate create only the target writable meta.
  These concrete source bodies were inspected read-only; file hash and the
  pinned read-back source hash are in FINAL. These are subset footprints,
  not a handler-specific exclusion contract.

The original RuntimeCpi wording (STATE-REKEY trust record and
`contracts/RuntimeCpi_poolSystem.lean`) fixes writable/read-only refresh,
key/flag stability, copying refreshed fields and the successive-predecessor
clause. These facades project that existing row. Their source files remain in
`contracts/`; X21 objects use the same flat module aliases as the accepted
EntryOwner/RuntimePoolNestedOutcome15 packaging, avoiding contracts-directory
shadowing. No read-only overlay is changed.

## Theorem ledger

Every row’s full elaborated statement, exact source/proof and final audit is
in STATEMENTS. Local domains are not silently promoted to whole-frame claims.

| Theorem | File:line | Claim and limit |
| --- | --- | --- |
| `all_source_bounds6` | `AspisStateRawBounds6.lean:19` | Source/physical composition. All four successful computed source handler logs satisfy AllWriteBounds9 on the SAME u/s/v/w/before. ASQ8 applies terminal_computed_write_bounds9 unchanged. Not F4/F5 marker preservation. |
| `f3_same_frame6` | `AspisStateRawBounds6.lean:74` | Conditional raw-frame refinement. Selects inputs/success/log from one complete raw successful Pool frame, obtains its endpoint once from RuntimeFaithfulPool6, proves all WRITE predecessor bounds and exact suffix equations. No observation-carrier bridge, raw-CPI exactness, or independent source-success input. Not a security, deployment, or old-marker preservation theorem. |
| `checkpoint_length6` | `AspisStateRawCheckpoint6.lean:16` | Local source/physical refinement. Round-5 checkpoint join specialized without a post-creation SDK premise: absent-copy log is derived empty, present copy uses the final CPI read-back. Does not itself frame the master. |
| `checkpoint_master_frame6` | `AspisStateRawCheckpoint6.lean:88` | Local source/physical refinement. Source uniqueness and exact payer/checkpoint indices frame the master across optional checkpoint creation. No whole-handler preservation input. |
| `checkpoint_computed_bounds6` | `AspisStateRawCheckpointJoin6.lean:32` | Source/physical refinement. Composes derived checkpoint length, master read and creation frame into both ordered AS8C WRITE predecessor bounds. No stage borrow or copied-length equation is assumed. |
| `prepared_copy_length6` | `AspisStateRawDeposit6.lean:13` | Local source/physical refinement. Successful AS8D preparation’s some length equals the selected created page’s physical post-creation length, in genesis and rollover. Does not alone cross settlement. |
| `prepared_frame6` | `AspisStateRawDeposit6.lean:61` | Local source/physical refinement. Preparation frames master/lane prefix accounts and gives empty calls for absent created length, using source indices and uniqueness. No old-marker target exclusion. |
| `deposit_plan_prefix6` | `AspisStateRawDeposit6.lean:117` | Local source-helper theorem. Successful emitted deposit planning makes every account before token_start nonwritable in the actual transfer instruction. No writable-disjointness assumption. |
| `deposit_plan_unique6` | `AspisStateRawDeposit6.lean:141` | Local source-helper theorem. Successful deposit planning supplies the emitted require_unique_accounts success. No physical preservation claim. |
| `selected_page_prefix6` | `AspisStateRawDeposit6.lean:152` | Local source-helper theorem. Successful page selection puts the selected page before token_start and token_start at least 2, including all modes. No guessed range or wrapping-width premise. |
| `deposit_settlement_frame6` | `AspisStateRawDeposit6.lean:170` | Source/physical refinement. The actual unsigned copy-two settlement preserves every indexed prefix account on its real pre-settlement fold, retaining the initial log. Writable set is derived from the accepted source plan. |
| `deposit_stage_lengths6` | `AspisStateRawDepositBounds6.lean:9` | Generic local composition lemma. Given displayed local lane/page length equations, checks lane plus every root-page variant, threading both AppendOne WRITEs. These local equations are discharged by deposit_computed_bounds6; they are not root assumptions. |
| `deposit_computed_bounds6` | `AspisStateRawDepositJoin6.lean:32` | Source/physical refinement. Derives preparation length, settlement transport, lane/page reads and every AS8D WRITE predecessor bound from handler success and root-entry borrow only. Covers OneRootPrefix, TwoRootPrefix and both AppendOne WRITEs. |
| `pda_frame6` | `AspisStateRawFrames6.lean:8` | Local source/physical helper. Unseeded non-copy creation frames every key outside payer and target. No owner, balance, or creation-success premise is invented. |
| `pda_copy_frame6` | `AspisStateRawFrames6.lean:60` | Local source/physical helper. Unseeded copy creation frames every key outside payer and target. Does not assert raw child/log bijection. |
| `lane_retained6` | `AspisStateRawInitialize6.lean:19` | Local source/physical helper. For arbitrary lane < 8, a returned copy is visible at that lane’s endpoint; other indexed nonpayer/nonlane accounts are framed; absent copy gives unchanged log. Does not alone cover later lanes. |
| `initialize_computed_bounds6` | `AspisStateRawInitializeBounds6.lean:32` | Source/physical refinement. Every master and eight lane WRITE in the computed AS8I handler satisfies AllWriteBounds9 at its ordered physical predecessor. No intermediate-state SDK row or physical-length equation is assumed. |
| `initialize_retained_copies6` | `AspisStateRawInitializeJoin6.lean:72` | Source/physical refinement. At the final AS8I creation/vault endpoint, each of all nine slots is exactly its retained AccountCopy, or exactly the original physical account when no copy was made. Derives transport through later lane creations and vault initialization. No retained-copy premise. |
| `owner_copy_endpoint6` | `AspisStateRawRetained6.lean:15` | Local source/physical helper. Returned owner-and-account wrapper copy equals the target at its final signed CPI post-state, retaining the entire initial log. Does not transport through later calls. |
| `raw_invoke6` | `AspisStateRawRetained6.lean:58` | Local emitted-source helper. Unwraps the concrete Solana runtime method to the corresponding opaque external evaluation. No callee semantics, copied-state equality, or footprint is inferred without its separate named contract. |
| `raw_invoke_signed6` | `AspisStateRawRetained6.lean:68` | Local emitted-source helper. Unwraps the concrete Solana runtime method to the corresponding opaque external evaluation. No callee semantics, copied-state equality, or footprint is inferred without its separate named contract. |
| `raw_invoke_copy_v16` | `AspisStateRawRetained6.lean:78` | Local emitted-source helper. Unwraps the concrete Solana runtime method to the corresponding opaque external evaluation. No callee semantics, copied-state equality, or footprint is inferred without its separate named contract. |
| `raw_invoke_copy_two_v16` | `AspisStateRawRetained6.lean:88` | Local emitted-source helper. Unwraps the concrete Solana runtime method to the corresponding opaque external evaluation. No callee semantics, copied-state equality, or footprint is inferred without its separate named contract. |
| `raw_invoke_signed_copy_v16` | `AspisStateRawRetained6.lean:98` | Local emitted-source helper. Unwraps the concrete Solana runtime method to the corresponding opaque external evaluation. No callee semantics, copied-state equality, or footprint is inferred without its separate named contract. |
| `raw_invoke_signed_copy_owner_and_account_v16` | `AspisStateRawRetained6.lean:108` | Local emitted-source helper. Unwraps the concrete Solana runtime method to the corresponding opaque external evaluation. No callee semantics, copied-state equality, or footprint is inferred without its separate named contract. |
| `continued6` | `AspisStateRawRetained6.lean:118` | Generic mathematical helper. A successful Continue branch identifies its underlying Result.Ok payload. No runtime behavior or WRITE claim. |
| `owner_copy_frame6` | `AspisStateRawRetained6.lean:134` | Local source/physical helper. All three unseeded creation branches preserve keys outside payer and target. Exclusions are local domains, discharged by source uniqueness in AS8I. |
| `vault_frame6` | `AspisStateRawVaultFrame6.lean:10` | Local source/physical helper. The actual vault creation and InitializeAccount3 suffix frame every key outside payer and vault, including the InitializedEmpty branch. Does not establish vault solvency. |

## Validation and unchanged evidence

[COMPILES](STATE-RAW-ROUND6-COMPILES.json) retains **all 66** focused attempts,
including failed snapshots and warning-bearing intermediates. [FINAL](STATE-RAW-ROUND6-FINAL.json)
selects **16 byte-matching, exit-0, warning/error-free final modules**. All final
proofs use default heartbeat/recursion limits. Each receipt contains exact
command/LEAN_PATH, source snapshot/SHA256, source revision baseline, exit,
wall time, peak RSS, swaps, scope admission, cgroup peak/limits/events and stdout.
The 28 defining-module axiom audits and one signature/contract printing module
are collected; no accepted prior theorem gate or full manifest was replayed.
One no-theorem facade source was accidentally compiled twice unchanged
(`1794995562426242000` and `1794995774729702000`, SHA256
`617e299509167edc9b9e305399f74a29219ac35cf20fbc14384ec2810223493c`).
Both receipts are retained; the duplicate was unnecessary and is explicitly
counted in REUSE. The final facade has its corrected documentation and its
own exact-source receipt. No further unchanged repeat was launched.

Compilation revision baseline was `88a45f1c06215ff614332905cd3b9cb548ce8560`,
the merge of origin/future-version performed before proof work. Its message-only
amendment is `ddf29b875e07cb80a9a6dd9abc03665162076870`; both source trees are
`29aaa7d82b16944274756a963e4c5bbd62ea2adb`. Receipts retain the actual original
baseline plus exact new-source snapshot/hash. The committed new files match
those snapshots. No Lean source/environment changed in that message amendment.

Each attempt is `STATE-RAW-r6-<module stem>-<suffix below>`; every table row has
exit **0**, swaps **0**, MemoryHigh **6 GiB**, MemoryMax **8 GiB**,
MemorySwapMax **0**, serial `FV_CAP_G=8 bash W/fv_slot.sh <attempt> 60`, and
`lean -j1 -M7000 -DElab.async=false`. HOLD was checked immediately before every
launch. Aggregate host admission is in each receipt; no memory cap was raised.

| Target | Final suffix | Wall | Peak RSS KiB |
| --- | --- | ---: | ---: |
| AspisStateRawAudit6.lean | 1794995744440300000 | 0:02.71 | 4691648 |
| AspisStateRawBounds6.lean | 1794995661717444000 | 0:02.89 | 4698972 |
| AspisStateRawCheckpoint6.lean | 1794995176553649000 | 0:03.88 | 4719132 |
| AspisStateRawCheckpointJoin6.lean | 1794995613637658000 | 0:04.46 | 4728344 |
| AspisStateRawDeposit6.lean | 1794994673585220000 | 0:08.14 | 4794832 |
| AspisStateRawDepositBounds6.lean | 1794994827692431000 | 0:03.39 | 4707140 |
| AspisStateRawDepositJoin6.lean | 1794996177853153000 | 0:03.76 | 4723844 |
| AspisStateRawFrames6.lean | 1794990353011608000 | 0:35.31 | 5024004 |
| AspisStateRawInitialize6.lean | 1794994547064584000 | 0:03.58 | 4729272 |
| AspisStateRawInitializeBounds6.lean | 1794995608269576000 | 0:04.38 | 4729744 |
| AspisStateRawInitializeJoin6.lean | 1794995592317051000 | 0:15.02 | 4899604 |
| AspisStateRawRetained6.lean | 1794996412592494000 | 0:16.45 | 5030440 |
| AspisStateRawVaultFrame6.lean | 1794994587049530000 | 0:02.72 | 4707824 |
| RuntimeCpi_S2TrustedSdkBorrow_ownerCopy6.lean | 1794996297099824000 | 0:02.69 | 4679500 |
| RuntimeCpi_S2TrustedSdkBorrow_unsignedCopyFrame6.lean | 1794995778062440000 | 0:02.52 | 4684732 |
| SdkInstructionBuilders_unseededWritable6.lean | 1794995569440742000 | 0:02.66 | 4680972 |

The initial broad AS8I source inversion hit the default 200,000-heartbeat
limit (attempts `1794994724741355000` and `1794994789279484000`). One bounded
800,000-heartbeat diagnostic, `1794994843736685000`, timed out at 60 seconds,
exit 124, peak RSS **5,016,684 KiB**, swaps 0; its snapshot is retained as a
failure, not evidence. No memory limit was raised. That inversion was replaced
by explicit bind-by-bind source decomposition, keeping each of the eight
runtimes named, rather than repeatedly expanding the nested continuation.
The final aggregation is **15.02 seconds / 4,899,604 KiB** with default proof
limits. No further unchanged timeout retry occurred. A signature printer’s
unsupported option was corrected; final `pp.deepTerms true` merely exposes
full signatures and changes no proof resource limit.

The path is the required X21 order: `W/state-rekey/objs-x21`,
`W/p0/rekey/objs-x21`, `W/p0/vault/objs-x21`, `W/p0/vcons/objs-x21` (read-only),
then the lane’s fresh-environment `W/p0/sraw/objs-x21`, then
`env/x21/lean_path_joint.txt`’s `x21env/joint/out` and library roots. Pin
**25693841f3e**, Pool emission **4d5140e0925**. [REUSE](STATE-RAW-ROUND6-REUSE.json)
freshly verifies **1,436** inherited source/object fingerprints, including
round-5 dependencies and the X21 emission, and records all 16 new object
paths/resolutions/hashes. Lane footprint is **178,352 KiB**, below 3 GB. No
object tree was copied, no retired X20 overlay was added, and replaced own
objects were retained in quarantine. This is focused cached validation, not a
coherent full release replay.

Reused, not rerun: STATE r1 terminal_admission; r2 terminal_marker_last_write;
r6 RuntimeFaithfulPool6/RuntimeAtomic6 and failed-transaction preservation;
r7 verifier-CPI fold; r9 marker_address_is_seeded9 and terminal_computed_write_bounds9;
r10 adopted funding clause; r11 payer exclusion, AS8I vault exclusion and
EntryOwner bridges. Cite [STATE-REKEY-X21](STATE-REKEY-X21-20261117/README.md),
its [round-2 terminal-bounds receipts](STATE-REKEY-X21-20261117/round2/COMPILES.json)
and [STATE round-11 receipts](STATE-ROUND11-COMPILES.json). The earlier
STATE-ROUND1–11 scope records remain unchanged; no prior local helper is
relabelled as old-marker preservation.

P1-ACC’s `AspisRefine.State.MarkerOwner35.root_marker_size`,
`AspisMarkerOwner35X21.lean:15`, remains the proved exit Pool-owner **and 208**
conjunction, receipt `P1-ACC-r36-marker-x21-1` in
[P1-ACC round 36](P1-ACC-ROUND36-COMPILES.json). No new premise replaces it.
Reuse NULLIFIER rounds 1–3 / `PublishedNullifier.returned_nullifier_model`
and ADOPTED NULLIFIER-BIND-1 (Poseidon2 CR); these are not needed for F3’s numeric
bounds. Reuse VAULT-CONS rounds 13–17’s same raw-trace method and
`Sequence17.committed_sequence_solvency17`, receipt
`VAULT-CONS-r17-sequence-01`, on its unchanged CONFIG domain. Their eventual
STATE/nullifier/solvency composition still has to share the same roots and
finite committed sequence; F3 alone does not establish that composition.

Landing review: [ROUND6-LANDING](STATE-RAW-ROUND6-LANDING.txt),
`python3 -I /Users/dominic/aspis-lead-infra/review_landing.py HEAD origin/future-version`.
Pool-dependent credit has exact X21 receipts. Review output is evidence
consistency checking, not a release proof.

**Out of scope: RR; privacy; the deployment observation.** No Rust/SBF build,
wallet/key operation, key cleanup, deployment or external messaging occurred.

Handoff: proved the ONE F3 deliverable conditionally on the listed adopted
primitive/compiler/runtime boundaries: AS8I retained-copy transport, AS8D
settlement transport, AS8C’s root-entry join, and one raw-frame composition
with exact WRITE predecessors, reusing ASQ8. Validated 16 clean X21 modules,
28 mapped axiom audits and 1,436 unchanged fingerprints; all failed attempts
retained. F3 has no remaining proof-composition blocker. **Next deliverable:
F4 target exclusions**. F5 marker induction, codec/nonzero/address binding and
the same-sequence STATE/NULLIFIER/VAULT security join remain open.

Status: target not yet established.
