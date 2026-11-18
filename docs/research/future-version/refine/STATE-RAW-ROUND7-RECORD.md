# STATE-RAW round 7 — F4 WRITE target exclusions

18 November 2026. ONE deliverable: **F4 is proved conditionally on the named
adopted boundaries, for AS8I, AS8C, AS8D and ASQ8 on the SAME raw frame**.
F5 and the full STATE/security target remain open.

Merged `origin/future-version` first, fast-forward from `5999053b2f3` to
`54e927208ef944095a758bc249661c869e40519e`. Read the round-6 lead acceptance,
STATE rounds 1–11/round-11 remaining statements, NULLIFIER rounds 1–3,
VAULT-CONS rounds 13–17 and the actual P1-ACC owner/208 conjunction. Only new
Lean/evidence files are added; the main lane record is appended as requested.

## Principal statement and its exact domain

`AspisRefine.State.RawTargets7.f4_same_frame7`,
[AspisStateRawTargets7.lean:36](../lean/refine/AspisStateRawTargets7.lean#L36),
takes the SAME `Execution21.call ix accounts signers before after true body`,
complete raw trace, outcome, endpoint and primitive interpretations as F3.
It reuses `RawBounds6.f3_same_frame6` rather than rebuilding its proof.
Source success, handler kind and log come from that raw frame; they are not
independently supplied root premises. Its conclusion retains:

```lean
exec ix before = some after ∧
∃ kind log,
  processTrace5 pool accounts ix.data.slice [] = .ok (.Ok (),log) ∧
  SourceLog solana pool accounts kind log ∧
  after = fold u s v w before log ∧ AllWriteBounds9 u s v w before log ∧
  ∀ prior tail account start stop bytes answer,
    log = prior ++ .WRITE account start stop bytes answer :: tail →
    ∀ marker, ExistingMarker8 pool before marker →
      account.key ≠ marker ∧
      w account start stop bytes (fold u s v w before prior) marker =
        fold u s v w before prior marker ∧
      after = fold u s v w
        (w account start stop bytes (fold u s v w before prior)) tail
```

This covers every ordered WRITE, including BOTH AppendOne WRITEs. The key
exclusion is proved from actual entry admission/type checks. Keys remain the
same at all source-fold predecessors, so this exclusion can be applied at
F3's exact `fold ... before prior` WITHOUT assuming that every prefix preserves
the marker. The WRITE boundary then proves full AccountCopy equality across
that primitive at precisely this predecessor. No entry byte length is
substituted for the actual WRITE-predecessor length.

The selected old-marker domain is slightly broader than the requested one:
`ExistingMarker8` is Pool-owned/nonzero, exactly 208 bytes, with an emitted
successful marker decode. `RawDesign1.Recorded1 pool before marker nf` adds
that the decoded payload has nullifier `nf`. Literally forgetting the last
conjunct gives `ExistingMarker8`: if the Recorded witness is
`⟨occupied,size,payload,decoded,nullifierEq⟩`, use
`⟨occupied,size,payload,decoded⟩`. Hence the result applies to EVERY earlier
withdrawal's Recorded1 marker still present at this frame entry, regardless
of its nullifier. It does not assume a PDA address or marker persistence as
part of this domain. The unchanged round-1 object is not imported/recompiled;
its definition and the existing `ExistingMarker8` definition are cited.

ASQ8's selected newly consumed marker is NOT an old Recorded1 marker:
its actual classifier rejects Occupied at entry. The theorem includes its
required final 208-byte WRITE and proves that its key differs from every old
marker; it does not forbid writing the new selected account. This is stronger
than allowing an exception that might accidentally include an old marker.
There is no earlier-withdrawal provenance assumption hidden in a structure.

Full elaborated signatures without ellipses, exact sources/proofs and line
locations for all **22** theorems are in
[STATEMENTS](STATE-RAW-ROUND7-STATEMENTS.md). The final audit module only prints
these declarations and the marker/fold/EntryOwner definitions; it adds no theorem.

## Source target sets and why each is excluded

| Handler / actual target | Source-derived exclusion |
| --- | --- |
| AS8I master 0 and lanes 1–8 | `initialize_plan_safe7` inverts the successful planner's nine fresh-account checks, including each `plan_initialize_lane_v1`; `initialize_targets7` joins them to the exact nine-WRITE log by source slot/index equations. Every fresh planner rejects an old Pool-owned nonzero marker. No created-copy size or alias premise is needed. |
| AS8C checkpoint 9 | `checkpoint_target_safe7` uses the planner's actual fresh-account check; `checkpoint_targets7` joins the same indexed account to its first WRITE. Its 192-byte image fitting into 208 bytes is NOT used as an exclusion. |
| AS8C master 0 | The successful source read/range check requires at least 384 bytes. The entry SDK read reconstructs that actual account's bytes; 208 cannot satisfy the check. |
| AS8D lane 1 | `deposit_lane_safe7` derives from its successful WRITE-stage range check that the actual lane can hold the full 768-byte next-lane image. The source read at the entry SDK boundary excludes a 208-byte old marker. |
| AS8D selected page 2 or 3 | `deposit_page_safe7` covers ExistingSamePage, FreshGenesis and FreshRollover. Accepted existing pages go through `validate_lane_current_page`, whose borrowed image passes the exact 8256-byte format check; fresh branches go through `plan_fresh_program_pda`. `prepared_deposit_page_index` and `deposit_page_write_index` join THIS selected account to all its actual WRITEs. |
| ASQ8 lane 2 | `terminal_lane_safe7` uses the actual successful 768-byte next-lane WRITE guard, with the actual indexed lane/read, not a guessed target list. |
| ASQ8 selected page 3 or 4 | `terminal_page_safe7` inverts the actual spend-layout planner. Genesis/rollover require a zeroed program page; existing-page branches require the exact page validator. `terminal_page_selected_index` joins THIS layout-selected page to its WRITE(s). |
| ASQ8 selected marker 4 or 5 | `prepare_marker_safe_seeded7` retains the actual root index, planner/classifier and seeded-address provenance. The classifier rejects an old occupied marker. `terminal_targets7` joins the SAME account to the final WRITE using `terminal_log_ranges`. |

`all_source_targets7` cases only on the existing SourceLog constructors and
composes these results. The source write simulations
`initializeWrites_simulation`, `checkpointWrites_simulation`,
`depositWrites_simulation` and terminal/root simulations remain unchanged;
the existing log-range/source-fact theorems retain their exact target sets.
CPIs and the verifier entry cannot masquerade as WRITEs: their constructors
are eliminated from the computed prefix membership cases.

Address correction retained from STATE r9: `marker_address_is_seeded9` proves
`Pubkey.create_with_seed(master,text,program)`, not that the marker is an
off-curve PDA. `planned_marker_safe_seeded7` APPLIES that theorem to the actual
successful marker-address computation and retains the emitted key-comparison
check. `prepare_marker_safe_seeded7` carries this provenance to the actual
selected marker used by `terminal_targets7`. Freshness/type/byte checks prove
the exclusions; seeded provenance is not misused as a key-disjointness or
non-signing theorem. No address-injectivity, signature impossibility or new
collision-resistance premise is introduced.

## Every hypothesis

The literal complete binder inventory is in STATEMENTS, including every
local helper. The following accounts for all assertion premises.

| Binder(s) | Justification / exact scope |
| --- | --- |
| `program` | Selected-frame domain `ix.program_id = pool`, exactly as F3 and the brief. |
| `complete` | ADOPTED RUNTIME-CUSTODY21 `traceComplete6 writes exec root root` on the SAME raw call; no second observation carrier. |
| `outcome` | ADOPTED compiler/translation-class instance `RuntimePoolOutcome3`. Reuse the landed F2-R3A 354/354 emission/ELF measurement at pin 25693841f3e; no fresh measurement is claimed. |
| `faithful` | ADOPTED RuntimeFaithfulPool6 on the SAME accounts/bytes/u/s/v/w/raw frame. F3 supplies the endpoint once; no extra endpoint or raw-child/source-list equality is assumed. |
| `eqRow`, `clone` | ADOPTED SdkTypeModels Pubkey equality and S2TrustedSdkBorrow clone identity. Clone is retained through F3; equality is also used by the fresh-planner/source checks. |
| `builders`, `metas`, `createMeta`, `allocateMeta`, `assignMeta`, `transfer` | Unchanged ADOPTED SdkInstructionBuilders forward footprints/account-meta clauses, retained through F3. Exact primitive definitions/trust rows are in the accepted round-6 record/statements. |
| `createExecute`, `createBoundary`, `createFrame`, `createVisible` | Unchanged ADOPTED RuntimeCpi + S2TrustedSdkBorrow signed copy-one semantics, frame and refreshed-copy row, SAME signed interpretation as F3. |
| `u`, `s`, `v`, `w`, `ur`, `sr`, `ownerFrame`, `ownerVisible`, `unsignedCopy` | Arbitrary primitive meanings plus the unchanged ADOPTED unsigned/signed frames and owner/unsigned-wrapper projections used by F3. No handler preservation clause is added. |
| `invoke`, `verifierBoundary`, `verifierFrame` | Unchanged ADOPTED RuntimeCpi/RuntimeReturnData verifier boundary and readonly frame, retained through F3's ASQ8 bounds. |
| `tokenExecute`, `tokenBoundary`, `tokenFrame` | Unchanged ADOPTED RuntimeCpi/S2TrustedSdkBorrow signed copy-two evaluation/frame, retained through F3's ASQ8 case. SPL-LEGACY-EXEC21 remains adopted; no token amount assumption is added for this WRITE-only item. |
| `writeBoundary` | ADOPTED AccountWriteBoundary.poolWriteData. F3 first supplies numeric bounds at the exact prefix, then F4 applies its non-target full-AccountCopy frame. |
| `borrow` | ADOPTED S2TrustedSdkBorrow.poolTryBorrowDataBytes at the ONE frame entry `before`. No SDK snapshot at all arbitrary predecessors is added. Fresh/planner/typed entry-read checks identify source targets independently of later state; the physical WRITE bounds still use the actual predecessor. |
| `entryOwner` | ADOPTED EntryOwner on THIS accounts slice and THIS raw call. The unchanged `Initialize11.entry_owner_compat11` gives local `owners : EntryOwner8 accounts before`. No local owner equation is assumed separately at the raw theorem. |
| `systemId` | Exact selected SDK identity observation `solana_sdk_ids.system_program.id = .ok system`, the existing SdkProgramIds/source domain used by F2 and the source-fact tools. This is not Pool/System inequality. F4 needs no such inequality; the separate F2 funding/payer case retains it. |
| `marker` / `old` | Selected-account domain: any existing decoded, nonzero, Pool-owned 208-byte marker at raw frame entry. In particular every Recorded1 marker qualifies by forgetting only its nullifier equality. No pre-assumed preservation or target exclusion. |
| `h`, `accepted`, `owner`, `owners`, `read`, `fit`, `range`, `large`, `size`, `input`, `source`, `member`, `split`, etc. in local helpers | Displayed source evaluations, entry-owner instances, numeric/type domains or log positions. Raw composition derives source/log membership, input indices and helper checks; F3 derives all physical bounds. Local owner/fit premises are not additional raw-root inputs. `page_208_rejected7` is a local source-helper rejection lemma on the entire 208-byte domain. |
| Remaining typed parameters | Arbitrary keys, states, instruction/account slices, byte arrays, source runtime values, logs and indices. They assert no execution or marker fact. |

`Safe7` and `Seeded7` are output predicates, not fields of a new execution
structure or assumed all-handler invariant. No new contract, trust kind,
axiom, PlatformWord64, cryptographic assumption, source/emission/model edit,
RuntimeCpiExact13 or observation-carrier transport is used. The page-size
calculation is a small symbolic constant proof covering BOTH platform widths
via the library's `System.Platform.numBits_eq`; it assumes neither width.
RuntimeAtomic6, System funding-owner and RuntimeOwnerChange8 keep their
owner-adopted status. This successful WRITE-only result does not need their
new instances and does not discharge F5's CPI composition.

## Reused evidence and remaining boundary

Reuse accepted STATE r1 admission, r2 terminal_marker_last_write, r6
RuntimeFaithfulPool6/RuntimeAtomic6 and failed preservation, r7 verifier fold,
r9 seeded address/terminal_computed_write_bounds9, r10 adopted funding clause,
and r11 payer/AS8I vault/EntryOwner bridges. Cite
[STATE-REKEY-X21](STATE-REKEY-X21-20261117/README.md), its
[terminal-bounds follow-up](STATE-REKEY-X21-20261117/round2/COMPILES.json),
[STATE r11 compiles](STATE-ROUND11-COMPILES.json), and
[STATE-RAW r6](STATE-RAW-ROUND6-FINAL.json). None was rerun.

P1-ACC `AspisRefine.State.MarkerOwner35.root_marker_size` in
`AspisMarkerOwner35X21.lean` is the exit owner AND 208 conjunction, receipt
`P1-ACC-r36-marker-x21-1`; it is not an old-marker preservation premise.
NULLIFIER rounds 1–3/`returned_nullifier_model` and adopted NULLIFIER-BIND-1
(Poseidon2 CR), and VAULT-CONS
`Sequence17.committed_sequence_solvency17` in `AspisVaultSequenceSolvency17`,
receipt `VAULT-CONS-r17-sequence-01`, are reused unchanged. This item neither
re-proves them nor silently derives the full sequence security conjunction.

F4 proves direct WRITE target exclusion plus primitive frame effects.
It does not prove that ALL System/Token/verifier operations preserve every
old marker, nor fold all handlers to an old-marker root/sequence invariant.
That is exactly F5, the next deliverable. New marker codec/nonzero/nullifier
and authenticated same-scope joins, sequence induction and the full security
composition remain separate obligations. No target has been weakened.

## X21 focused validation

[COMPILES](STATE-RAW-ROUND7-COMPILES.json) retains all **21 distinct snapshots**,
including source failures and warning-bearing intermediates. **Zero duplicate
source compiles** occurred; the new runner also refuses an unchanged-source
compile. The checkpoint prototype exhausted default heartbeats while inferring
a large existential from the source context; the replacement names the ACTUAL
planner application syntactically and applies the small admission lemma. No
limits were raised. Other failed attempts are retained as failed elaborations,
not promoted to passing axiom audits. No memory kill or full gate replay.

**9 final exact-source modules**, clean exit 0, no warnings/errors;
**22 final axiom audits / 72 individually mapped pinned externals** in
[AXIOMS](STATE-RAW-ROUND7-AXIOMS.json), only those externals plus
propext/Classical.choice/Quot.sound. No forbidden/unmapped final axiom.
[FINAL](STATE-RAW-ROUND7-FINAL.json) indexes exact source hashes and receipt
attempts; COMPILES retains commands, source snapshots/revision, stdout/stderr,
wall/RSS/swap, cgroup limits and expanded LEAN_PATH for EVERY launch.

| Final module | Wall | Peak RSS KiB | Swap |
| --- | ---: | ---: | ---: |
| `AspisStateRawTargetAudit7` | 0:02.38 | 4699692 | 0 |
| `AspisStateRawTargetChecks7` | 0:03.25 | 4722060 | 0 |
| `AspisStateRawTargetDeposit7` | 0:02.91 | 4725776 | 0 |
| `AspisStateRawTargetInitialize7` | 0:05.25 | 4756460 | 0 |
| `AspisStateRawTargetMarker7` | 0:02.98 | 4721704 | 0 |
| `AspisStateRawTargetPlans7` | 0:10.47 | 4888336 | 0 |
| `AspisStateRawTargetStages7` | 0:04.17 | 4745892 | 0 |
| `AspisStateRawTargetTerminal7` | 0:02.54 | 4713140 | 0 |
| `AspisStateRawTargets7` | 0:02.62 | 4707632 | 0 |

Each compile checked HOLD absent immediately beforehand and ran serially
through `FV_CAP_G=8 bash W/fv_slot.sh`, per-module `lean -j1 -M7000
-DElab.async=false`, MemoryHigh 6 GiB / MemoryMax 8 GiB / MemorySwapMax 0.
No concurrent lane scope, heavy Rust gate, Aeneas/SBF build or package replay.
The four read-only X21 overlays precede the lane's fresh-environment overlay:
`W/state-rekey/objs-x21`, `W/p0/rekey/objs-x21`, `W/p0/vault/objs-x21`,
`W/p0/vcons/objs-x21`, `W/p0/sraw/objs-x21`, then `env/x21/lean_path_joint.txt`
(`x21env/joint/out` before its pinned dependency roots). No retired object root.

[REUSE](STATE-RAW-ROUND7-REUSE.json) verifies **1,452** unchanged inherited
source/object fingerprints, including the exact X21 emissions and the
accepted F3 objects, and records all nine new object fingerprints.
Lane disk footprint: 194,848 KiB, below 3 GB. Pin **25693841f3e**, Pool emission
**4d5140e0925**. Pool Funs SHA256
`610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc`;
Types SHA256 `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`.
These supersede the older common-brief Pool hashes. Historical missing
`design-02.olean` stays unneeded, as in rounds 3–6; it was not recompiled.
This is focused cached validation, not a coherent release replay.

Landing review: [LANDING](STATE-RAW-ROUND7-LANDING.txt),
`python3 -I /Users/dominic/aspis-lead-infra/review_landing.py HEAD origin/future-version`.
Pool-dependent credit is supported by exact X21 receipts.

**Out of scope: RR; privacy; the deployment observation.** No wallet/key,
key cleanup, deployment, external messaging or Rust/emission/model change occurred.

Handoff: established F4 for AS8I/AS8C/AS8D/ASQ8 at F3's SAME exact ordered
predecessors, including ASQ8's admitted fresh marker and both AppendOne
WRITEs. Retained only the named adopted primitive/runtime rows, EntryOwner,
the selected SDK identity and the old-marker domain. Ran nine clean focused
X21 compiles/22 audits; reused accepted gates and 1,452 fingerprints; zero
unchanged source compiles. No F4 composition blocker remains. Next is F5,
all-handler preservation, followed by the marker/sequence joins.

Status: target not yet established.
