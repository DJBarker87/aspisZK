# STATE-RAW round 11 — F8 sequence induction and no-reselection

18 November 2026. **Status: target not yet established.**

The ONE delivered item is F8. This is a conditional raw source/runtime
refinement composition, not a model-only uniqueness lemma or a deployment
instance. No F9 NULLIFIER join is claimed. No new execution carrier, runtime
contract, cryptographic assumption, model, Rust or emission change is added.
The branch merged origin/future-version first, fast-forward from 186833d912e
to edab8624f4842c337cd0eefdf310896447d1c8f3.

## Exact claim and proof ledger

All declarations use namespace `AspisRefine.State.RawSequence11`.
[STATEMENTS](STATE-RAW-ROUND11-STATEMENTS.md) contains the full statements,
exact source/proofs and file:line ledger. [COMPILES](STATE-RAW-ROUND11-COMPILES.json)
contains every source snapshot, command, revision, source hash and receipt.

| Declaration | Source | Established / limits |
| --- | --- | --- |
| `root_step11` | `AspisStateRawSequence11.lean:79` | Applies F5 to successful Pool roots and F7 to foreign roots on the same complete raw tree; derives old-record preservation and F6 admission/new-record outputs. Does not expand a successful Pool body's raw children. |
| `empty_interval11` | `AspisStateRawInduction11.lean:32` | Pure helper: empty list of effective committed roots under derived field preservation. Only internal composition, not a new operational row. |
| `compose_interval11` | `AspisStateRawInduction11.lean:39` | Pure composition of two proved interval results. Cross-position no-reselection follows because left withdrawals are recorded at the shared boundary and right admission excludes them. Its input interval facts are intermediate proof results, never execution hypotheses of F8. |
| `root_interval11` | `AspisStateRawInduction11.lean:62` | Derives singleton interval from primitive rows and F5/F6/F7. Contradiction is `¬ Occupied` from admission versus `Recorded1.1` from the incoming marker. |
| `roots_induction11` | `AspisStateRawInduction11.lean:84` | Inducts over original ordered roots and `Thread21`, retains every incoming/new record with its original nullifier, immediate post-write records, incoming-marker exclusion and positional `List.Pairwise`. |
| `committed_induction11` | `AspisStateRawInduction11.lean:110` | Inducts over `ObservedTransaction13` and `Transactions13`, consumes F1 preprocessing and committed after/tentative equality. Root success/order is projected from `CommittedTrace13`; no `Root13` preservation or observation-to-source transport is used. |
| `f8_marker_safety11` | `AspisStateRawInduction11.lean:151` | Exact round-1 `MarkerSafety1`, including its nonvacuous post-write clause and positional no-reselection over `ts.flatMap (fun t => t.1.instructions)`. Additionally all these markers remain recorded at the final physical endpoint with original nullifiers. |
| `failed_interval11` | `AspisStateRawInduction11.lean:175` | Separate failed transaction preservation from ADOPTED RuntimeAtomic6, retaining original nullifier; attempted roots do not contribute committed selections. |
| `f8_from_domain11` | `AspisStateRawCommitted11.lean:15` | Specializes F8 to the EXACT round-1 `Domain1`, same roots, transactions, physical endpoints and VAULT-CONS attributed observations. No narrowing to single-root transactions or a nonempty sequence. |
| `attempts_induction11` | `AspisStateRawCommitted11.lean:41` | Threads arbitrary failed attempts among committed transactions using the SAME `ObservedTransaction13` list and physical endpoints. Only committed original roots are selected by `committedRoots11`; atomicity is consumed only in the failure branch. Gives full interval invariant and positional pairwise over effective committed positions. |

`Interval11` is an OUTPUT predicate: (1) arbitrary entry records persist,
(2) every withdrawal's record persists to the endpoint, (3) incoming records
cannot be selected, (4) each withdrawal records at its immediate exit,
(5) roots are positionally pairwise no-reselecting. Empty intervals,
concatenation and singleton/root induction prove it before transaction
induction uses it. It is not an operational premise containing the target.
Equal root values at different list positions are covered by List.Pairwise;
there is no deduplication, set quotient or no-alias condition.

## Every hypothesis and why it is allowed

Full literal binders and primitive definitions are in STATEMENTS, including
`PoolRows11` and `RootRows11`. The following is their complete interpretation.

- `writes`, `exec`, physical keys, states, lists, initial account and attributed
  observations are arbitrary typed interpretations/data, not validity claims.
  The operational instance must use the actual validator interpretations.
- `domain : Domain1 ...` is the unchanged round-1 / committed_sequence13 /
  VAULT-CONS domain: Initial11, Canonical11, token/System distinction,
  CommittedTrace13, existing TransactionEvidence16 Forall₂, Transactions13,
  initial physical image and same-root traceComplete6. F8 uses only source,
  thread and completeness; the extra vault/receipt facts are not converted
  into marker invariants. The smaller principal statement exposes those
  used projections directly.
- `distinct : pool ≠ system` is the retained F2 precondition accepted in
  rounds 8–10, not inferred from token ≠ system or a new adoption. Physical
  selected-program/deployment instantiation remains outside this result.
- `complete` is exactly `traceComplete6 writes exec r r` at every original
  root. No separate observation carrier or source-child equality is used.
- `RootRows11` branches on the actual raw successful call/program id.
  On Pool calls it existentially packages EXACTLY F5's primitive
  interpretations/rows plus F6's SDK bytes row. These are not preservation,
  freshness, admission, marker, endpoint-equality or uniqueness fields.
  The root adapter destructs the package and actually calls F5 and F6.
- Pool rows: SDK Pubkey equality/bytes, clone, unseeded writable/meta,
  create/allocate/assign-with-seed and transfer builders; creation interpreter
  and invokeSignedCopyOne boundary; unsigned/signed/verifier/write state
  interpretations; unsigned/signed frame, owner-copy frame/state,
  unsigned-copy frame, creation copy frame/state; verifier acceptance/response
  interpreter with return-data boundary and verifier frame; token interpreter,
  signedCopyTwo boundary and frame; write boundary; entry-state borrow row;
  RuntimePoolOutcome3 and RuntimeFaithfulPool6 at the SAME raw call/accounts/
  bytes; slice-array equality/inequality; SystemBuilders12; poolForeign12;
  unsigned/signed/verifier readonly rows; actual System-id equation;
  ADOPTED EntryOwner on the SAME call/accounts. All are inherited named
  adopted rows or typed interpretations already consumed by F5/F6.
  System funding-owner is consumed transitively by the accepted F5 proof,
  not replaced with a new root preservation assertion.
- Foreign rows: EXACT `RawForeign10.Rules10 pool ix.program_id root` on the
  SAME raw tree, including rawForeignWrite16, ADOPTED RuntimeOwnerChange8 at
  actual changed-owner atoms, nested height/top observations and
  RuntimePoolNestedOutcome15. The latter remains the existing named
  compiler/translation-class instance (AllocatorABICompilerSourceToELF plus
  pin-record F1/F2), with F2-R3A's cited 354/354 measurement. No claim of
  universal measured equivalence or a new trust kind.
- `success`, root order and `Thread21` are projected from CommittedTrace13's
  existing source/root-success/preprocessing domain. `Transactions13`
  supplies physical transaction threading. F1's preprocessing_recorded1
  applies to before→entry, never silently identifying fees with no effect.
- `atomic` / `failed` in the failure helpers and mixed sequence theorem are
  EXACT ADOPTED RuntimeAtomic6 and actual committed=false observation.
  They yield after=before; no successful source log or raw-child fold is
  used for a failed transaction. Mixed-sequence completeness/row evidence
  is required only for actual committed roots, not discarded attempts.
- Intermediate helper `preserve`, `left`, `right` arguments are proved
  mathematical induction outputs. They are discharged inside the public
  operational theorems, and do not survive in f8_from_domain11 or
  attempts_induction11 as new trust/target hypotheses.

No lamport constancy is claimed for markers. No global nullifier uniqueness
across different Pool/master scopes, same-note theorem, F9 returned-public
join, cryptographic probability bound or release-security conclusion follows.

## Reused accepted results and receipts

F5 `AspisStateRawPoolScope8.f5_same_frame8` (namespace RawPool8) and round-8
X21 receipts; F6 `withdrawal_selection9` / raw_selection9 / terminal_admission /
classifier_excludes_occupied and round-9 X21 receipts; F7
`RawForeign10.f7_same_trace10` receipt
`STATE-RAW-r10-AspisStateRawForeign10-1795001083468892000` as recorded in
ROUND10-COMPILES (the receipt identifier in that file is authoritative).
F1 preprocessing_recorded1 and failed_recorded1 are reused directly.

STATE r1 terminal admission; r2 last-write provenance; r6 runtime/failed
preservation; r7 verifier fold; r9 seeded address and terminal WRITE bounds;
r10 funding-owner; r11 payer/AS8I exclusion and EntryOwner bridge are reused,
with the STATE-REKEY X21 source/object receipts. Historical pending labels
are superseded by OWNER-DECISIONS-20261118 / adopted statuses in the brief.
No earlier source helper or gate is rerun.

P1-ACC `AspisMarkerOwner35X21`, `MarkerOwner35.root_marker_size` gives exit
owner AND 208, receipt `P1-ACC-r36-marker-x21-1`, consumed by F5's new-marker
endpoint. VAULT-CONS rounds 13–17 and
`AspisVaultSequenceSolvency17`, receipt `VAULT-CONS-r17-sequence-01`, supply
the existing committed domain, nested handling and solvency result; no
marker-preservation assumption is taken from them. NULLIFIER rounds 1–3 and
ADOPTED NULLIFIER-BIND-1 (Poseidon2 CR) are cited as the next join's existing
inputs, not used to bypass the physical sequence proof.

[REUSE](STATE-RAW-ROUND11-REUSE.json) freshly verifies all 1,488 inherited
fingerprints and records the three new direct objects. Read-only overlays
are, in order: W/state-rekey/objs-x21, W/p0/rekey/objs-x21,
W/p0/vault/objs-x21, W/p0/vcons/objs-x21, before the lane's X21 overlay
W/p0/sraw/objs-x21, then env/x21's x21env/joint/out. Pin 25693841f3e,
Pool emission 4d5140e0925. No retired X20 model root or old lane overlay.
Lane footprint is below 3 GB. No object tree copied or accepted gate replayed.

## Validation and remaining work

[FINAL](STATE-RAW-ROUND11-FINAL.json) gives final exact targets, attempts,
source hashes, exit status, wall time, peak RSS and swaps. All three final
modules are clean X21, zero warnings; ten `#print axioms` audits use only
logical axioms and 72 mapped pinned emitted externals. Each is listed with
its inherited trust row in [AXIOMS](STATE-RAW-ROUND11-AXIOMS.json); no unknown
or forbidden final axiom. Every launch checked HOLD, ran serially through
fv_slot with 8 GiB cap / MemorySwapMax=0 and Lean -j1 -M7000
-DElab.async=false. Source revision, literal LEAN_PATH, cgroup admission,
resource limits and stdout/stderr are retained per attempt. No memory kill,
limit raise, overlap or unchanged-source launch.

The initial adapter snapshot failed solely because a Prop-valued `if`
needed a Classical decidability instance; its failed inferred proof audit is
retained as failed evidence only. The next snapshot passed with two deprecated
simp-name warnings; changed to the current names and compiled clean. A final
source whitespace correction was checked on that changed adapter snapshot;
unchanged induction/bridge sources were not replayed. This changes no proof
content or imported declaration interface. Focused cache checks, not a coherent
release manifest replay. [LANDING](STATE-RAW-ROUND11-LANDING.txt) retains
review_landing.py output; Pool-dependent credit has exact X21 receipts.

F8 has no remaining proof blocker under its listed primitive instances and
F2 distinction. Next ONE deliverable: F9, NULLIFIER request/public/model join
on the same authenticated marker scope. Physical deployment instantiation and
broader security composition remain open. **Out of scope: RR; privacy; the
deployment observation.** No wallet/key, cleanup, deployment or messaging
operation occurred.
