# STATE-RAW round 12 — F9 and the final conditional theorem

18 November 2026. **Status: target not yet established.**

The ONE deliverable is `AspisRefine.State.RawFinal12.no_double_spend_solvency12`,
[AspisStateRawFinal12.lean](../lean/refine/AspisStateRawFinal12.lean).
It proves round 1's exact `Target1` (both marker-safety conjuncts and the unchanged
VAULT-CONS Nat-safe solvency), retention and F9 for every selected withdrawal,
and the conditional positional no-double-spend corollary on the SAME raw
committed sequence. This is a conditional source/runtime security composition,
not an unconditional release, extraction-probability, or deployed-artifact result.
No new execution carrier, cryptographic/runtime trust row, model, Rust,
emitted Lean or existing contract is introduced or changed.

Read repository AGENTS, the round-11 lead review and accepted STATE-RAW records,
STATE rounds 1–11/STATE-ROUND11-STATEMENTS, NULLIFIER rounds 1–3, VAULT-CONS
rounds 13–17 and P1-ACC's owner/208 conjunction. Merged origin/future-version
first: fast-forward `72725078594` to `0dead14e5d77cee4986f9664f1fe0be8ae686016`.
The binding pin is X21 `25693841f3e`, Pool emission `4d5140e0925`; historical
pending labels and older emission/path instructions are superseded by the brief.

## Exact proof and source ledger

[STATEMENTS](STATE-RAW-ROUND12-STATEMENTS.md) preserves every full elaborated
statement, output predicate, exact source/proof and file:line. The audit module
prints `Domain1`, `Target1`, both marker/solvency definitions, `RootRows11`,
`PoolRows11`, `TransactionEvidence16`, `ConcreteVerifierAccepts`, `Extracted`
and both binding-failure definitions. The new theorem takes no assumed
marker preservation, no-reselection, solvency, publication equality, or
same-note-to-nullifier implication.

F9 follows this exact chain:

1. `RuntimePoolOutcome3` at the raw successful `.call` supplies the computed
   processor log. The accepted ASQ8 dispatcher and `run_simulation` select
   the same source handler, loader, request and terminal verifier invocation.
   No handler-success observation is supplied independently of that root.
2. `runtime_decoded12`, `solana_decoded12`, `dispatch_decoded12` and
   `terminal_decoded12` retain the SAME invocation's attributed returned
   vector and the emitted decoder equation for `verified.authenticated.value`.
   The prior helper only retained acceptance; this refinement additionally
   follows the successful decoder/error-map branch. The existing range-wrap
   proofs and sent-request codec statements are retained unchanged.
3. Instantiate the EXISTING form-6 RuntimeCpi/RuntimeReturnData boundary with
   `verifierInvocation (ConcreteVerifierAccepts dc lc) response`. From actual
   invocation success derive concrete graph membership, both native verifier
   success equations, and the equality of that attributed vector's bytes to
   the exact 792-byte buffer in `returned_nullifier_model`.
4. Reuse `Payment.Codecs.result_codec_roundtrip`: the same buffer decodes to
   the total native verifier-to-Pool result translation. Decoder determinism
   identifies it with the Pool's authenticated result. `result_request12`
   inverts the actual result-against-statement validator and proves that
   result's native nullifier equals THIS loaded withdrawal request's nullifier.
   `digest_eq12` proves the implemented M31 array comparison; no new equality
   contract is assumed.
5. NULLIFIER round 3 `returned_nullifier_model` then gives the parsed model
   public and `absDigest requestNullifier = decoded.nullifier`. Successful
   semantic serialization supplies canonicality of every native field;
   `canonical_digest_injective12` uses the existing `absM31_injective_on`.
   Equality of model residues is never used as equality of arbitrary U32s.

`PublishedRoot12 pool root nf decoded` selects the accounts and instruction
bytes FROM the original raw root. Its `Published12` output retains the source
loader/request, source verify call, checked statement/result, decoder on the
same returned vector, form-6 attribution, byte equality, both verifier runs,
form-5 setter, successful model parse, native nullifier equality, canonicality
and the existing universal InputImage statement. Thus the statement exposes
the source/root and checked-buffer joins, rather than merely asserting an
unattributed published nullifier exists. `publication12` derives it from the
raw root rows; it is not an input of either final operational theorem.

`state_solvency12` combines `f8_from_domain11` with `solvency_from_domain1`,
which directly applies `committed_sequence_solvency17`. It keeps genuine
`some` physical endpoint amounts and exactly the existing attributed D/W
sums. No new residual, flow definition, or observation/source carrier join.
The final theorem includes this full result and every root's F9 output.

## Exact same-note and no-double-spend claim

`openedNote12 p w` is the tuple
`(R0P.ownerKey w.sk, (w.inputValue.val : M31Exact), p.assetId, w.salt)`.
`SameNote12` is equality of those tuples. Value is the field value actually
committed by NULLIFIER's unchanged `note`, not an independently chosen raw
byte string. The secret key is not in the tuple: different keys with equal
owner-key digests are precisely the explicit `OwnerKeyCollision` case.

The witnesses `w,z` are successful outputs in the unchanged NULLIFIER
`Extracted D item coin p w`: the public parsed from that very extraction
view is `p` and its actual extractor output is `some w`. The final theorem
FIRST DERIVES joined root publics `p,q` and publications. Its remaining
corollary is universally conditional on successful extraction at exactly
those parsed public VALUES. It even holds for any extractor submission
with that same public; it does not need to assume a different proof's validity.
The existing InputImage equation remains in the publication output for the
campaign caller to identify its concrete submission. Existence, effectiveness,
coin law, cost and probability of successful extraction for the actual
accepted proof are NOT proved by this corollary.

`extracted_relation` supplies both Rspend relations. Same opened tuples imply
same `Nullifier.note` commitment. `reuse_collision` says different model
nullifiers would force `NoteCommitmentCollision ∨ OwnerKeyCollision`.
Off that explicit binding-failure event the model nullifiers coincide;
canonicality derived by F9 then gives equal NATIVE request nullifiers.
F6's `equal_withdrawals9` gives equal actual marker keys in the same actual
Pool/master scope. F8's positional Pairwise relation supplies the contradiction.

`SameScope12` requires the SAME program parameter and equal actual index-zero
master keys. F6 authenticates those loaded master accounts; no freely supplied
marker or seed replaces the planner's account. Deployment equality is not an
extra seed in this implementation: the address law is already stronger than
requiring that equality. This result makes no cross-Pool/master uniqueness claim.
A split `roots = prior ++ first :: (between ++ second :: suffix)` identifies
TWO POSITIONS in the original ordered roots, including repeated root values.
No set deduplication, root inequality, positive-amount restriction or single-root
transaction restriction is introduced.

The helper `extracted_same_nullifier12` consumes proved publication outputs.
Those intermediate results are discharged by `publication12` INSIDE the final
theorem; no hypothesis carrying the requested F9 equality survives there.

## Every retained hypothesis and classification

All full binders and package definitions are printed in STATEMENTS; the following
is the complete public operational premise inventory.

| Premise/data | Meaning, reason and classification |
| --- | --- |
| `writes, exec`, program/token/mint/PDA/vault keys, initial account, transactions, attributed observations, physical before/after states | Arbitrary typed data/interpretations, not asserted validity or security facts. The physical instance must use the actual validator interpretations throughout. |
| `domain : Domain1 ...` | EXACT round-1 domain: Initial11; Canonical11; token ≠ System; CommittedTrace13 at every transaction; positional Forall₂ TransactionEvidence16; Transactions13 threading; before vault = initial; traceComplete6 writes exec r r for each original root. No new target-containing domain. |
| Initial11 / Canonical11 | Physical clean legacy non-native vault base, Token/mint/authority configuration, no delegate/close authority and canonical Pool PDA. Named inherited CONFIG preconditions, not new invariants assumed at later states. |
| CommittedTrace13 / Transactions13 | Original committed transactions, successful ordered roots, existing CONFIG root/source domain, preprocessing row and physical endpoint threading. They do not supply a new marker/public join. |
| TransactionEvidence16 | Unchanged VAULT-CONS positional AmountEvidence16. Pool branch retains concrete primitive interpreters, PoolArithmetic16, ExistingInit16, SPL poolAmount12, poolForeign12, write frame, verifier readonly, System builders, SDK equality/metas, signed/unsigned-copy success, actual System id and Pool/Token/System distinctions, EntryOwner, ComputedRoot16 and PoolDomain16. Non-Pool branch retains raw completeness, SPL amountEffect3, AmountDomain6, executing-program distinction and RawRules16. The inherited Initialized/non-native G1, ordinary-authority and hybrid receipt-attribution domains are unchanged. Frozen-input coverage and unrestricted all-raw receipt equality are not claimed. No balance/solvency conclusion is a constructor field. |
| `distinct : pool ≠ system` | Accepted F2 selected-program precondition, independent of token ≠ System. Its actual deployed-address instance remains a deployment item. |
| `rows : ∀ t ∈ ts, ∀ r ∈ t.instructions, RootRows11 pool system r` | EXACT accepted F8 primitive package on each SAME raw root. Successful Pool calls use PoolRows11; foreign calls use Rules10; failed/other constructors retain their inherited branches. No marker preservation/admission/uniqueness field. |
| PoolRows11 | SDK Pubkey equality/bytes; account clone; unseeded writable and account-meta constructors; create/allocate/assign-with-seed and transfer builders; creation execute/interpreter and signed-copy-one boundary; unsigned/signed/verifier/write poststate interpretations and frames; owner-copy, unsigned-copy and creation-copy frame/state; verifier acceptance/response, return-data boundary/frame; token execute/signed-copy-two boundary/frame; WRITE boundary; entry byte borrow; same-frame RuntimePoolOutcome3 and RuntimeFaithfulPool6; slice-array eq/ne; SystemBuilders12; poolForeign12; unsigned/signed/verifier readonly; actual System id and EntryOwner. These are inherited adopted primitive/compiler projections, fully printed; the package is not a newly adopted all-handler property. |
| Foreign Rules10 / RawRules16 | Existing rawForeignWrite16, owner-changing atom row and raw nested outcome/height/top observations, with source/SDK/runtime authority rules in the inherited vault domain. RuntimePoolNestedOutcome15 remains a compiler/translation-class instance, not a new trust kind or universal measured equivalence. |
| `dc, lc, response` | Existing concrete CPI entry data/lamport snapshot interpreters and operational invocation response; arbitrary typed inputs, with physical reconstruction owed at deployment. |
| `boundary : invokeForReturnData (verifierInvocation (ConcreteVerifierAccepts dc lc) response)` | Existing adopted RuntimeCpi + RuntimeReturnData form-6 row instantiated with the concrete verifier execution graph, not an invented nullifier/acceptance contract. The graph's contents are printed: actual owned-stage/adapter/outer successful runs and SAME attributed return bytes. Its correct selected-program, compiled-artifact, CPI-entry/return-cell physical interpretation remains explicit and is not inferred from Lean success. |
| `eqRow`, `sliceEq`, `sliceNe` | Existing adopted SDK/core library contracts. Needed for actual source dispatcher, selected-program attribution and codec laws. No PlatformWord64 or new width hypothesis. |
| root/position selection, Withdrawal1 and SameScope12 in the corollary | Domain selecting two committed successful ASQ8 withdrawals at ordered positions of this original list, with the same actual master scope. Loader/planner determine request and marker; zero-amount withdrawals remain covered. |
| Extracted and SameNote12 | CONDITIONAL soundness/extraction domain: actual successful extraction outputs with the exact joined parsed publics and same opened tuple. Rspend is derived. No freely chosen valid witness, assumed Rspend field, promised extractor success, or concrete extraction bound. |
| `¬(NoteCommitmentCollision ∨ OwnerKeyCollision)` | Explicit OFF-EVENT use of ADOPTED NULLIFIER-BIND-1 (Poseidon2 collision resistance). It is not claimed that the event is impossible or has probability zero; this theorem adds no numerical collision-mass estimate. The adopted CR assumption and any campaign extraction failures/losses remain distinct. |

RuntimeAtomic6, EntryOwner, System funding-owner and RuntimeOwnerChange8 are
**ADOPTED** per OWNER-DECISIONS-20261118 §3. RuntimeFaithful31/Pool6,
RUNTIME-CUSTODY21, SPL-LEGACY-EXEC21 and inherited primitive rows retain their
adopted classifications. Funding-owner is used through accepted F5, not
replaced by a new preservation hypothesis. RuntimeAtomic6's failed-attempt
insertion proof is reused from round 11; the exact round-1 final theorem's
`ts` contains committed transactions and does not silently count failed attempts.
No failed-transaction rerun or new atomicity proof is needed.

Deployment items remain: actual pinned verifier/Pool/registry and authenticated
master identity; actual byte-identical compiled artifacts; CPI entry/return-data
attribution/snapshot and primitive row instances on the real validator trace;
Pool/System distinction; initialized clean vault/mint/PDA base and history.
No deployment observation is run or asserted here. Unconditional source/model
campaign transport, extraction success/cost/probability and complete release
security composition remain owning-lane obligations. **Out of scope: RR;
privacy; the deployment observation.**

## Reused evidence, validation and failures

Reuse STATE r1 `terminal_admission`; r2 `terminal_marker_last_write`; r6
RuntimeFaithfulPool6/RuntimeAtomic6 and failed preservation; r7 verifier fold;
r9 seeded marker address and terminal WRITE bounds; r10 funding-owner; r11
payer/AS8I vault exclusion and EntryOwner bridges, with STATE-REKEY X21 receipts.
Reuse accepted STATE-RAW F1–F8, especially the exact round-11 marker-safety result.
P1-ACC `AspisMarkerOwner35X21` / `MarkerOwner35.root_marker_size` is EXIT OWNER
AND 208, receipt `P1-ACC-r36-marker-x21-1`, consumed transitively by F6.
VAULT-CONS `AspisVaultSequenceSolvency17.committed_sequence_solvency17` (namespace
Sequence17), receipt `VAULT-CONS-r17-sequence-01`, is reused unchanged.
NULLIFIER rounds 1–3, `reuse_collision`, `extracted_relation` and
`returned_nullifier_model` are reused; publication has exact X21 rekey receipt
`REKEY-X21-20261117-receipts/167-AspisPublishedNullifier.json`. Model-only
AspisCampaignNullifier has its unchanged-source reference record in
REKEY-X21-20261117-round2/REUSE.json and original `NULLIFIER-model-7` receipt.
Concrete CPI entry and result codec have their explicit X21 receipts in REUSE.
No prior accepted gate was rerun.

[COMPILES](STATE-RAW-ROUND12-COMPILES.json) contains every unique source snapshot,
exact target/command/LEAN_PATH, source baseline revision/hash, scope/cap/admission,
exit, wall, peak RSS, swaps and literal full stdout/stderr. [FINAL](STATE-RAW-ROUND12-FINAL.json)
selects exact current-source receipts:

| Target | Exit | Wall | Peak RSS KiB | Swaps |
| --- | --- | --- | --- | --- |
| AspisStateRawReturn12.lean | 0 | 0:03.55 | 4,738,632 | 0 |
| AspisStateRawReturnJoin12.lean | 0 | 0:02.53 | 4,722,980 | 0 |
| AspisStateRawPublished12.lean | 0 | 0:03.78 | 4,733,696 | 0 |
| AspisStateRawFinal12.lean | 0 | 0:04.43 | 4,740,080 | 0 |
| AspisStateRawAudit12.lean | 0 | 0:02.71 | 4,720,032 | 0 |

Five final modules compile in X21, 18 direct axiom audits,
110 mapped pinned external axioms. Every external is individually
listed with its trust row/source citation in [AXIOMS](STATE-RAW-ROUND12-AXIOMS.json).
Only propext, Classical.choice, Quot.sound and pinned emission externals occur;
no forbidden/unmapped axiom. One benign inherited-style unused-tactic warning
remains in the runtime inversion helper; final statements and proofs are complete.

[REUSE](STATE-RAW-ROUND12-REUSE.json) freshly verifies 1497
source/object fingerprints, including the direct join dependencies, and records
all five new direct objects. Read-only overlays precede the existing fresh-X21
lane overlay in the mandated order: W/state-rekey/objs-x21,
W/p0/rekey/objs-x21, W/p0/vault/objs-x21, W/p0/vcons/objs-x21,
W/p0/sraw/objs-x21, then env/x21's x21env/joint/out. No retired overlay is
on LEAN_PATH and no object tree is copied. Lane footprint: 277,760 KiB, below 3 GB.

All 15 attempts are retained. Seven development snapshots failed on
local elaboration: decoder error-map/vector-view normalization, M31 equality
specification, opaque statement projections, namespace/projection orientation
and the reserved identifier `prefix`. An intermediate trace_steps tactic also
printed an index-out-of-bounds diagnostic; replacing the validator's broad
inversion by explicit small bind/case steps removed it. No counterexample,
large arithmetic reduction, memory kill or cap increase occurred. Successful
intermediate snapshots were changed only for substantive statement strengthening
(root-indexed publication, derived rather than assumed publications, and one
final theorem containing all three outputs); their old receipts remain.
The final audit module supplies missing expanded-premise and helper-axiom
artifacts, not an unchanged gate replay. Every launch checked HOLD and used
one serial fv_slot scope, FV_CAP_G=8, no swap, Lean -j1 -M7000 -DElab.async=false.
Zero repeated target/source hashes, zero overlaps, zero accepted-gate reruns.
Focused cache validation is not a coherent release manifest replay.

Landing review at source commit `de13eddd8a3` exited 0 and is retained in
[LANDING](STATE-RAW-ROUND12-LANDING.txt): 5/5 clean exact-source X21 compiles,
no unsound constructs, raised limits, unmapped final axioms, or merge conflict.
The subsequent receipt/record-only amend changes no Lean source or validation claim. New files only apart from the explicitly
requested Round 12 append. No wallet, key, cleanup, deployment or messaging
operation occurred.

Handoff: established F9, exact Target1 including solvency, final marker retention,
and conditional same-opened-note positional no-double-spend on the original raw
committed trace. Retained adopted runtime/library/compiler rows, original vault
call domains, Pool/System distinction, concrete return graph instance, successful
extraction and explicit off-binding-failure condition. Validated five final X21
modules/18 audits; reused 1,497 fingerprints and accepted receipts; no unchanged
gates. No proof blocker remains for this conditional lane deliverable. Next:
lead review and the owning-lane physical/deployment and security-experiment
instantiations. Status: target not yet established.

## Every new theorem location and classification

| Theorem | File:line | Classification / limit |
| --- | --- | --- |
| `runtime_decoded12` | [AspisStateRawReturn12.lean:12](../lean/refine/AspisStateRawReturn12.lean#L12) | Local source/helper refinement; no independent deployment or release claim. |
| `digest_eq12` | [AspisStateRawReturn12.lean:107](../lean/refine/AspisStateRawReturn12.lean#L107) | Local source/helper refinement; no independent deployment or release claim. |
| `result_request12` | [AspisStateRawReturn12.lean:125](../lean/refine/AspisStateRawReturn12.lean#L125) | Local source/helper refinement; no independent deployment or release claim. |
| `solana_decoded12` | [AspisStateRawReturnJoin12.lean:7](../lean/refine/AspisStateRawReturnJoin12.lean#L7) | Local source/helper refinement; no independent deployment or release claim. |
| `dispatch_decoded12` | [AspisStateRawReturnJoin12.lean:54](../lean/refine/AspisStateRawReturnJoin12.lean#L54) | Local source/helper refinement; no independent deployment or release claim. |
| `terminal_decoded12` | [AspisStateRawReturnJoin12.lean:94](../lean/refine/AspisStateRawReturnJoin12.lean#L94) | Local source/helper refinement; no independent deployment or release claim. |
| `published_projection12` | [AspisStateRawPublished12.lean:59](../lean/refine/AspisStateRawPublished12.lean#L59) | Local source/helper refinement; no independent deployment or release claim. |
| `statement_canonical12` | [AspisStateRawPublished12.lean:75](../lean/refine/AspisStateRawPublished12.lean#L75) | Local source/helper refinement; no independent deployment or release claim. |
| `terminal_published12` | [AspisStateRawPublished12.lean:105](../lean/refine/AspisStateRawPublished12.lean#L105) | Local source/helper refinement; no independent deployment or release claim. |
| `raw_published12` | [AspisStateRawPublished12.lean:156](../lean/refine/AspisStateRawPublished12.lean#L156) | Raw-root conditional F9 source/runtime composition; concrete boundary instance retained. |
| `primitives12` | [AspisStateRawFinal12.lean:27](../lean/refine/AspisStateRawFinal12.lean#L27) | Local source/helper refinement; no independent deployment or release claim. |
| `publication12` | [AspisStateRawFinal12.lean:43](../lean/refine/AspisStateRawFinal12.lean#L43) | Raw-root conditional F9 source/runtime composition; concrete boundary instance retained. |
| `state_solvency12` | [AspisStateRawFinal12.lean:67](../lean/refine/AspisStateRawFinal12.lean#L67) | Conditional raw sequence target plus F9/retention; no extraction or deployment claim. |
| `same_note_commitment12` | [AspisStateRawFinal12.lean:97](../lean/refine/AspisStateRawFinal12.lean#L97) | Pure mathematical helper on the stated canonical/tuple domain. |
| `canonical_digest_injective12` | [AspisStateRawFinal12.lean:107](../lean/refine/AspisStateRawFinal12.lean#L107) | Pure mathematical helper on the stated canonical/tuple domain. |
| `extracted_same_nullifier12` | [AspisStateRawFinal12.lean:124](../lean/refine/AspisStateRawFinal12.lean#L124) | Intermediate conditional composition; publication premises discharged in final theorem. |
| `equal_marker12` | [AspisStateRawFinal12.lean:148](../lean/refine/AspisStateRawFinal12.lean#L148) | Local source/helper refinement; no independent deployment or release claim. |
| `no_double_spend_solvency12` | [AspisStateRawFinal12.lean:177](../lean/refine/AspisStateRawFinal12.lean#L177) | ONE final conditional composed theorem; extraction/binding event and deployment limits above. |
