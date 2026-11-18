# STATE-RAW round 13 — Spend1, transfer and withdrawal

18 November 2026. Branch `aspis/state-raw-20261118`. **One deliverable: item
(a) of the round-12 correction. Established conditionally. Status: target not
yet established.** Classification completeness and the joint real-shaped
satisfier are the next two rounds, and are not claimed here.

Read `/Users/dominic/ZK/AGENTS.md`, including security sections 1–8, the
round-12 review AND correction, STATE rounds 1–11 and
STATE-ROUND11-STATEMENTS, NULLIFIER rounds 1–3, VAULT-CONS rounds 13–17,
and the P1-ACC owner/208 result. Fetched origin and merged
`origin/future-version` first (`69b32ebce74eff4cdb5576c02afe3bacc7b89b16`),
producing validation baseline `8679f384fb6d60e0ce5d4c30182a0c056dcba87b`.
All Lean files and ancillary records are new. The only existing-file edit
is the requested Round 13 append to STATE-RAW-20261118.md.

## Before and after, including carriers and quantifiers

Round 12's `Withdrawal1` requires a loaded `.Withdrawal pub`. Its
`Target1`, `PublishedRoot12`, sequence safety and same-note exclusion cover
withdrawal/withdrawal pairs only. The correction is retained verbatim in the
main record; those old files remain unchanged.

`RawSpend13.Spend1`, AspisStateRawSpend13.lean:11, keeps the SAME original
successful `Execution21.call`, actual program/ASQ8 prefix, loader, layout
planner, selected AccountInfo and key. Instead of the withdrawal-public
existential and its nullifier field equation, it uses the emitted
`PoolV1PairForestTerminalPaymentV1.nullifier inputs.request.public = .ok nf`.
That enum has exactly `.PrivateTransfer` (the brief's `.Transfer`) and
`.Withdrawal`; both return their own native nullifier. There is no third
variant, branch exclusion, changed account carrier, supplied log or new
observation-to-source-child bridge. The load/planner equations remain part
of the observation predicate, not additional runtime rows.

`withdrawal_is_spend13` proves the old predicate embeds without changing
its root, key or nullifier. `transfer_is_spend13` supplies the corresponding
constructor from an actual loaded transfer, layout and selected account.
These are constructor/implication lemmas, **not** the next round's theorem
that every successful raw ASQ8 Pool root has Spend1 witnesses.

`MarkerSafety13` replaces Withdrawal1 by Spend1 in BOTH immediate-record
and positional Pairwise clauses; it keeps `Recorded1` unchanged. `Target13`
is this broader safety predicate conjoined with unchanged `Solvency1`.
The original transaction/root ordering, physical endpoints, vault, attributed
D/W sums and Nat inequality are identical. No deduplication, root-value
inequality, positive withdrawal amount or equal-variant condition is added.

The final theorem `no_double_spend_solvency13`,
[AspisStateRawSpendFinal13.lean:129](../lean/refine/AspisStateRawSpendFinal13.lean#L129),
quantifies the two Spend1 observations independently. It therefore covers:
transfer/transfer, transfer/withdrawal, withdrawal/transfer and
withdrawal/withdrawal at distinct ordered positions. It proves:

1. `Target13`: immediate physical original-nullifier marker records and
   positional no-reselection, plus the original physical Nat-safe solvency.
2. Final-endpoint retention and an actual accepted verifier publication for
   every Spend1 in the original committed sequence.
3. For two selected positions in unchanged `SameScope12`, derive their parsed
   public values from their publications, then show that successful
   `Extracted` outputs opening the same `SameNote12` tuple are incompatible
   with absence of `NoteCommitmentCollision ∨ OwnerKeyCollision`.

`SameScope12` is the same actual index-zero master key under the same Pool
program. No cross-master or cross-Pool claim follows. `SameNote12` remains
exact equality of `(ownerKey sk, inputValue as M31Exact, assetId, salt)` in
the actual extracted witnesses; neither output variant nor an arbitrarily
chosen valid witness defines the note. Extraction success is conditional;
its effectiveness, work, probability and connection to the full soundness
experiment remain separate. NULLIFIER-BIND-1 remains the adopted Poseidon2
collision-resistance boundary, with no new numerical estimate.

## Shared marker path and the transfer differences

Source references below are immutable local git objects at X21 pin
`25693841f3e` (the original statement layout is also unchanged at
`3df10bfced17`). They were inspected, not modified or rebuilt.

| Boundary | Transfer | Withdrawal | Proof consequence |
| --- | --- | --- | --- |
| Compact public payload, `crates/aspis-statement/src/pool_v1/payment_relation.rs:27–78` | 216-byte ASCP; bytes [148,152) reserved zero; recipient commitment [152,184), change [184,216) | 216-byte ASWP; amount [148,152); destination token-account bytes [152,184), change [184,216) | Preserve the enum and actual payload. Never reinterpret transfer outputs as withdrawal amount/destination. Nullifier [112,144) is the same native field location in both public layouts. |
| ASQ8 request, `pair_forest_terminal.rs:34–86` | 104-byte header + transfer public = 320 bytes | Same header size + withdrawal public = 320 bytes | Reuse round-12 dispatch/request codec and accepted CPI-return inversion unchanged; `Spend1` reads the enum's own nullifier. |
| Pool loader/layout, `programs/aspis-pool/src/pair_forest.rs:2330–2377,1680–1780` | `withdrawal=false`, custody hints zero; zero Token tail accounts before verifier checkpoint | `withdrawal=true`, five Token custody accounts before verifier checkpoint | Retain actual successful planner with `inputs.withdrawal`; never use a hard-coded withdrawal layout. Marker index remains the planner's common page-case-dependent index (4 or 5). Existing no-wrap and exact-count proofs already cover both flags. |
| Marker payload, `pair_forest.rs:2401–2419` | Transition kind PrivateTransfer | Transition kind Withdrawal | Both have the same 208-byte marker format, actual master Pool bytes, deployment, request nullifier, checkpoint anchor, profile and release. Marker address uses program/master/canonical-nullifier, not transition kind; mixed equal-nullifier pairs select the same key. Reuse round-9 address provenance and deterministic address law. |
| Settlement, `pair_forest.rs:2637–2694` | `plan_terminal_withdrawal_v1 = None`; no withdrawal Token CPI | `Some` checked legacy withdrawal plan with exact delta | Reuse existing F5 and VAULT-CONS accounting, which already branch over optional settlement. No transfer-as-vault-debit assumption or changed flow definition. |
| Verifier statement/public and outputs, `pair_forest.rs:1978–2027`; semantic serializer equations | PrivateTransfer statement; model transfer public includes recipient and change commitments | Withdrawal statement; model withdrawal public includes amount and change, with destination binding bytes retained | Keep each real statement and its own semantic public. Reuse NULLIFIER round-3 `returned_nullifier_model`, both branches of round-12 `statement_canonical12`, and existing BindPublicEmission serialization/model parsing. No new transfer serializer or model definition is introduced. |
| Published result, `pair_forest_terminal.rs:44–51,164–175` | ASR8, 792 bytes; transfer transition kind | ASR8, 792 bytes; withdrawal transition kind | Common nullifier bytes [72,104), master/lane, output lane and verified afterstate. Add `result_transfer13`, then `checked_spend_nullifier13` case-splits actual statement construction. Reuse withdrawal `result_request12` and native `digest_eq12`; deterministic same-buffer decode binds the checked result to the accepted verifier return. |

The differing output commitments/amount/destination are preserved by the
existing whole-public projection; this theorem needs the nullifier equality
and canonicality from it. It does not assert transfer-output uniqueness,
privacy or an independently proved output-conservation security experiment.
No behavior of an opaque external is inferred without its existing contract.

## Derivation and theorem ledger

Every declaration's full source statement, exact proof, file:line and axiom
output is in [STATEMENTS](STATE-RAW-ROUND13-STATEMENTS.md). In particular,
the full final elaborated statement and `#print axioms` are printed there,
with Domain1, RootRows11, PoolRows11, publication and extraction definitions.

| File / theorem(s) | Classification and exact claim | Limit |
| --- | --- | --- |
| SpendCases13:11,28 — `withdrawal_is_spend13`, `transfer_is_spend13` | Predicate constructor/implication results | No classification completeness or successful fixture |
| SpendSelection13:13,45 — `spend_selection13`, `equal_spends13` | F6 conditional same-source admission/address selection; equal request nullifiers under same master imply equal marker key | Does not assume or alone prove persistence |
| SpendStep13:15 — `root_step13` | F5/F7 preserve all incoming records; any Spend1 has entry admission and physical exit record | Uses unchanged RootRows11 and complete trace on this root |
| SpendInduction13:29,36,59,81,107,148,172 — `empty_interval13`, `compose_interval13`, `root_interval13`, `roots_induction13`, `committed_induction13`, `f8_marker_safety13`, `failed_interval13` | Actual interval/root/transaction induction for Spend1 original-nullifier retention, nonvacuous writes and positional no-reselection; separate failed atomic branch | Interval13 is a proved output, not a runtime contract |
| SpendCommitted13:13,39 — `f8_from_domain13`, `attempts_induction13` | F8 on exact Domain1; arbitrary failed attempts may be inserted in the same physical sequence under RuntimeAtomic6 | Failed attempted spends are not counted as committed roots |
| SpendResult13:9,43 — `result_transfer13`, `checked_spend_nullifier13` | Local emitted-source validation results for the actual transfer statement, then either actual request variant | No independent verifier/physical execution claim |
| SpendPublished13:60,78,124 — `published_projection13`, `terminal_published13`, `raw_published13` | F9 derives native/model nullifier join and canonicality from same checked return buffer and actual raw root | Concrete return-cell/runtime interpretation remains explicit |
| SpendFinal13:17,33,57,83,100,129 — `primitives13`, `publication13`, `state_solvency13`, `extracted_same_nullifier13`, `equal_marker13`, `no_double_spend_solvency13` | Primitive projection, all-spend publication, state+solvency composition, conditional extraction/binding join, mixed-pair equal-marker law, final conditional theorem | No successful extraction guarantee, probability bound or physical deployment instance |
| SpendScope13:11 — `f6_spend13` | F6's combined entry admission, physical post Recorded1 and actual master/address provenance for any Spend1 tuple | Classification from raw ASQ8 success remains next round |
| SpendAudit13 | Full signatures and fully qualified axioms for every new theorem; expanded unchanged contracts | Printing imported definitions is not revalidating or discharging imported gates |

F6 reuses `RawAdmission9.raw_selection9`: deterministic loader/planner/index
and nullifier equations identify the actual source-selected tuple. F5's
`RawPool8.f5_same_frame8` already covers all terminal public variants, including
P1-ACC owner AND 208, the original nullifier payload, checked last write and
emitted decode/nonzero codec. F7 `RawForeign10.f7_same_trace10` is unchanged.
The F8 induction is instantiated with Spend1 instead of Withdrawal1, reusing
F1 preprocessing, F5/F7 scopes, root/transaction threading and adopted failed
atomicity. The cross-position contradiction uses the earlier Occupied record
and later F6 admission, not any supplied uniqueness or preservation callback.

F9 reuses `RawNullifier12.terminal_decoded12` and the same accepted form-6
return boundary, then `Codecs.result_codec_roundtrip` and
`PublishedNullifier.returned_nullifier_model`. The only branch-specific
new validation proof is the transfer result check. The final binding proof
reuses `same_note_commitment12`, `canonical_digest_injective12`,
`Nullifier.extracted_relation` and `Nullifier.reuse_collision` verbatim.
Solvency directly reuses `RawDesign1.solvency_from_domain1` /
`Sequence17.committed_sequence_solvency17`.

## Every hypothesis and why it is allowed

Data parameters (keys, functions interpreting primitives, physical states,
actual accounts/instruction/signer/body values, public records, extracted
witnesses and coins) do not assert a target property. All assertion premises
are as follows; full typed expansions accompany the final statement.

| Hypothesis | Content and justification |
| --- | --- |
| `domain : Domain1 ...` | Exactly round 1: Initial11 clean legacy/non-native vault base and ordinary authority domain; Canonical11 PDA relation; token ≠ System; every original transaction CommittedTrace13; positional Forall₂ TransactionEvidence16; Transactions13 endpoint threading; initial vault equality; traceComplete6 writes exec r r on every original root. Retains the same adopted runtime/SDK/SPL projections and compiler-class instances as round 12, never a marker-safety fact. |
| `distinct : pool ≠ system` | The existing named F2 deployment precondition. Not silently derived from seeded marker addresses. |
| `rows` / local `complete` | Unchanged RootRows11 at each same raw root and same complete raw tree. Successful Pool roots expose PoolRows11; foreign roots expose Rules10; no admission, marker record, preservation or uniqueness clause. |
| PoolRows11 | Existing Pubkey eq/bytes, AccountInfo clone, unseeded writable and AccountMeta builders, create/allocate/assign-with-seed/transfer writable builders; signed-copy-one creation interpretation/boundary/frame/state; unsigned/signed/verifier/write poststate functions and frames; owner-copy/unsigned-copy visibility; verifier acceptance/response and return-data boundary/frame; token signed-copy-two interpretation/boundary/frame; checked write row; entry bytes borrow; same-frame RuntimePoolOutcome3 and RuntimeFaithfulPool6; Pool slice-array eq/ne; SystemBuilders12, poolForeign12, unsigned/signed/verifier readonly; SDK System identity and EntryOwner. Fully printed; identical to round 11. These are adopted primitive interpretations or the existing compiler class, not a new all-handler premise. |
| Foreign Rules10 and inherited RawRules16 | The existing rawForeignWrite16, actual owner-changing atom RuntimeOwnerChange8, nested raw/source outcome plus height/top observations, raw custody/authority/signer-origin and recursive same-tree projections. RuntimePoolNestedOutcome15 stays a compiler/translation-class instance, supported by the cited F2-R3A evidence, not a new trust kind or universal source/ELF equivalence. |
| `boundary : invokeForReturnData (verifierInvocation (ConcreteVerifierAccepts dc lc) response)` | Existing adopted RuntimeCpi/RuntimeReturnData form-6 row. ConcreteVerifierAccepts retains actual verifier adapter and outer successful runs, invocation entry graph and SAME attributed return bytes. Actual selected program/source-ELF/entry-cell/return-cell physical instantiation is retained, not assumed from a theorem name. |
| Final `eqRow`, `sliceEq`, `sliceNe` | Existing adopted SDK value-equality and Pool byte slice-array equality/inequality contracts for dispatch and codec. F6 additionally uses existing `poolPubkeyBytes` from PoolRows11, never a new cryptographic or address-injectivity row. |
| `spend` and constructor `program/tag/load/request/plan/index` | Selected-event/domain observations explicitly named in the brief. Internal source inversion derives actual emitted success/verify/checked/decode equations from same-frame outcome; no source-helper equation is promoted to a physical row. Constructor lemmas alone do not discharge classification. |
| `SameScope12`, positional split | Same Pool/master scope and two distinct ordered positions requested for note reuse. No marker-key equality, equal-variant condition or unequal-root-value premise is supplied. |
| `Extracted`, `SameNote12`, absence of collision | Exactly the existing conditional soundness/extraction and adopted NULLIFIER-BIND-1 event boundary. Successful extraction is of the publications derived BEFORE quantifying extraction inputs. No arbitrary witness validity is a premise; extracted_relation derives it. |
| `atomic` in `failed_interval13` / `attempts_induction13` | ADOPTED RuntimeAtomic6, consumed only on a failed transaction in the original physical sequence. The committed final theorem retains round 12's committed Domain1; the separate attempts theorem proves preservation across failures. |
| Helper `preserve` / proved interval inputs | Only composition of already-derived intervals, reflexivity or F1/failed atomicity. Internally discharged; absent from public operational/final premises. Address/output/checked buffer equalities in local determinism helpers are derived in their raw callers. |

RuntimeAtomic6, EntryOwner, System funding-owner and RuntimeOwnerChange8 are
ADOPTED by the owner's 18 November ruling. RUNTIME-CUSTODY21,
SPL-LEGACY-EXEC21, RuntimeFaithful31/Pool6 and NULLIFIER-BIND-1 retain their
stated adopted status. No new contract, structure, class, axiom, platform-width
premise, target-containing evidence field or model change was introduced.

## Reuse, validation and remaining work

Cite unchanged STATE r1 `terminal_admission`, r2
`terminal_marker_last_write`, r6 RuntimeFaithfulPool6/RuntimeAtomic6 and failed
preservation, r7 verifier-CPI fold, r9 `marker_address_is_seeded9` and
`terminal_computed_write_bounds9`, r10 AspisStateSystemFundingGap10 (funding
clause now ADOPTED), r11 payer/AS8I vault exclusions and EntryOwner bridges.
Their STATE-REKEY X21 receipts remain authoritative; no proof was redone.
Also reuse:

- P1-ACC `AspisMarkerOwner35X21`, namespace `MarkerOwner35.root_marker_size`,
  exit owner **AND 208**, `P1-ACC-r36-marker-x21-1`.
- Accepted STATE-RAW rounds 9–12, with original source/object receipts;
  F5/F6/F7 source lemmas and whole marker codec remain unchanged.
- NULLIFIER rounds 1–3 and X21 publication receipt
  `REKEY-X21-20261117-receipts/167-AspisPublishedNullifier.json`, concrete-entry
  and result-codec receipts, plus rekeyed `AspisCampaignNullifier` reuse.
- VAULT-CONS rounds 13–17 / AspisVaultSequenceSolvency17,
  `VAULT-CONS-r17-sequence-01`.
- Existing F2-R3A 354/354 agreement at pin 25693841f3e / ELF 9bfa408a….
  This finite measurement is cited, not rerun or generalized to universal
  formal equivalence or an independently measured transfer gate.

[COMPILES](STATE-RAW-ROUND13-COMPILES.json) retains every launched snapshot,
exact command, literal LEAN_PATH, source hash/revision, status, time/RSS/swap,
HOLD check, cap/admission records and stdout/stderr. [FINAL](STATE-RAW-ROUND13-FINAL.json)
selects exact final source matches. [AXIOMS](STATE-RAW-ROUND13-AXIOMS.json)
individually maps every emitted external to its authoritative trust row;
only propext, Classical.choice, Quot.sound and pinned emission externals are
accepted. No forbidden or unmapped final axiom remains.

The first collection pass correctly refused short pretty-printed axiom names
from three small modules that did not set pp.fullNames. No proof failed.
The audit source was extended to print EVERY new theorem with full names,
and that changed audit snapshot was compiled once. The collector uses that
fully qualified audit rather than guessing names. Both audit-source hashes
and receipts are retained. No target/source hash was compiled twice.

Every launch checked W/p0/HOLD immediately before fv_slot. One lane scope at
a time, FV_CAP_G=8, MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0,
`lean -j1 -M7000 -DElab.async=false`; host aggregate reservations were checked
by fv_slot admission. No heavy arithmetic, concrete recurrence reduction,
Rust/Aeneas/SBF build, package replay, cap increase or memory kill. Objects
were compiled into unique snapshots, installed by reference in the X21 lane
overlay and never copied as an object tree. Prior source/object fingerprints
were rechecked read-only, not replayed.

Required LEAN_PATH order: W/state-rekey/objs-x21 : W/p0/rekey/objs-x21 :
W/p0/vault/objs-x21 : W/p0/vcons/objs-x21 : W/p0/sraw/objs-x21 :
`env/x21/lean_path_joint.txt`. X21 pin 25693841f3e, Pool emission 4d5140e0925.
No retired lane/model overlay is used; x20/aeneas-objs is the library root
explicitly retained in X21. The lane overlay was already fresh for X21 and
reuses rounds 1–12's validated X21 objects. Reuse fingerprint checking includes
emission sources and objects. Focused cached validation is not a coherent
release-manifest replay.

[LANDING](STATE-RAW-ROUND13-LANDING.txt) retains review_landing.py on the
committed landing against origin/future-version. Pool-dependent credit has
exact-source X21 receipts. The next theorem to consume this result is round
14's classification completeness for every successful raw ASQ8 Pool root;
round 15 owes the specified JOINT real-shaped deposit/transfer/withdrawal
satisfier for Domain1 ∧ RootRows11 ∧ boundary ∧ rows. Neither is replaced by
the constructor lemmas, by an empty list or by independent row satisfiers.
Physical runtime/compiler/return-cell/deployment instance and the full
soundness/extraction/security experiment remain conditional.

**Out of scope: RR; privacy; the deployment observation.** No wallet/key,
cleanup, deployment or messaging operation occurred.

## Exact final compile metrics

| Target | Exit | Wall | Peak RSS KiB | Swaps |
| --- | --- | --- | --- | --- |
| AspisStateRawSpendScope13 | 0 | 0:02.65 | 4,724,084 | 0 |
| AspisStateRawSpendCases13 | 0 | 0:02.66 | 4,723,404 | 0 |
| AspisStateRawSpendPublished13 | 0 | 0:03.95 | 4,737,432 | 0 |
| AspisStateRawSpendSelection13 | 0 | 0:02.67 | 4,724,764 | 0 |
| AspisStateRawSpendFinal13 | 0 | 0:05.47 | 4,733,112 | 0 |
| AspisStateRawSpendStep13 | 0 | 0:04.36 | 4,728,700 | 0 |
| AspisStateRawSpend13 | 0 | 0:02.55 | 4,722,484 | 0 |
| AspisStateRawSpendAudit13 | 0 | 0:02.77 | 4,720,260 | 0 |
| AspisStateRawSpendInduction13 | 0 | 0:02.84 | 4,729,856 | 0 |
| AspisStateRawSpendResult13 | 0 | 0:02.77 | 4,728,900 | 0 |
| AspisStateRawSpendCommitted13 | 0 | 0:02.68 | 4,729,500 | 0 |

Eleven final exact-source X21 modules, 26 fully qualified theorem axiom audits,
110 mapped pinned externals, zero final warnings/errors/unmapped axioms.
Twelve distinct source attempts, all exit 0; zero duplicate target/source hashes,
zero scope overlaps and zero swaps. All 1,502 inherited fingerprints match;
new direct object hashes and lane disk use (280,100 KiB) are in REUSE.

Handoff: conditional Spend1 F6/F8/F9 and no-double-spend + unchanged physical
solvency are established, including all mixed transfer/withdrawal pairs.
Retained the original adopted rows, compiler-class instances, Pool/System and
same-master scope, extraction and binding conditions. Ran the focused X21
compiles, full statement/axiom audit, fingerprint checks and landing review;
reused accepted gates with no unchanged-source reruns. No proof blocker remains
for item (a). Next: item (b), successful-ASQ8 classification completeness; item
(c), the joint real-shaped satisfier, remains after that. RR, privacy and the
deployment observation are out of scope. Status: target not yet established.
