Consumer: Layer 2, through `deposit_layer2_plug11`.
Vacuity answer: **not decided**. Sub-result 1, `load_deposit_inputs_v1`, remains open at the master environment boundary: the successful master borrow/read, self-binding bytes and stored-bump PDA observations in `master_image_boundary12` have not been instantiated jointly with the round-10 tuple and its carried cells. No equal-argument/different-required-result contradiction for every tuple of that shape is proved.

# Round 12 — pure target inventory and partial environment checks

18 November 2026. Status: target not yet established.

This round is partial. The closed and explicitly row-relative computation targets are stated and audited in one new file. The master SDK boundary, necessary master read, repeated-read determinism and an independent ExistingSamePage write-stage helper compile. The five sub-results have **not** been proved in order for one common execution. `HandlerSuccess10` and the whole antecedent of `DepositLayer1Statement10` remain open. No result relative to the open computation goals is called a satisfier. No Layer 1 clause is proved and no suspension is lifted.

## Computation targets and their trust boundaries

Source: [AspisDepositClosedGoals12.lean](../lean/refine/AspisDepositClosedGoals12.lean). Final receipt: `BFIX12-goals-05`, exit 0, wall 0:01.71, peak RSS 4609684 KiB. The exact per-target opaque dependencies are in [GOAL-DEPENDENCIES.md](BORROW-FIX-ROUND12-20261118-evidence/GOAL-DEPENDENCIES.md); full axiom outputs and source hashes are in [COMPILES.json](BORROW-FIX-ROUND12-20261118-evidence/COMPILES.json). `goal_statement_audit12` is a trivial identity/implication theorem mentioning every target, not a proof of any target.

All computational input parameters below are plain field words, bounded integers or byte/field arrays of the displayed lengths. There is no AccountInfo, borrow, cell, runtime or execution input in these target statements. Emitted result/error/record types remain visible. Canonical words are strictly below 2147483647. A frontier has 20 eight-word digests; the empty table has 21; lane encoding has 768 bytes. `FrontierShape12` requires the empty digest at each zero bit of the next index. A merely canonical arbitrary tree root is not silently treated as a validated tree root.

| Target and source line | Exact purpose / hypotheses beyond input types | Classification |
|---|---|---|
| `PermutationGoal12`, 27 | Alias of the UNCHANGED `PermutationSuccessGoal11`: every canonical 16-word state has a canonical emitted permutation result | closed arithmetic target |
| `HashFieldsGoal12`, 31 | canonical domain and words, input length below the field modulus; canonical emitted hash result | row-relative std/arithmetic target, NOT an unconditional closed arithmetic fact |
| `NoteCommitmentGoal12`, 39 | canonical owner/salt digests and amount/asset below the modulus; canonical emitted commitment result | same field-word Chunks row |
| `TreeParentGoal12`, 49 | two canonical digests; emitted tree parent succeeds canonically | closed arithmetic target; direct permutation path |
| `SingleOutputGoal12`, 54 | canonical commitment; actual `single_output` and its actual `leaf_digest` both succeed | closed arithmetic target |
| `DepositLaneGoal12`, 63 | canonical commitment; emitted routing succeeds with lane id below 8 | closed arithmetic target |
| `TreeAppendGoal12`, 70 | index below 2^20, canonical leaf/frontier/empty table, zero-bit frontier shape; actual append succeeds, advances index, preserves shape/canonicality and validates its returned tree | closed arithmetic target |
| `LaneEncodingGoal12`, 85 | same append inputs, nonzero 32-byte master binding, lane id below 8; actual append, encode and decode roundtrip of that same returned tree | row-relative CoreArraySliceOps target |
| `PrepareAppendGoal12`, 103 | same range/canonicality conditions, fixed emitted empty table and matching zero-bit shape; exact prepare helper returns append and encoded lane bytes | closed arithmetic target |
| `EmptyRootsGoal12`, 118 | fixed emitted 21-digest table succeeds and is canonical | closed arithmetic target |
| `DigestEncodingGoal12`, 121 | canonical digest; actual canonical 32-byte encoder succeeds | closed arithmetic target |
| `RootAppendBytesGoal12`, 129 | canonical root encoding and emitted two-byte filled-counter encoding term | closed arithmetic target |
| `MasterCodecGoal12`, 146 | seven nonzero 32-byte bindings, canonical asset id, supplied bump; exact initialized-mask-255, no-checkpoint master encoder/decoder roundtrip | row-relative CoreArraySliceOps target |
| `EntryLaneCodecGoal12`, 160 | nonzero master binding, lane id below 8, canonical first leaf; actual first append, index-1 lane encoding/decoding and old counter-byte shape | row-relative CoreArraySliceOps target |
| `RequestCodecGoal12`, 188 | canonical owner/salt, positive amount below the modulus; 80-byte request built from actual digest encoders and decoded to those same values | row-relative CoreArraySliceOps target |
| `RootLocationGoal12`, 197 | any U64 sequence; emitted location equals division/remainder by 256 | closed arithmetic target |

The following three statements are additionally recorded to prevent SDK-bearing parser successes from being mistaken for closed arithmetic goals. They are **excluded** from that inventory and are not taken as new closed arithmetic hypotheses by the environment proofs:

| Target / line | SDK-bearing computation and explicit rows |
|---|---|
| `MintParserRowGoal12`, 205 | 82-byte initialized mint with absent authorities; `poolPubkeyBytes` is explicit because the parser's definition reaches Pubkey construction, including other option branches |
| `TokenParserRowGoal12`, 215 | 165-byte initialized non-native token image, exact mint/authority bytes and U64 amount, absent delegate/close authority; explicit `poolPubkeyBytes` |
| `PageCodecRowGoal12`, 231 | actual two-root page prefix, zero unused roots, header validation and retained slot-1 root; explicit `poolDeposit10`, `poolPubkeyBytes`, `poolPubkeyEq`, `poolSliceArrayNe` |

Every opaque function in each statement is named in GOAL-DEPENDENCIES.md. The adopted rows are quoted individually in [AXIOMS.md](BORROW-FIX-ROUND12-20261118-evidence/AXIOMS.md). In particular:

- `core.slice.Slice.chunks`, `core.slice.iter.Chunks` and `Chunks...next`: CoreSliceIteratorModel, “behave as the pinned Rust core library” (D:579); P14:17, “CoreSliceIteratorModel (HM-B) new member: slice Chunks”. The new Prop `AspisContracts.CoreSliceIteratorModel.poolChunksM31_12` states the positive-size constructor and advancing iterator equations for M31. It asserts no hash success. The round-10 U8 successful projection cannot supply field-word iterator totality. Pinned source references are `library/core/src/slice/mod.rs:1156` and `library/core/src/slice/iter.rs:1503`.
- `Slice...PartialEqArray.ne`: CoreArraySliceOps, “The Lean definitions of Array::map, slice/array PartialEq, slice windows, slice first and the RangeFull slice-index operations are the Rust core semantics at the same toolchain, for the instantiations used” (D:584). Each affected goal explicitly takes `poolSliceArrayNe`.
- Pubkey constructor, bytes and equality: SdkTypeModels, “Pubkey (as Array U8 32), Hash, PubkeyError and ProgramError, with their clone/eq/as_ref/create_program_address/new_from_array/to_bytes methods, are faithful models of the pinned crates” (D:578).
- Result/Option externals in the SDK-bearing page target: CoreOptionResultCombinators, “are the Rust core/alloc semantics of those items at the extraction toolchain” (D:583), explicitly through `poolDeposit10`. The page audit exposed `Result.is_err`; its row is now explicit rather than omitted.

No new behaviour row is invented. No goal is proved, no hash/tree instance is evaluated, and no numeric digest or independently selected hash-dependent witness bytes are introduced. The additional codecs identify work beyond permutation success that a positive environment composition needs. Proving these targets belongs to POOL-HASH.

## Environment results actually established

Full theorem statements, every binder and source line are in [STATEMENTS.md](BORROW-FIX-ROUND12-20261118-evidence/STATEMENTS.md). All results here are local source-helper or library facts, not Layer 1 refinements.

| Theorem / source line | What it establishes | What it does not establish |
|---|---|---|
| `byte_zip_self12`, MasterEnvironment:23 | symbolic byte-list self comparison, by list induction | no account or hash success |
| `terminal_master_from_image12`, MasterEnvironment:36 | normalized read-only nonsigning master decodes successfully from its supplied successful borrow/read, pure decoder result, self-binding byte observation and exact stored-bump create-address observation | no existence or joint realization of those SDK observations |
| `master_image_boundary12`, MasterEnvironment:71 | obtains master bytes from `MasterCodecGoal12`'s existential and proves the preceding positive helper conditionally on SDK observations at those exact bytes/seeds | not a successful whole load or a common-tuple witness |
| `load_requires_master_read12`, MasterEnvironment:96 | every successful load on the round-10 entry/wire has an actual successful `a 0` borrow and guard dereference | not a proof that either observation succeeds |
| `repeated_read_equal12`, MasterEnvironment:126 | two successful borrows on the same info, followed by dereferences, return equal byte slices | not a source-site contradiction; no different bytes are required at its two abstract sites |
| `small_mod12`, WriteEnvironment:16 | tiny width-generic modulus bound below 65536 | no PlatformWord64 assumption |
| `page_append_two12`, WriteEnvironment:23 | source append offsets/payload at filled=2, relative to actual canonical-root encoder result | no proof of that root encoder's success |
| `array_len12`, WriteEnvironment:42 | a typed array's slice has its typed length | no SDK success |
| `lane_size12`, WriteEnvironment:47 | exact emitted lane-size computation returns 768 | no lane decoder success |
| `small_sub12`, WriteEnvironment:60 | ordered unsigned subtraction does not wrap | no unproved arithmetic contract |
| `length_from_borrow12`, WriteEnvironment:72 | the exact supplied successful borrow/read gives the source helper's successful length result | no post-write snapshot |
| `write_existing_two12`, WriteEnvironment:83 | actual `write_deposit_accounts_v1` succeeds on supplied eight infos, filled-2 ExistingSamePage header, typed old lane/page images, canonical encoder observation and three separate successful SDK writes | not instantiated jointly with a successful load, selected header or plan for the round-10 witness |

The write helper preserves the source's filled bytes as the defined term `core.num.U16.to_le_bytes (U16.wrapping_add (2#u16) (1#u16))`. Its root bytes are an actual encoder output, never a chosen digest. The old lane/page slices are used only to establish lengths 768/8256. Both reads precede all writes. Arithmetic at the write ranges is proved width-generically from scalar bounds; no wrapping site is hidden behind a hypothesis.

### Every new premise and its justification

The exact parameter lists are in STATEMENTS.md. Their classes are:

- `fixed : Fixed10`: inherited argument-determined rows, unchanged. All eleven components and their adopted quotations remain those in the round-10 record. A theorem taking Fixed10 can conservatively mention unused row members in its axiom closure.
- `codec : MasterCodecGoal12`: expressly open, named row-relative pure-codec target, permitted for this relative environment exercise. Nonzero byte bindings and `assetRange` are its explicit plain-value domain restrictions. `MasterInfo12` fixes owner/flags by definition, retaining supplied keys/handles; it supplies no SDK success.
- `borrow`, `read`, `keyBytes`, `pda`: individual SDK observations, not Aspis helper successes. S2TrustedSdkBorrow says “data-borrow and RefCell guard semantics” (D:479); SdkTypeModels gives faithful byte observations (D:578); SdkAddressDerivation says “find_program_address / create_program_address / create_with_seed compute the address as SHA-256 of the stated bytes, with the off-curve rule for program addresses” (R:69). They remain conditional in `master_image_boundary12`, not newly assumed as a completed execution.
- `decode` in `terminal_master_from_image12`: a local pure precursor. `master_image_boundary12` derives it from the codec goal before using the helper. It is not an added SDK row or a hidden load-success hypothesis.
- `success` in `load_requires_master_read12`: the observation from which a necessary condition is extracted, not an established premise or a satisfiability claim.
- `firstBorrow`, `secondBorrow`, `firstRead`, `secondRead`: explicit observations in the abstract determinism lemma; no physical account-state equality is presumed.
- `filled : header.filled = 2#u16`, typed old lane/page arrays, and `encoded` in the write helper: the selected branch/layout and a local canonical-encoding precursor. `encoded` is not claimed to follow from handler success, nor substituted for a closed-goal proof.
- `laneBorrow`, `laneRead`, `pageBorrow`, `pageRead`: S2 observations of the SAME old lane/page bytes; later use asks for their lengths only.
- `writeLane`, `writeRoot`, `writeFilled`: three separately named SDK outcomes, not a successful write-helper premise. AccountWriteBoundary says “after the call, the account's data equals the old data with the stated bytes at the stated offset ... every other field of that account and every other account are unchanged; a failed borrow is an error return with nothing changed” (R:9,54). The theorem proves the source helper's sequencing; it does not assert new physical effects.
- Remaining parameters are plain values or supplied emitted types. The only arithmetic hypotheses in the general small lemmas are `n < 65536` or `y.val ≤ x.val`.

No statement assumes a desired physical clause, a successful load/plan/settlement as a replacement for proving it, or a new global stateful borrow interpretation. No new hypothesis is installed in `DepositLayer1Statement10` or the Layer 2 plug.

## Vacuity test and the exact remaining work

[EXTERNAL-SITES.md](BORROW-FIX-ROUND12-20261118-evidence/EXTERNAL-SITES.md) lists the candidate calls and required results: borrows/dereferences, five clones, one unsigned copy, three writes, PDA derivations, key conversions/comparisons, opaque core items, and the separately retained dispatcher/metadata observations. The table is source inspection, not a compiled successful execution trace.

The proposed Token before/after conflict is not present at the inspected settlement site: after invoking the copy boundary, the emitted validator parses the returned copies' Vec bytes. It does not call the source/vault Ref borrow again. Repeated lane reads obtain a stored bump and later the same decoded entry lane; the final lane/page reads happen before the first write and use their old lengths. No pair of sites has been proved to demand different results from equal arguments. Conversely, inspecting these sites does not prove that all account/seed/byte constraints can be realized together.

The exact first unresolved joint observations, for one common tuple, are:

```lean
AccountInfo.try_borrow_data (MasterInfo12 info pool) = .ok (.Ok guard,release)
Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice chosenMasterBytes)
Pubkey.to_bytes info.key = .ok master.identity.pool
Pubkey.create_program_address
  (MasterSeeds12 master.identity.asset_mint master.bump) pool = .ok (.Ok info.key)
```

`chosenMasterBytes` must be the result selected by the codec goal. The compiled master boundary proves the successful helper if these observations hold, but does not provide a single tuple and carried-cell map realizing them together with all round-10 hypotheses. The subsequent lane's stored-bump/image/PDA observations, page validator, mint/token bindings, plan and copy-return validation are also not composed. These are outstanding environment obligations, not a counterexample or evidence that any adopted row is false.

| Required result, in order | Status for ONE common execution |
|---|---|
| load | not proved; conditional positive master helper only |
| ExistingSamePage selection | not proved |
| plan | not proved |
| settlement | not proved; copy-based byte provenance inspected |
| writes | independent generalized positive helper compiled; not connected to that execution |
| `HandlerSuccess10` | not proved |
| whole antecedent, jointly with round 10 | not proved |

The independent write work continues beyond the open load item without asserting an out-of-order completed chain. There is no compiled counterexample to a stated obligation in this round. Thus no corrected per-occurrence external or replacement handler statement is proposed. In particular, repeated-read determinism is not relabelled an UNSATISFIABLE handler theorem.

## Validation and reuse

Merged `origin/future-version` first, a fast-forward from 489ff49c035 to 94fbeb09bd9. Read repository AGENTS.md, the round-11 lead review, round-10/11 records and the requested Lean definitions/proofs. Reused the lane runner and reference links. Installed Pool Funs/Types hashes were rechecked as `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc` / `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`, X21 pin 25693841f3e.

The ordered [LEAN-PATH.txt](BORROW-FIX-ROUND12-20261118-evidence/LEAN-PATH.txt) has SHA256 `26f0d6f2022baef1619f0c09da222aacf8c1e73b2b7d0fa125a113e07b22dd1b`. It starts with the lane overlay, then read-only state-rekey, rekey, vault, vcons, sraw overlays and X21 joint roots. All compile entries preserve that ordering. No old lane X20 overlay is used.

| Final target | Attempt | Exit | Wall | Peak RSS KiB |
|---|---|---:|---:|---:|
| contracts/CoreSliceIteratorModel_poolChunksM31_12.lean | BFIX12-chunks-01 | 0 | 0:00.88 | 2674956 |
| AspisDepositClosedGoals12.lean | BFIX12-goals-05 | 0 | 0:01.71 | 4609684 |
| AspisDepositMasterEnvironment12.lean | BFIX12-master-06 | 0 | 0:02.20 | 4627696 |
| AspisDepositWriteEnvironment12.lean | BFIX12-write-07 | 0 | 0:02.44 | 4617372 |

All swaps are 0; every scope has MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. Every launch checked HOLD absent and used a fresh attempt name, one capped scope at a time. The short receipts contain module/source hash, revision, attempt, exit, wall time, peak RSS, swap, cap, literal axiom output and path-list hash/order. Raw logs remain under the lane receipts on the build host.

The 19 recorded attempts include source-local elaboration failures. Goal failures concerned emitted constructor order and a reserved identifier. Master attempts replaced a broad context simplification that reached the ordinary heartbeat limit with focused index/head rewrites and a symbolic list induction; no limit was raised. Write attempts corrected scalar/array APIs and finally retained the filled-counter encoder as a defined term. Failed recovery terms are not accepted evidence. Final closures contain only the three standard logical axioms and pinned emitted external declarations, individually mapped in AXIOMS.md.

Every rerun followed a source change. The final additions to the goals file leave the previously consumed master-codec definition unchanged; the master and write proof receipts are reused rather than rerun for unrelated new target declarations. The round-10 except-handler proof and round-11 plug/frontier receipts are reused, with their original limitations. No full manifest, unchanged regression, arithmetic gate or hash/tree evaluation ran.

Mac free space was checked before every commit and merge, remaining above 160 GiB. All new proof/evidence files are additions; the only older-file edit is the requested Round 12 append to the lane record. No Rust, model, emission or Aeneas source changed. No wallet or authority operation occurred.

Out of scope: proving the closed computation goals (POOL-HASH); proving any Layer 1 clause; other execution kinds; P1-ACC, STATE-RAW and VAULT-CONFIG re-establishments. No suspension is lifted.

Next deliverable: instantiate the exact master boundary on the same carried-cell tuple, finish the lane/page codec-to-SDK composition, and compile load, selection, plan, settlement, writes, handler and the whole antecedent in that order. The independent write helper can then be applied to the actual emitted inputs/header.

Status: target not yet established.

landing check exits 0.
[LANDING.json](BORROW-FIX-ROUND12-20261118-evidence/LANDING.json).
