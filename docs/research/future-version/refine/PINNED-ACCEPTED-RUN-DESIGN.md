# Pinned recorded accepted run — Round 33 design

17 November 2026, P1-PARSE. Scoping only. Base after the requested merge:
`783df0b05e0` (fast-forward from `a6582b868d6` to `origin/future-version`).
No Lean declaration or compilation is added by this note. Code blocks below
are proposed statements, not elaborated or proved theorems.

The stronger readiness target remains
`Transport.ModelAccepts D pinnedH pinnedInput`, for the recorded input and
SHA-256 oracle. Round 32's `HonestAcceptedRun.model_accepted_run` proves
existential model nonemptiness with a constructed oracle; it does not prove
this stronger target. The route letters in **this note** are (a) verified SHA
and checker, (b) finite recorded-answer hypothesis, (c) deployment transport;
they differ from the historical route letters in `ACCEPTED-RUN-DESIGN.md`.

## 1. Fixed bytes and measured connection to the pin

Choose the **frozen devnet transfer**, not a newly generated proof and not the
PIN2 mutant-corpus transfer. The retained source is the Git object tree
`origin/aspis-next = ea976ef67b607cd4895de3663cc24d4e05965f87`, under
`evidence/aspis-freeze-20261112/devnet/receipts/ASPIS_spend/` (abbreviated R).
It is readable with `git show <revision>:<path>` despite this sparse checkout.
The current pin record describes later client-side prover changes,
owner-approved, and records the on-chain emission as unchanged from the first
pin `3df10bfced17`. These receipts concern deployment `3d700effcab`, **not a
transaction executed against the pin's ELFs**.

The exact selection and proposed transparent definitions are:

| Component | Bytes / construction |
| --- | --- |
| Uploaded buffer B | `transfer-settle-recording.json`, `pre.accounts` entry with key `BXPm4FMDzSz9iyRui6DsMANWeSWhiQnSkRqwYCNgkVYf`, base64-decoded `data_base64`; 56,503 bytes |
| `pinnedInput.stored = b` | B's half-open slice `[688,56503)`, exactly 55,815 bytes, starting with `ASPIS\x00\x00\x02`; the first 688 bytes are the afterstate, not stored proof bytes |
| Statement bytes s | The transfer public bytes independently extracted by R-BIND from the plan/recording/settlement; use the literal blocks in `lean/refine/bind` and `refine/r-bind/extracted-fixtures.json`, not a replacement encoding |
| `pinnedInput.statement` | `Semantic.publicOfBytes s`'s successful value: `pubBytes := s`, `tag := 2`, with the frame-size proof; s has 1,520 bytes including pool/deployment/destination flag suffix |
| `pinnedParsed` | The actual successful `AspisOneTx.parseSummed b` result, to be constructed/proved by codec/readback lemmas, with no assumed parser success |
| `pinnedInput.proof` | `Messages.baseMsgs b pinnedParsed`; row 33 is internally synthesized by R33. `Join.model_accepts_off33` permits comparison with `Messages.msgsOf D X ... H` without making this data depend on H |

Byte identity fingerprints, measured in this round by reading retained blobs:

```text
B sha256       1f30732f887ce3bbd1bcfdeb1732a43f0461ce1061c953dce6258de98910089c
b sha256       bead4f8d77be4742705ff3a5748deb759f958ce3071332739059f6a3bb486d56
s sha256       56d20e1952fc1a35176502105d32c0ea55b4797fdc403d8b754225ffbc35338f
recording sha  55f05521a34225fc7e69116b3f9cace38caedc99c13064555d8a2fdb7c3ec6f9
```

Transfer settlement signature:
`2UN82ys58uXKAWWRovbYpxb4mp8nrPKNkZE5ViCR24ugcW7jfKeqEcYQT742Gs5zqrcr6VoqRsfJMGYqtpZCzcht`,
slot **521356085**. Proof page:
`9gizh9CjPrDKBD1j2oFEh8fUGTh8oX9tvQ4FmB8Ckyju`.
`transfer-proof-plan.json` records offsets `off_nodes = 28359` and
`off_certificate = 55431` relative to b. Their uploaded-buffer B offsets are
29047 and 56119, respectively. Round 34 corrects the earlier interpretation
of those plan fields as B-relative offsets; the selected bytes and hashes
are unchanged.

The 16 writes are **15** `transfer-proof-upload-{0..14}-transaction.json`
transactions, 3,763 bytes each at offsets `3763*i`, plus the 58-byte tail at
56445 in `transfer-open-transaction.json`. There is no upload-15 file.
This round decoded each WRITE `[01, seed_len, seed, offset:u32le, payload]`,
checked the target key and successful transaction metadata, and checked exact
nonoverlapping coverage `[0,56503)` and byte equality against B. This is a
read-only byte inventory, not a new chain-finality proof. R-BIND already
records finalized settlement provenance and the corrected public parse;
those existing Lean proofs were not rerun. The first F1B semantic-start hash
request contains s as its 1,520-byte part and b's root `[16,48)` as its last
part; their identities were also checked here.

The evidence chain to the **pinned emission accepting these bytes** is measured:

1. The frozen transaction record supplies the uploaded B, settlement context,
   verifier CPI, logs and result. `fixtures/f1_fixtures.py` constructs the
   seven-account verifier CPI fixture from that record, preserving account
   data, flags, instruction bytes and slot. This is the relevant program-level
   fixture `transfer-settle`, not verify-level `transfer-none`.
2. F1B at `d634ff96a62`, record branch
   `aspis/f1-r2ib-20261115` commit `12cac78c4605e422c6b91f1ed60983b245900976`,
   executes the emitted entry, direct adapter, source-pinned host Rust and
   deployable verifier ELF on the nine frozen recorded invocations. Transfer
   succeeds; the direct adapter returns `Ok(Some 792-byte array)`; entry,
   Rust and ELF have one identical 792-byte return payload, SHA-256
   `dd9d79e9b0cf49b756e2ce2e3327f39d09bf77f948224c451421f825cd9a6dfc`.
   See `evidence/aspis-extraction-20261112/f1-fidelity-verifier/r2ib/README.md`
   and its `results/program/{link.tsv,observations.json}`.
3. F1B's Funs/Types hashes are exactly the pinned verifier's hashes below.
   Its dependency comparison carries forward the 326 verify verdicts and 14
   PIN2 digest/step comparisons through 954 unchanged declarations; those
   tests were **not rerun** by F1B and are not substituted for frozen-transfer
   program evidence. The F1B program run itself retains the frozen-transfer
   digest pairs inventoried below.
4. F3F (`origin/aspis/f3f-20261115`, commit
   `d0c8e67a01c1f40e8ef84713c1d919bdddc883d4`) records final-source host/SBF
   digest agreement: 80 verifier runs, 34,904 digests; see
   `evidence/aspis-extraction-20261112/f3-hostsbf/final/README.md`.
   The original 66-input suite includes frozen recorded calls; separate seven
   R2I and seven R2I-B settlement replays are separately labelled inputs.
   Do not identify their contexts merely by fixture basename.

Read-only host hashing in this round confirmed the first-pin verifier files
at `W/x7/runs/cand-ad4956469732/verifier/aeneas/raw/AspisX1/`:

```text
Funs.lean  7f1be3f7d253e6aadbc02e4716d33259daa288e91bab61327dff507911f662b3
Types.lean 83070ddae5aa244752ff2f7a6ef7f63d4d06980fd42a981bd5cf6b7c958edd40
```

All four links are provenance/testing evidence. F1 substitutes executable
realisations for opaque externals and runs native compiled Lean; it does not
produce a kernel theorem for the original external declarations. Neither
F1/F3 agreement nor a successful frozen transaction proves `ModelAccepts`.

## 2. Route (b): finite-answer conditional model acceptance

The near-term statement should be exactly the following, once the literal
data/table are installed. `recordedPairs : List (Bytes × State)` is transparent
request/reply data from the selected **F1B frozen transfer** file, with each
request flattened in slice order and each output converted byte-preservingly
to the model's 32-byte State. It contains no acceptance/check proposition.

```lean
def RecordedAgreement (H : Bytes → State) : Prop :=
  ∀ p ∈ recordedPairs, H p.1 = p.2

theorem pinned_model_accepted_run_of_recorded
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (hrecord : RecordedAgreement H) :
    AspisRefine.Transport.ModelAccepts D H pinnedInput
```

D and H are data parameters. **The only proposed hypothesis is hrecord**, the
finite agreement explicitly authorized in this brief. Do not add parse,
sampler-success, arithmetic, Merkle, semantic-endpoint, no-collision or
acceptance hypotheses. All those obligations must be proved for the literals.
This exact theorem is a plan, with no source file/line or axiom audit yet.
It does not require the emitted-library contracts because it targets the
model directly. Decoder-dependent behaviour must be audited in that proof;
Round 32's arbitrary-D result is not itself a proof for this fixture.

With a named actual-oracle choice `pinnedH`, specialization has the form:

```lean
(hrecord : RecordedAgreement pinnedH) →
  AspisRefine.Transport.ModelAccepts D pinnedH pinnedInput
```

`RuntimeSha256Value.digest pinnedH` ties that oracle to the external runtime,
but **does not discharge hrecord**. Its exact definition is
`contracts/RuntimeSha256Value_digest.lean:12`:

```lean
∀ parts, (do let h ← solana_sha256_hasher.hashv parts
             solana_hash.Hash.to_bytes h) =
  .ok (bytesOf (pinnedH (flatten parts)))
```

There is no executable SHA specification on the right. An opaque runtime
operation cannot be reduced to the recorded outputs from this contract alone.
Adding runtime to the conditional theorem leaves finite recorded answers as
an explicit additional assumption; this must not be reported as the original
hypothesis-free stronger gate. Until route (a) supplies a specification and
runtime bridge, `pinnedH` is a designated runtime oracle with a contract,
not an already available transparent, proved SHA implementation.

### Pair inventory and exact coverage boundary

Inspected at F1B's immutable record commit, prefix
`evidence/aspis-extraction-20261112/f1-fidelity-verifier/`:

| Retained file / evidence | Count and content | Sufficient by itself? |
| --- | --- | --- |
| `r2ib/results/runs/s1/program/transfer-settle.lean.digests` | **1,081** calls, **1,081 distinct flattened addresses**, zero conflicting outputs; every ordered input part and all 32 output bytes retained | Complete emitted test-run table; candidate model table, with symbolic coverage still open |
| Same directory `withdrawal-settle.lean.digests` | 1,057 calls / distinct addresses, zero conflicts | Different recorded input; not needed for chosen transfer |
| Original F1 / F1R S3 accepted `transfer-none`, `withdrawal-none` | 1,072 / 1,060 calls; full ordered pairs, 14-input step/digest comparison | **No** for this selection: re-packed PIN2 proofs/statements, different addresses |
| F3 / F3F digest records | Full 32-byte outputs, part counts/lengths and first two bytes of each part, in order | **No** full input addresses; F3D is not a request/reply table |
| Transaction upload/settlement receipts | Full proof/account/instruction data, no internal SHA call table | Input provenance only |

Selected transfer table raw-file SHA-256:
`cc5f575e8a9ba98daa634ca42a6b2b128ae5e224c0dfe3d7a57ac138611e0453`.
Withdrawal table SHA-256:
`b2ac77d239b3c6883b9dc269d1d2e74b17e363f0a3bf18a0292be1054e9733df`.
Counts were recomputed by splitting each line at TAB, splitting input parts
at commas, hex-decoding, concatenating parts, and counting addresses and
conflicting replies. No verifier or SHA computation over these requests ran.

The transfer's measured breakdown is **879 parent hashes + 66 leaf hashes +
136 transcript hashes = 1,081**. Leaves: 44 with part lengths `(2,128,32)`,
22 with `(2,480,32)`. Parents: `(1,32,32)`. Transcript: 94 `(32,1)` squeeze/
advance calls and 42 start/absorb calls (including semantic start
`(38,1,4,1520,32)` and opening start `(29,1,32)`). Withdrawal has 855 parents,
66 leaves, 136 transcript calls. Older PIN2 transfer's 870 parents is not the
frozen transfer's 879.

**Answer to “every model query?”:** the retained records contain complete
pairs for every hash call of this emitted transfer execution. They supply the
candidate data for all three model query families. No model-address inclusion
certificate has been proved or generated here; therefore confirmed coverage
of *every model query* remains **unestablished**, not “1,081 proved covered”.
1,081 is a measured source-run count and the candidate full-table count;
the exact model trace count and any extra/unneeded pairs must be derived
symbolically. No missing recorded pair within the emitted trace was found.
F3 cannot fill a missing address from its truncated part summaries.

### Symbolic address derivation and acceptance plan

1. Install literal blocks for b, s and recorded pairs, with independent byte
   identity checks. Reuse R-BIND public readback and the compact semantic and
   opening codec lemmas for `pinnedParsed`; prove canonicality, lengths and
   node padding by small block facts. No full 55,815-byte parser reduction.
2. Generalize the **method**, not the zero-challenge instance, of
   `HonestCausalTranscript.transcript_entry`, `program_result`, `forty_rows`
   and `HonestCausalOracle.{ordinary_trace,answers,consistent}`. Describe each
   reached state/message and its framed absorb/squeeze/advance address from
   the previous recorded replies. Prove each next-step lookup from hrecord
   by symbolic Program induction. The resulting address list is a separate
   constructor over these finite states and frames, not
   `(eval pinnedH verifier).1` evaluated to obtain a list.
3. Include row 0 start, semantic rows, row-26 reseed/opening start, row 31's
   **eight** block/advance pairs and selected continuation, and row 33's
   internally derived claims plus six certificate rows. Reuse
   `R1QuerySampler.chain_out/chain_reads` and the accepted-run scanner proofs.
   Prove the observed 22-query scan result from small word facts; do not
   assume it or discard speculative block reads merely because success was
   reached in block 2. The single H answers all addresses consistently.
4. For each tree, symbolically compute sorted query positions and sibling
   consumption by integer index lemmas. Define leaf addresses from existing
   tree tags/payload/salt bytes and parent addresses from tag 0x12 and the
   two recorded child digests. Generalize the runLevels/slot composition
   used in `HonestMergedWire.authenticated`; do not materialize depth-18 full
   trees. Check all supplied nodes/padding and final roots, retaining exact
   first-occurrence/duplicate handling. Prove address inclusion in the table
   at each hash bind. The constructed `HonestMergedOrder.queries = 4*i` and
   forced-zero roots/oracle are not this run's queries or SHA values.
5. Prove parsed semantic, boundary, fold, first-batch and six final-pair
   equations for the actual recorded challenges using symbolic identities
   and small field-operation certificates with proved checkers. Round 32's
   `HonestVerifyAssembly.verify` and `HonestDecisionAssembly.forward` can
   assemble successful components; its zero-challenge semantic/equation
   theorems do not specialize to these arbitrary recorded challenges.
6. Prove the full address-list/read inclusion and oracle-agreement transport
   by Program induction (including address repetition). Then assemble the
   unchanged decision and `ModelAccepts`, audit the full statement and
   `#print axioms`. It is legitimate to use a transparent finite table
   oracle as an intermediate, but acceptance under that oracle must itself
   be proved; it cannot be another hypothesis.

This yields exact model addresses without kernel evaluation of the whole
verifier, and makes a missing pair an explicit inventory failure. Set/list
inclusion suffices for the conditional Boolean acceptance transport; retain
order/count separately. It does not prove adaptive experiment equivalence or
license transporting a probability law from equal decisions.

Planning estimate, not a measurement: literal table/provenance packaging
1–3 worker-days; symbolic transcript/address and merged-tree certificates
3–10 days; concrete arithmetic/checker integration and final acceptance
roughly 1–4 additional weeks, with substantial reuse uncertainty. A small
first-row and first-tree prototype should refine this estimate before any
full certificate work. About 1,081 pair lookups, 66 leaves, 879 measured
parents and 40 transcript rows are the scale; SHA compression proofs are
excluded from route (b). Small generic/one-block statement compiles should
fit warm 8 GiB slots; no wall/RSS prediction for a full proof is established.

## 3. Route (a): verified SHA-256 and a proved efficient checker

Long-term, define an explicit bitvector/byte SHA-256 specification, including
padding/64-bit bit length, big-endian word loads/stores, wrapping 32-bit
operations, message schedule, 64 compression rounds and chaining. Prove a
usable implementation equivalent to that specification and a byte-preserving
model-State map. Link the runtime contract to this specification through a
named external/runtime trust fact or a verified runtime implementation;
proving a pure algorithm does not prove what the opaque syscall does.

Then prove a certificate checker sound for recorded requests and SHA replies,
with explicit coverage and repeated-address consistency. To be practical,
prove local compression/round/word certificates and compose them, sharing
common blocks where justified. Prove the checker implies the finite answer
facts and the model's parser/arithmetic/Merkle successes. Budget on padded
compression blocks, not merely 1,081 calls: some inputs are thousands of bytes,
while every 65-byte parent already needs two padded blocks. Generated
certificates are untrusted data; a Rust/native generator's success alone
cannot be a premise-removal proof. Kernel checking must use proved efficient
lemmas/checkers, no `native_decide`, `ofReduceBool` or thousands of whole-SHA
reductions. First test one compression certificate and one actual parent,
then a chunk, then composition, under the resource policy.

`pkg/F1/Sha256.lean` is an execution-oriented starting point: UInt32/ByteArray,
constants, schedule, compression and padding; its header names FIPS 180-4 and
NIST CAVP/random Rust comparison tests. It is **unverified**: no equivalence
to an independently specified SHA function, no checker-soundness proof, and
no proof linking its result to the original opaque `hashv`/`Hash.to_bytes`.
F1's test-only external realisations are never imported by the refinement
proofs. Native execution of this code, or its location in a `.lean` file,
is not a kernel certificate. Reuse its algorithm/tests as engineering input,
not as discharged RuntimeSha256Value evidence.

Estimate: a separate multi-week proof/checker project (roughly 4–12+ weeks,
possibly longer with runtime/specification integration); benchmark a local
round certificate first. No heavy compile/evaluation is authorized by this
estimate. Route (a) can ultimately remove the recorded-answer hypothesis
relative to the explicit runtime/specification boundary. It does not by
itself prove source refinement, collision exclusion, or a security bound.

## 4. Route (c): deployment transport on this recorded input

The current theorem is `AspisRefine.Stage2.deployed_acceptance_oca_lib`,
`lean/refine/AspisStage2TransportOCALib.lean:66`. Its full interface is D/X,
six named library contracts (`sliceArrayNe`, `arrayMap`, `chunksExactU8`,
`unwrapOrElse`, `tryReserveExact`, `rangeClone`), context c, oracle H,
`RuntimeSha256Value.digest H`, and:

```lean
accepted : ∃ out, r1_pool_adapter.owned.stage2_owned
  c.program_id c.accounts c.data c.current_slot = .ok (.Ok out)
```

Its conclusion is exactly:

```lean
∃ input, RustAccepts c H input ∧
  (Transport.ModelAccepts D H input ∨ Bad D X c H input)
```

**It yields ModelAccepts ∨ Bad.** There is no free collision-negation result.
`Bad` is the all-three-tree existential leaf-duplicate collision image
(`AspisJoinCollisionImage.lean:58`); prove its negation for these finite
payload/digest addresses by the exact criterion, not by asserting generic
SHA collision resistance. Also identify the existential input with
`pinnedInput` through `Stage2.InputImage` and `Join.model_accepts_off33`.
InputImage preserves b, public bytes and erased off-33 messages, not just a
verdict. Unlike the historical six-endpoint design, the current lib theorem
has the semantic evaluation fact discharged by
`SemBFact_evaluate_with_selectors ContractMap`; do not add an obsolete hsem
premise. Contracts remain assumptions, not test conclusions.

The required Rust-level evaluation is **the pin's emitted stage2_owned on the
actual recorded verifier CPI context**: program id, seven accounts with full
pre-state and correct flags/borrow representation, CPI data, slot 521356085,
not just `one_tx.verify_unobserved` on a packed proof and not Pool entry data.
Use the existing entry/adapter cuts to reduce this to small serializer/parser,
arithmetic and hash facts. The 688-byte afterstate and full proof account
remain necessary in c even though model b omits the afterstate prefix.
F1B measures the relevant program/direct-adapter results with executable
externals; it does not prove this equation in the original emission.
A host Rust or SBF rerun can diagnose/pin inputs but cannot certify it.
Opaque hash operations still need runtime/recorded digest facts or route (a).
Thus route (c) is not a cheap replacement for the missing concrete accepted
execution proof; it additionally needs all six contracts, input identification
and finite Bad exclusion. Existing source-to-model transport is reusable;
the concrete emitted evaluation remains substantial and uncosted.

## 5. Recommendation and validation boundary

Proceed with route **(b)** as the next explicitly conditional milestone:
install literal bytes/pairs, prove symbolic address coverage, then certify
actual arithmetic and assemble acceptance. Record the agreement hypothesis
in the theorem name and handoff. This demonstrates model acceptance on the
real recorded bytes **under the stated finite answers**, and does not close
`pinned_model_accepted_run` for the actual SHA runtime. Route **(a)** is the
planned way to discharge those finite answers relative to a clearly stated
runtime/specification bridge. Route **(c)** connects to the emitted deployed
path under its contracts, initially with the collision alternative, and
requires a separate concrete emitted evaluation and Bad exclusion.

No route establishes a probability/security result merely from one accepted
run. No model parameter, public binding or release target changes here.
The first next deliverable is a literal-data manifest and a generic
Program agreement/first-row address lemma, followed by one actual merged-tree
chunk; review those before generating the full concrete acceptance proof.

Validation actually run: read complete `/Users/dominic/ZK/AGENTS.md`; fetch
and fast-forward merge; inspect current theorem definitions/statements,
R-BIND provenance, immutable F1/F1R/F1B/F3/F3F records; local Python byte/count
inventory and 16-write readback comparison; read-only host SHA-256 identity
check of the two emitted verifier files. No new SHA pair evaluation, verifier
execution, Rust/SBF build, large certificate generation, key/account action,
new theorem, axiom, assumption declaration or Lean compile ran. The historical
F1/F3/R-BIND/Round-32 results are reused as labelled evidence, not revalidated.
No host object imports were used, so no LEAN_PATH or HOLD admission was
needed. New compile target/command/source hash, exit, wall, peak RSS, swap and
`#print axioms`: **not applicable**. A future compile must check HOLD, run the
environment checker, use the bind-first lane overlay and prescribed 8 GiB
no-swap slot; it must record the exact statement, source hash and axiom audit.

Status: target not yet established.
