# Model accepted-run witness — Round 19 design

16 November 2026; P1-PARSE; source base `ec90a76b500ebda4aca79c4e6bde01dab325c2c4`,
after fetching origin and fast-forwarding `aspis/p1-parse-20261116` to
`origin/future-version`. Scoping and source inspection only. No new Lean
source, theorem, compilation, concrete verifier evaluation, or runtime test.

## Obligation and recommendation

The accepted-run row in [ASPIS-PIN-READINESS.md](../ASPIS-PIN-READINESS.md:160)
asks for a compiled accepted model run from a pinned proof. The mathematical
sub-obligation is that the **corrected** model accepts some input. Its precise
predicate is `AspisRefine.Transport.ModelAccepts`, defined at
[AspisDigTransport](../lean/refine/AspisDigTransport.lean:57) (module
`AspisDigTransport`):

```lean
(eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)).2 = true
```

Use the corrected public carrier from `lean/refine/bind`, ahead of the old
model objects. A parser witness, a first-fold witness, an accepted Boolean in
a constructed record, or non-vacuity of the query-budget premise is insufficient.

**Recommend route (a), symbolic construction of an honest run, with an explicit
sampler-abort split. Stop the requested unconditional EVERY-H acceptance item:
it is false.** First prove symbolic completeness on successful sampling and
construct one successful oracle/run jointly. This is the most reusable way to
establish model nonemptiness without evaluating a 55,815-byte verifier term.
It is a substantial new proof project, not a small wrapper around a located
completeness theorem. Do not mark the readiness row closed from a conditional
completeness theorem or from an artificial-oracle witness alone: the row also
requires pinned-proof provenance. Preserve that as a separate final gate.

The source-level counterexample to unconditional completeness is the oracle
`Hz : Bytes → State := fun _ _ => 0` (State is a 32-byte function).
Every squeezed block has eight zero words. At row 31, the scanner retains only
index 0, reaches 64 draws, and returns `.error 1`, never 22 distinct indices.
`OraclePortSelectedDraft.queries` accepts only `.queries (.ok bs)`, so
`dV_aspisR33` rejects regardless of the honest witness or proof messages. An
invalid row constructor also rejects. This is a mathematical source analysis,
not a newly compiled counterexample. No universal-H theorem should be attempted
or silently restated as one with acceptance assumed.

## Exact deliverables and scope

The following is the exact proposed **model nonemptiness** theorem, in the
existing namespaces (specification only; not elaborated in this round):

```lean
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4

theorem model_accepted_run (D : LiteralByteProtocol.Decoder) :
    ∃ (H : Bytes → State) (input : Input),
      AspisRefine.Transport.ModelAccepts D H input ∧
      (eval H (AspisR33.exp D (Program.done input : Prover))).2.2 = true
```

There is no acceptance, Checks, semantic-endpoint, collision-free, runtime,
completeness, or honest-run hypothesis. `D` is the decoder parameter already
present in the model; it is data, not a completeness contract. Construct the
input on the corrected carrier and prove its public decode and valid spend
independently. The second conjunct follows from the first using
`Transport.experiment_acceptance` (`AspisDigTransport.lean:60`), not by replaying
the recorded experiment. `hq_of_done` gives query budget zero but contributes
no acceptance fact. A constant prover here witnesses pointwise existence; it
is not an honest prover algorithm working for all H.

This establishes that the exact model acceptance event used by `AspisR33.exp`
is inhabited. It does not establish SHA-256 acceptance, a real deployed run,
universal honest-prover success, an acceptance probability lower bound, source
refinement, or the security/release target. The existential H must be constructed
with consistent answers at repeated addresses; a list of independently chosen
challenge values is not an oracle witness.

For the full readiness row, retain a second, stronger, exact target:

```lean
theorem pinned_model_accepted_run (D : LiteralByteProtocol.Decoder) :
    AspisRefine.Transport.ModelAccepts D pinnedH pinnedInput
```

Here `pinnedH : Bytes → State` and `pinnedInput : Input` are future transparent
data definitions, not new hypotheses or opaque acceptance constants. Their
required specification is: `pinnedH` is the actual SHA-256 value oracle;
`pinnedInput.stored` is the independently retained full pinned proof;
`pinnedInput.statement` is its byte-preserving corrected public abstraction;
and its proof messages are the existing `Messages.baseMsgs` for the parsed
stored proof. The data definitions, proof/public hashes, artifact identity and
stage-2 context must be supplied before this target is reviewable. No such
full pinned fixture has been selected or proved here. This target is stronger
than an arbitrary-H nonemptiness witness; do not substitute one for the other.

A future completeness statement must quantify a **causal oracle Program**
constructed from a valid spend witness, and split outcomes: successful sampling
implies acceptance; exhausted/invalid sampling implies the actual rejection.
Its good-sampling condition must mention only independently defined sampler
outputs, not `ModelAccepts`, `FinalPartR33`, or a structure containing the desired
checks. Prove that condition for the chosen oracle/run; merely assuming it leaves
nonemptiness open. This is a proposed intermediate interface, not a compiled
statement or an additional allowed release hypothesis.

## Route comparison

Engineering estimates below are planning ranges for an experienced proof
worker using warm cached objects, not measurements or resource authorizations.
Every eventual compile still uses the lane slot, HOLD check, bind-first
LEAN_PATH, 8 GiB/no-swap cap, and smallest-target-first cadence.

| Route | Existing evidence and missing work | Estimated cost / risk |
|---|---|---|
| (a) Symbolic model completeness | No end-to-end honest-prover acceptance lemma found. Build witness-to-trace, polynomial/fold/sumcheck identities, serialization/readback, authenticated openings, and causal sampler composition; then exhibit successful sampling. | Initial interface/abort lemmas: 1–3 days. Full construction: roughly 2–6+ person-weeks; high integration uncertainty. Small generic modules should be feasible with the existing cap, but no whole-proof resource estimate is yet measured. Unconditional every-H acceptance is false. |
| (b) Tiny synthetic spend | A small semantic statement does not shrink this proof format, tree universe, query count or 40-row schedule. Zero fields can simplify algebra symbolically; they do not remove parsing, semantic constraints or authentication. | Syntax witness: perhaps 1–3 days using round-trip lemmas; full acceptance still days to weeks of symbolic work. High risk of mistaking parser/first-fold inhabitation for a valid spend. No justified cheap normalization route. |
| (c) Recorded deployed run | Need pinned full bytes/context, actual emitted stage-2 acceptance, runtime hash contracts, open semantic endpoint, five library contracts, and exclusion of the OCA collision alternative on this run. A chain receipt is not the Lean equation. | Provenance inventory: 1–3 days if artifacts exist. Certified hash/evaluation infrastructure and stage-2 composition: weeks, plausibly longer; no honest bounded kernel-evaluation estimate from byte length alone. High dependency and trust-boundary risk. |
| (d) OLD witness + R33-NV | Correspondence already compiled; no accepted OLD Aspis witness found. Need an OLD accepted proof satisfying the exact row-33 shape equation. | Transport wrapper: hours after such evidence exists, with a small focused compile. Producing the missing witness costs essentially (a) or (c); currently no shortcut. |

### (a) What was actually found

Inspected `AspisR33*`, `AspisRec40*`, corrected bind copies, readiness and
R33-NV records, plus R1 completeness/honest/non-vacuity candidates in the Git
tree and read-only host `W/x6/ported-src`. Relevant statements:

- `AspisR33Decision.lean:83`, `accepted_detailsSR33`, decomposes an acceptance
  hypothesis into guard, parse, queries, Merkle and arithmetic successes. It
  does not build any of them. `verifySR33_accepted` at line 50 also runs in the
  acceptance-to-checks direction.
- `AspisR33Checks.SelChecks` and its transport theorems carry boundaries,
  semantic equations, first batch and final sumcheck facts. Assuming that
  structure as an honest-prover premise would carry much of the target.
- `AspisR33FailureBoundModel.hq_of_done` proves only a query budget.
  `ASPIS-FAILURE-BOUND.md:572` explicitly records missing completeness;
  `RECORDED-EXPERIMENT-40.md:1120` explicitly records no compiled honest run.
- R1 `OraclePortHonestRowsC4.roundtrip` is a symbolic semantic framing
  encoder/parser theorem. `OraclePortHonestStoredC4.parser_nonvacuous` at
  line 78 witnesses parsing a zero-field **old R1-format** wire, not spend or
  Merkle acceptance. Its module comment states this limitation.
- `GSByteJointSpendExtractorCompleteness.extract_of_read_noHit` assumes
  matching/semantic checks, accepted pairing, no classifier hit and successful
  decoder bank; it proves extraction, not prover/verifier completeness.
  `RawRecordedPublicSpendExtractorCompleteness.extract_of_checks_noHit_bank`
  similarly requires terminal `Checks`.
- `R16DecisionCheckpoint.honest_accepts` at line 94 accepts a construction-owned
  first-match checkpoint only. It omits the full semantic/parser/Merkle/final
  verifier and cannot be used as an OLD Aspis witness.
- `ActualAllocationNonvacuousM10.literal_count` concerns an accepted-flag
  `RunView` manufactured by `ActualAllocationExtractorM10.acceptedRun`; the
  latter explicitly disclaims production by a protocol experiment.
  `R1FinalSoundnessBinPerQueryDecision.true_decision_counterexample` uses a
  freely chosen always-true decision, not the fixed Aspis decision.

The readiness/R33-NV reference to R1's “joint accepted fixture” does not supply
an importable Aspis completeness theorem or witness in this inspected closure.
No theorem with that exact role was located. This is a bounded search result,
not a claim about every untracked artifact or historical branch. If that fixture
is supplied, audit its entire decision/public carrier and hypotheses first;
its name alone is no reuse evidence.

Abort evidence was inspected directly in host sources `R1UnifiedSampler.samp`
(row 31), `R1QuerySamplerBridge.sampler`, `R1QuerySampler.chain`,
`AspisV8R19/SamplerWords.words`, `AspisV8R19/Q22WordScan.{keep,scan,finish}`,
and `R0C/V3/Q22Law.scanOut`. A future completeness construction also needs to
inspect all other exceptional challenge/domain cases; removing the query
obstruction alone is not a proof of completeness.

### (b) Why a tiny statement is not a tiny verifier run

`AspisOneTxSummedLayout.acceptsSummed` at line 26 requires exactly 55,815 bytes;
`parsedSummed_length` at line 72 proves that length. The layout retains 22
openings of 832 bytes, node capacities 296/296/254, and a 384-byte six-round
certificate. Queries range over `Fin 262144`; the model runs 40 rows. A minimal
spend cannot set these dimensions to zero. Shortening the wire rejects before
arithmetic. An all-zero wire is not an honest spend proof; even a header-correct
zero-field parse leaves all substantive checks open. A symbolic repeated-zero
construction may be useful for algebra/parser lemmas, but its full verifier
must not be normalized as one giant term. Do not change model parameters or
public binding to fit a synthetic fixture.

### (c) Deployment transport has two additional qualifications

The actual conclusion of
`AspisStage2TransportOCASix.deployed_acceptance_oca_six` (line 105) is:

```lean
∃ input, RustAccepts c H input ∧
  (Transport.ModelAccepts D H input ∨ Bad D X c H input)
```

It requires data D/X/c/H; the still-open guarded `hsem` family; contracts
`sliceArrayNe`, `arrayMap`, `chunksExactU8`, `unwrapOrElse`, `tryReserveExact`;
`RuntimeSha256Value.digest H`; and the actual emitted equation
`∃ out, stage2_owned c.program_id c.accounts c.data c.current_slot = .ok (.Ok out)`.
The contract justifications/trust rows remain those in the Round 18 record.
No query-budget hypothesis is needed for this pointwise deployment theorem.

Thus recorded devnet acceptance plus this theorem alone does **not** give
ModelAccepts. `Bad` (`AspisJoinCollisionImage.lean:58`) is an existential
`Collision.LeafDupColl` over all three authenticated payload trees of the
actual parsed/query image. Prove its negation for the image, e.g. by certified
finite address/value checks and the definition's exact collision criterion;
a generic SHA collision-resistance assertion or a probability upper bound
cannot discharge this pointwise obligation. Open `hsem` also cannot be filled
by assuming the fixture's desired semantic checks as a new contract.

Rust/native execution or chain finalization can find/check data externally,
but cannot certify the Lean emitted-acceptance equation. With opaque emitted
hash externals even concrete reduction is not a closed evaluation: contracts
and certified digest facts are needed. Feasible proof engineering would use
symbolic loop/codec/arithmetic lemmas and independently checked small
certificates for concrete operations, never whole-verifier kernel reduction.
SHA-256 blocks, Merkle hashing, fields and full account/context assembly may
dominate despite a fast native runtime. No CPU/RSS number is claimed here.

R-BIND gate 1 (`R-BIND-ROUND3.md:174–210`) proves corrected PUBLIC-PARSE acceptance
of extracted public bytes (1520/1524), from the 12-Nov freeze deployment
`3d700effcab`. It proves neither the 55,815-byte proof nor emitted stage-2
acceptance at the 16-Nov pin `3df10bfced17a0b4a4ef65c638c03291e0d46cc5`.
Byte/artifact correspondence must be established before promoting those
historical fixtures to the pin.

### (d) Exact transport requirement

Corrected `bind/AspisR33Correspondence.lean:160`, `old_accepts_new`, requires
both OLD acceptance and

```lean
pf 33 = AspisR33.derived33 stored
  (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub pf 33)
```

and concludes NEW acceptance on the same input/H. `run_effective` at line 140
instead identifies NEW with OLD on `effectiveProof`; it does not turn arbitrary
OLD acceptance into NEW acceptance. The pointwise H-dependent effective proof
is not a causal prover transformation. Bare OLD existential acceptance without
shape does not suffice. The R33-NV search record at
`R33-CORRESPONDENCE.md:71–92` agrees with this round's search: the missing OLD
Aspis accepted-run theorem remains open.

## Next work and validation boundary

1. Prove the small all-zero query-failure lemma and its R33 rejection corollary;
   compile the generic sampler lemma first. This documents the false universal
   target without touching a large proof or weakening the verifier.
2. Specify a witness-holding causal prover and prove symbolic forward identities
   through one row/reader, then the dependent bridge. Reuse parser round trips
   and first-fold algebra with their exact scopes. Audit sampler success and
   repeated-address consistency before committing to a full constructor.
3. Construct a valid spend/public/input and one consistent successful oracle;
   prove `model_accepted_run` with no assumed check bundle. Audit axioms and
   corrected dependency identity. Separately discharge the pinned-input/SHA
   target using retained fixture provenance and certified small facts.

No compile launched in Round 19: targets, commands, source hashes, exit/wall/RSS,
swap and new `#print axioms` outputs are **not applicable**, not zero-valued
measurements. No host HOLD/admission check or environment/emission hash check
was needed for a launch. Host access was read-only source inspection. Existing
Round 18/R-BIND/R33-NV results are cited as prior evidence, not revalidated.
No full replay, large reduction, generated certificate, Rust/SBF build or key
action occurred. No new hypotheses, axioms or proof declarations were added.

Status: target not yet established.

## Round 20 milestone ledger — route (a)

The target above is unchanged. Sizes below are estimates of new proof/source
lines (including supporting definitions), not proofs by normalization or
resource requests. The order is a dependency order; each row is reviewed by
its statement and independently compiled before its consumer. “Closed” here
means only the particular local obligation, never model acceptance.

| Order | Named obligation / intended lemma | Estimated size | Round 20 state and scope |
|---|---|---:|---|
| 1 | `scanOut_finish`, `blocks_success_iff`: block-only terminal accumulator characterizes success, length, distinctness and range | 100–180 lines | Closed in `AspisAcceptedQueryBlocks`. `GoodBlocks` is an executable condition on squeezed blocks, using the unchanged capped scanner; it mentions no acceptance/read/check predicate. |
| 2 | `row31_success_iff`, `row31_zero_error`: actual sampler evaluation and the zero-oracle abort | 60–120 lines | Closed in `AspisAcceptedQueryRow31`. Generic Params; a single function H supplies all answers. Does not construct good blocks or a good H. |
| 3 | `mask_parse`, `mask_read`: construct row 14 bytes and read back its arbitrary low-wide claim | 40–80 lines | Closed in `AspisHonestMaskReader`. First forward semantic row slice only; no full honest input or valid spend yet. |
| 4 | `honest_semantic_messages_read`: encode all 25 semantic rows with valid literal constructors; read to `SemanticPayloadView.pairs` | 150–300 lines | Closed in Round 21: `AspisHonestSemanticReader.honest_semantic_messages_read`. Arbitrary typed payloads, initial/C2 metadata and ordinary challenges; row-zero synthesis and all coefficient rows read to the existing pair view. No assumed parse/read success. |
| 5 | `honest_compact_rows_read`: construct the corrected compact stored semantic bytes, expand/read to the same messages | 200–400 lines | Closed in Round 21 for the semantic section: `AspisHonestCompactReadback.honest_compact_rows_read`. All 27 stored semantic rows (6983 bytes), per-row lengths/canonicality, unchanged compact expansion, strict prefix decoding and the same 25-message readback. Full stored-proof/input construction remains outside this milestone. |
| 6 | `honest_public_spend`: explicit witness, statement and corrected public encoding, with public round trip and actual spend relation | 200–450 lines | Closed in Round 22: `AspisRefine.HonestPublic.honest_public_spend`, `explicit_public_spend`. Positive withdrawal 2 = 1 + 1, actual `Rspend`, corrected 1524-byte public round trip and `LiteralProtocol.relation`. D is not used on this relation/codec path; no decoder hypothesis. |
| 7 | `honest_semantic_identities`: construct trace/masks/polynomials satisfying each semantic boundary, sum and transition equation | 700–1600 lines | Closed for the local construction in Round 26: `HonestSemanticIdentities.honest_semantic_identities` joins all M31 production families, direct full 136-link registry balance, actual H1 sums, exact typed C1/C2 encoding of the embedded coefficients, and every Wide flat semantic sumcheck check on the decoded constructed polynomials. R25 coefficient descent/6983-byte compact readback are reused on those cells. Selected chi = theta = mu = eta = 0 remain actual-address oracle obligations. No full stored proof, authentication, transcript or acceptance is concluded. |
| 8 | `honest_opening_rows_read`: construct circle/opening records and typed words; forward staged readers | 250–500 lines | Closed for the local construction in Round 27: `HonestOpeningConstruction` binds the placed coefficients and word, proves all six selected functional values (including honest point/extra claims), exact semantic alpha-slice alignment, actual V and both ordered encoder-fold matching equations at every index, and constructs rows 25–30 with strict staged readback. Root authentication, complete stored-proof assembly and actual transcript/oracle realization remain later gates. |
| 9 | `honest_fold_sumcheck`: first/second OCA folds, weights and six final sumcheck rounds for the constructed values | 800–1800 lines | Closed for the local algebra in Round 27: `HonestOpeningConstruction.honest_final_checks` proves the actual `FirstBatch`, exactly six constructed `(challenge,c0,c2)` rounds and `AspisAcceptance.FinalCheck` with the actual relation/query claims, for any ordered 22-query vector. Both ordered folds, degree-six coefficient payloads and boundaries are constructed, with no check or acceptance premise. Certificate bytes, R33 row-33/34–39 shape/readback and the causal program remain in milestones 10–11/14. |
| 10 | `honest_sparse_merkle`: construct full committed words and sparse authenticated openings/frontiers, ordered siblings and padding | 450–900 lines | CLOSED locally in Round 29: `HonestChosenAuthentication.chosen_authentication` constructs one stored authentication wire with actual packed C1/C2/V openings and the 296/296/254 slots at mergedStart; all three unchanged verifyMerged calls and verifyMergedAll return true. Roots are computed from full, query-independent payload families under the same H. The actual explicit-oracle row-31 result decodes to exactly the authenticated vector. Full parse/semantic/certificate readback remains milestone 14. |
| 11 | `honest_causal_program`: compose the constructed rows with actual transcript/state transitions and explicit abort branches | 350–700 lines | CLOSED locally in Round 30: `HonestCausalTranscript.forty_rows`/`program_result`, `HonestCausalSemantic.read`, `HonestCertificate.aligned` and `HonestStoredAlignment.reached` construct the actual forty-row R33 schedule, its reached semantic values, stored certificate rows and full parser/alignment result. Row 33 is the actual prefix-derived message, retaining its explicit reader-failure fallback. Typed field/word/certificate data remain parameters; their terminal reader/equation/authentication join is milestone 14. This is pointwise model construction, not universal honest-prover completeness. |
| 12 | `successful_oracle_table_consistent`: construct one address/value table, prove equal-address answers agree, and extend it to a total H | 300–900 lines | CLOSED locally in Round 30: the R29 explicit total oracle is joined to the actual forty-row schedule. `HonestCausalOracle.reached_address` identifies the actual labelled squeeze reads (including chi and eta), `later_address` proves separation at later ordinary rows, `chronology` gives operational order, and `consistent` proves every answer is from the same H, including repeated addresses. Query realization/separation is reused from R29. Merkle roots/slots compute with that H; no independently forced hash table or collision premise is added. Full assembled-word/authentication and acceptance remain milestone 14. |
| 13 | `constructed_blocks_good`: prove `GoodBlocks` on that H’s actual eight blocks (and remaining exceptional challenges) | 100–250 lines | CLOSED locally in Round 29: `HonestQuerySuccess.actual_good`/`actual_success`, `HonestQueryDecode.actual_result`/`decode_chosen`, and `HonestAuthenticationJoin.byte_query_decode` prove actual block realization, successful 22-query scanning and exact ordered decode for every row-31 prefix/message. Chosen semantic zeros are realized at the actual samplers. This does not construct the complete 40-row run. |
| 14 | `honest_successful_sampling_accepts`: assemble the proven guards, parses, semantic/opening/Merkle/arithmetic identities and successful sampler into `ModelAccepts` | 250–500 lines | CLOSED in Round 32: `AspisRefine.HonestAcceptedRun.accepted D d` constructs slot bytes and proves `ModelAccepts D HonestCausalSchedule.H (HonestAcceptedWitnessData.input d n0 n1 n2)`. No acceptance, Checks, semantic endpoint, collision, runtime or completeness hypothesis. Actual selected fibres, restored semantic equations, row-33 success and canonical six-pair readback are joined. |
| 15 | `model_accepted_run`: choose the constructed H/input and apply `Transport.experiment_acceptance` for the experiment flag | 20–50 lines | CLOSED in Round 32: `AspisRefine.HonestAcceptedRun.model_accepted_run D` proves the original two-conjunct existential using `HonestSpend.explicitData` and `Transport.experiment_acceptance`. Only D is a parameter. The independent pinned-proof/SHA provenance gate remains open. |

These are named proof obligations, not promises that each will fit a single
Lean declaration. Split any large row into small independent algebra/codec
lemmas, compiling the smallest changed file first. Total planning range is
roughly 4–9 thousand lines; the earlier 2–6+ person-week estimate remains a
range with substantial uncertainty, especially milestones 6 and 12. Track
closure by these obligations and their concrete sublemmas, not raw theorem
counts. The full pinned SHA-256/proof-provenance gate remains separate from
milestone 15 and remains open.

Round 20's `GoodBlocks` deliberately keeps scanner order and boundary semantics
explicit. It is the length-22 test on a block-only accumulator, independent of
advance values and model decision predicates. It is not yet the alternative
closed form “at least 22 distinct masked candidates in the first 64 draws”.
An equivalence to that cardinality test can be proved later if useful; no such
cardinality theorem is claimed in this round. Eight available advances suffice;
short advance lists have the model's existing early-finish behavior, covered
by the unchanged definition, and are not actual outputs of the eight-pair
sampler. The generic bridge records this length precondition; the row-31
specialization discharges it rather than assuming it.

## Round 21 closure — milestones 4 and 5

Milestone 4 is closed by `AspisHonestSemanticReader.honest_semantic_messages_read`.
It constructs all 25 constructor-valid literal semantic messages from arbitrary
`SemanticPrefixCodec.Full` data, initial root/C1 word and a literal C2 word;
the actual reader returns `SemanticPayloadView.pairs` with the callback from
that same C2 word. Row zero uses the fixed synthesized empty record. The proof
is induction on symbolic row count, after generic per-row codec readback.

Milestone 5 is closed for the compact semantic section by
`AspisHonestCompactReadback.honest_compact_rows_read`. The physical section
has 6983 bytes: 4653 for rows 0–24 plus rows 25–26 with arbitrary 116/29 low-wide
values. Named codec/slice lemmas prove canonicality and exact zero-half padding;
`storedSemantic_parse` proves the unchanged `semanticRows 27 0` result.
`readCompact` consumes that result through strict `decodeFull` on its first 25
records and the constructed literal reader. This is a codec pipeline, not yet
`Messages.baseMsgs` from a complete parsed stored proof or a transcript
produced by H. Neither opening authentication nor semantic equations are
asserted about these arbitrary values. Milestones 6–15 remain open.

Five new modules compiled individually in dependency order, bind-first, with
one 8 GiB/no-swap scope at a time. All 28 theorem axioms audits contain only
subsets of `propext`, `Classical.choice`, `Quot.sound`. See
[P3-JOIN-R21-STATEMENTS.md](P3-JOIN-R21-STATEMENTS.md) for statements/hypotheses,
[P3-JOIN-R21-COMPILES.json](P3-JOIN-R21-COMPILES.json) for every attempt and
[P3-JOIN-R21-AXIOMS.json](P3-JOIN-R21-AXIOMS.json) for final audits.
No verifier term, field-value table or large recurrence was evaluated. The
small fixed row-size schedule is used only to count bytes; it never unfolds
payload encodings. The existential target and pinned-proof/SHA gate are
unchanged and unproved. Next: explicit valid spend plus corrected public
encoding/round trip (milestone 6), followed by the independent semantic
identities (milestone 7).

Status: target not yet established.

## Round 22 closure — milestone 6; milestone 7 remains open

`AspisRefine.HonestSpend.honest_public_spend` constructs a positive-value
withdrawal (input 2, withdrawal 1, change 1), with a valid occupied first input
slot, symbolic membership root/nullifier and forward append binding.
`AspisRefine.HonestPublic.honest_public_spend` additionally proves the corrected
public byte round trip. The wire is 1524 bytes and includes pool, deployment
domain and withdrawal destination. `explicit_public_spend` is a no-argument
inhabitant of the unchanged `LiteralProtocol.relation`, using explicit data.
The decoder D is absent from that definition; no D assumption is needed.
Hash and path terms remain symbolic. This proves model spend/public inhabitation,
not full-trace satisfiability, tree chronology, a pinned account state or verifier
acceptance. Only milestone 6 is newly closed.

Milestone 7 progresses through three independent local obligations.
`HonestSumcheck.honest_accept` constructs the honest degree-bounded polynomials
by dimension induction and proves the recursive sumcheck equations for the
correct Boolean sum. `polys_causal` proves each polynomial uses only earlier
challenges. `HonestSemanticSumcheck` discharges the degree precondition for the
existing selected mask/virtual polynomial, and proves the exact initial sum is
`maskTotal + eta * originalTotal`. This is not a proof that `originalTotal = 0`
or that the initial sum equals the required mask claim. The choices are
mathematical, not an efficient executable prover.
`HonestValueTrace.putValues` assigns the named sparse value region for 2,1,1;
`value_holds` proves all actual value-family constraints, including zero high
chunks/padding and integer-value conservation in the field. Other trace cells
remain arbitrary. No complete trace or combined family theorem is claimed.

Six final modules compiled individually bind-first under sequential 8 GiB/no-swap
scopes. All 29 final declarations audited use only permitted logical axioms.
See [P3-JOIN-R22-STATEMENTS.md](P3-JOIN-R22-STATEMENTS.md),
[P3-JOIN-R22-COMPILES.json](P3-JOIN-R22-COMPILES.json) and
[P3-JOIN-R22-AXIOMS.json](P3-JOIN-R22-AXIOMS.json). Next deliverable: construct
the hash/path/occupancy/asset/copy trace over the value region, handle exceptional
LogUp/inverse cases, and prove the required original-total and mask identities.
Then descend/serialize the constructed polynomial coefficients into the existing
row codecs. Milestones 7–15 and the separate pinned SHA/proof gate remain open.

Status: target not yet established.


## Round 24 progress — selected serialization; milestone 7 still open

No whole numbered milestone is newly closed. The target `model_accepted_run`
above, its quantifiers and both acceptance conjuncts are unchanged. All seven
landing modules were compiled bind-first before the lead's X20 HOLD; this is
pre-switchover evidence, not X20 validation. Details and the exact boundary are
in [P3-JOIN-20261116.md](P3-JOIN-20261116.md) under Round 24.

The coefficient/serialization sub-obligation is closed for an **additional
explicit eta = 0 option**, keeping the selected theta = mu = 0 prefix.
`HonestCoefficientDescent.polys_coeff_mem` derives coefficients from function
closure and a symbolic degree/cardinality argument. `HonestMaskSubfield` proves
the mask's closure at eta zero; `HonestSelectedSerialized.closed` discharges its
trace and basis conditions from LowWide data and the actual concrete basis.
`selected_serialized_sumcheck` constructs the correct mask claim and decoded
polynomial equations without any check or acceptance hypothesis. `compact_read`
uses the unchanged 6983-byte semantic-section codec/reader pipeline. This does
not prove arbitrary-eta descent, actual C2/word binding, a full stored input,
a transcript, or model acceptance. The previous arbitrary-eta, selected-prefix
original-total theorem is retained; this additional construction does not
replace its statement or assert arbitrary-challenge completeness.

`HonestHashChain` proves copy/state recurrence and exact owner/note/nullifier
outputs, including the chosen spend commitment and nullifier. The chains are
not yet embedded together in the production registry. `HonestNodeTrace.output`
connects an actual scheduled node block and its scalar Poseidon fill to
`nodeCompress`, including its right tweak; it is not a full digest-family or
copy-balance theorem. The membership/anchor and combined six-family continuation
is retained as an **uncompiled draft**, not a milestone closure.

The occupancy audit corrects the interpretation of Round 23's generic occupied
row split. The chosen spend selects the first slot, and its second slot is
empty. `InputPair.leaf` uses row 1017 for that second slot; the copy link from
row 913 column 0 supplies row 1017 column 10's direction gate. This is zero
for `HonestSpend.path`, rather than the positive value at row 1008 column 10.
Thus a nonzero seventh limb of the chosen first commitment is not a prerequisite
for this witness's occupancy. The generic occupied-row iff remains true; it
applies to a different assignment. The draft constructs the exact empty row
and canonical pair on the linked trace, but HOLD prevented its focused compile.
Do not mark occupancy closed until that draft passes.

Milestone 12 must realize the chosen **theta = mu = 0 at their actual transcript
addresses**, consistently with every other oracle answer and repeated address.
If the new eta-zero serialization option is used, it must likewise realize
**eta = 0** at its actual row-14 address. `challenges` and `selected_challenges`
record the intended values only. They are not an oracle, address-disjointness
proof, noncollision assumption, or transcript witness. No oracle obligation has
been discharged or moved into a hypothesis.

Resume after X20 HOLD clears: adopt the lead's final environment and audit the
changed dependency identities; replay affected focused sources once for that
environment change. Compile the retained membership module first, then its
combined chosen-pair/occupancy consumer. Next complete the other public-digest
calls and full copy registry/LogUp helper construction. Milestones 7–15 and the
separate pinned SHA/proof-provenance gate remain open.

Status: target not yet established.


## Round 25 progress — placed public hashes and copy cells

The unchanged existential target remains open. **Milestone 7 is not closed**;
there is no new closed numbered milestone. The retained membership and
chosen-pair occupancy sub-obligations now compile. Round 25 uses the OLD
library/emission environment of record, with corrected bind objects first;
X20 failed and HOLD was lifted, as the round instruction specifies. Earlier
instructions to adopt the proposed X20 switch are superseded by that ruling.

Closed local sub-obligations on `HonestDigestPlacement.trace d`:

- All scalar Poseidon transitions and all enabled production public-digest
  calls, including anchor, nullifier, change, every frozen frontier target,
  next root and carry. The M31 right tweak uses the named characteristic
  cancellation theorem; the empty-root table and permutation remain opaque.
- Exact chosen first-slot commitment and empty second slot, with occupancy
  proved rather than assumed. No nonzero commitment-limb condition is needed.
- Owner-to-note copy; both input-note and both change-note full-state carries;
  nullifier carry; all 24 membership left/right copies; all 23 nonfinal
  membership-output copies; chosen commitment to first path current; all
  20 append-output carries. These are actual cells on one placed trace,
  not a premise asserting the complete registry.
- The same trace is embedded using `ExactBaseProjection.embed` and the same
  public statement using `SpendDataMap.mapPublic`. The existing coefficient
  descent is instantiated to these cells, and the decoded degree-27
  polynomials satisfy the selected eta-zero sumcheck. The unchanged compact
  semantic-section reader returns those exact payloads. No C2/committed-word
  correspondence is inferred from that codec result.

Remaining within milestone 7: compose all enabled entries of the production
136-link registry (including salt/value/positivity/occupancy links), construct
and prove its LogUp/H1 helper equations and sums, transfer/prove the remaining
original families on this placed trace, and join the actual committed words.
The old six-family result concerns `HonestLinkedTrace.trace`; it must not be
silently attributed to the new placed trace. Milestones 8–15 therefore remain
open in this dependency order. No full-family or acceptance premise is added
to bypass these obligations.

The final oracle in milestone 12 must answer **theta = mu = 0 at the actual
transcript addresses**, and **eta = 0 at its actual row-14 address** for this
serialization option. It must agree on repeated addresses and with all other
answers, including successful row-31 sampling. Challenge data/readback is not
an oracle table, a noncollision premise or a consistency proof. This round
adds no new exceptional lambda/chi restriction.

Exact declarations, scopes and hypotheses are in
[P3-JOIN-R25-STATEMENTS.md](P3-JOIN-R25-STATEMENTS.md); attempts, final hashes,
axioms and dependency identities are recorded in the corresponding R25 JSON
files. The separate pinned-proof/SHA provenance gate remains open.

Status: target not yet established.


## Round 26 closure — milestone 7; opening stages in progress

**Milestone 7's local mathematical construction is closed** by
`HonestSemanticIdentities.honest_semantic_identities`. It has construction-data
parameters only and joins the complete M31 production families, direct
136-entry copy registry balance and actual H1 sums on one placed trace;
typed literal C1/C2 words whose full 29-lane word is the exact circle encoding
of that trace's embedded coefficients; and every Wide flat semantic sumcheck
check on the decoded constructed polynomials and honest claims. R25's
coefficient descent and compact semantic-section readback are reused on the
same cells. `rows_read` proves their coefficient-to-row identity. This states
its carriers explicitly; it asserts no blanket `ProductionHolds` transport
to Wide, candidate-list membership, root authentication, full stored proof,
semantic endpoint, causal transcript or model acceptance.

Copy/LogUp composition for this selected branch uses chi zero and the actual
cleared-denominator family. Named sparse-slot support lemmas prove the Copy
row equations, and `high_zero`/`helper_sums` prove both H1 sums. The direct
registry balance is independently proved from the hash/path/value/occupancy
links. No inverse-at-zero or off-pole implication is assumed or asserted.
This does not remove `BadLogUp` from any soundness theorem.

Milestone 8 progresses through `HonestOpeningReader`: all six literal rows
25–30 are constructed and every strict staged reader reads their exact typed
payloads. All first-circle extra lanes and the row-30 attached V word are
retained. Payload algebra, both ordered OCA/batch joins and construction of
the actual V remain open, so milestone 8 is not closed. Milestones 9–15 and
the separate pinned-proof/SHA gate remain open.

The final oracle **must answer theta = mu = 0 at their actual transcript
addresses**, and this construction also selects **chi = 0** and **eta = 0**
at their actual row-1 and row-14 addresses. Equal addresses must have equal
answers consistent with all other answers and successful row-31 sampling.
`selected_values` is only a theorem about the selected challenge vector.
There is no assumed oracle table, collision exclusion or runtime fact.
`model_accepted_run (D : Decoder)` and both existential acceptance conclusions
remain unchanged and unproved. OLD bind-first environment of record only;
X20 failed and is not claimed. See the Round 26 record and exact statement,
compile, final-axioms and source/object identity files.

Status: target not yet established.


## Round 27 closure — milestones 8 and 9; authentication foundation

Milestone 7 remains closed as accepted in the Round 26 lead review. The OLD
library/emission environment remains of record; the failed X20 gate supplies
no replacement environment. This round merged `origin/future-version` first
and used the corrected bind objects before env/x6 throughout.

**Milestone 8 is closed for the local mathematical opening construction.**
`HonestOpeningConstruction.honest_claims`, `honest_point_claims` and
`honest_extra_claims` construct all six selected vectors from the placed trace's
embedded coefficient tuple. `word_read` identifies its entire encoded word
with the existing typed C1/C2 words. `selected_claims` and
`HonestOpeningAlpha.functionals_actual` bind the functional alpha slice to the
existing constructed semantic challenge vector. The low prefix used to build
weights is an auxiliary representation: its earlier zero entries prescribe
no oracle values and impose no restriction on lambda or zc.
`honest_fold_joins` proves both ordered matching equations at every index;
`honest_opening_rows_read` constructs the actual six typed opening records and
reads all four stages, attaching the constructed V word at row 30. The row-30
root remains data to be authenticated in milestone 10.

**Milestone 9 is closed for the local fold/sumcheck algebra.**
`HonestOpeningFolds.coefficient_checks` derives both coefficient boundaries
and the final pairing of the actual degree-six polynomials.
`HonestSecondFold.fold_encoded` and `HonestOpeningMatches` prove the ordered
first/second encoder joins directly, without bad-set, candidate-membership or
matching-support hypotheses. `HonestFinalSumcheck` constructs `(c0,c2)` messages
and proves the verifier's derived-c1 recurrence for an arbitrary challenge
list by length induction. Its six-round specialization and the actual query
claim are joined in `HonestOpeningConstruction.honest_final_checks`:
`FirstBatch`, round-list length six, and the unchanged model `FinalCheck` all
hold for the placed data and any ordered 22-query vector. Queries may repeat
in this algebra theorem; actual sampler success/distinctness is still open.
The main construction theorems have data parameters only. Generic conversion
helpers expose local algebraic hypotheses that are discharged at their concrete
uses; none becomes a premise of `model_accepted_run`.

Milestone 10 remains open. `HonestMerkleTree.depth18_program` proves forward
root authentication of an ordered binary path through a symbolically constructed
full depth-18 tree, for an arbitrary hash function. It uses the existing binary
`0x12` node model. It proves no merged sparse multiproof, packed-leaf/index
binding, frontier size, slot padding, full stored parser/readback or relation to
the chosen transcript oracle. Next prove the forward `hashLeaves` and
`runLevels 18` construction consumed by `AspisOneTx.verifyMerged`, with its
296/296/254 capacities and zero padding; then compose the exact R33 certificate
rows and causal program. `FinalPartR33` is a later consumer of the field equations,
not a conclusion already established here.

### Chosen-value table after Round 27

| Transcript row | Value/range in the construction | Outstanding oracle obligation |
|---|---|---|
| 0; 3–12 | lambda and zc remain arbitrary Wide data | Realize the eventual selected values at their actual addresses; no new low-range restriction. |
| 1 | **chi = 0** | Actual row-1 address/value realization. |
| 2 | **theta = 0** | Actual row-2 address/value realization. |
| 13 | `constructed_blocks_good`: prove `GoodBlocks` on that H’s actual eight blocks (and remaining exceptional challenges) | 100–250 lines | CLOSED locally in Round 29: `HonestQuerySuccess.actual_good`/`actual_success`, `HonestQueryDecode.actual_result`/`decode_chosen`, and `HonestAuthenticationJoin.byte_query_decode` prove actual block realization, successful 22-query scanning and exact ordered decode for every row-31 prefix/message. Chosen semantic zeros are realized at the actual samplers. This does not construct the complete 40-row run. |
| 14 | **eta = 0** for the retained serialization option | Actual row-14 address/value realization. |
| 15–24 | Existing LowWide semantic alpha data | Realize the chosen alpha values; the functional slice now agrees symbolically. |
| 25–26 | Arbitrary ordinary data, passed through the existing total circle maps | Realize the chosen answers; no new fixed circle answer or noncollision premise. |
| 27–30 | Arbitrary gamma, kappa, alpha0, alpha1 in the local opening algebra | Realize them in causal order. No nonzero/bad-set assumption is used for these honest equations. |
| 31 | Actual eight sampler blocks, still unconstructed | Establish `GoodBlocks` and the successful 22-query decode. |
| 32–33; 34–39 | Arbitrary QM31 rho, final combining challenge and six final-round challenges | Bind the constructed field messages to the actual R33 schedule, bytes and oracle answers. |

The final oracle **must answer the chosen theta = mu = 0 at those actual
transcript addresses**, together with chi = eta = 0 at their actual addresses.
It must also agree at repeated absorb/squeeze/advance/Merkle addresses. Any
needed address distinctions and all repeated-address agreements must be proved,
not assumed. No consistent oracle, successful sampler, stored input, acceptance,
probability law, pinned SHA/proof provenance or source refinement is concluded.
Milestones 10–15 and the separate pinned-proof/SHA gate remain open. The exact
`model_accepted_run (D : Decoder)` target and both acceptance conjuncts above
are unchanged, with no added acceptance, Checks, semantic-endpoint,
collision-free or runtime hypothesis.

See [P3-JOIN-20261116.md](P3-JOIN-20261116.md), Round 27, and its exact statement,
compile, final-axioms and source/object identity records for validation limits.

Status: target not yet established.

## Round 28 — forward sparse execution, root and capacities

Merged `origin/future-version` first. OLD bind-first environment remains of
record; X20 is not used. Milestones **7, 8 and 9 remain CLOSED locally** under
the accepted Round 26/27 scope. This includes milestone 7's digest/hash/copy
linkage, chosen-commitment occupancy, coefficient descent and typed semantic
serialization; it does not supply the final oracle or the complete stored wire.
No previously closed milestone is reopened or expanded into model acceptance.

Milestone **10 remains OPEN**. The following constituent obligations are now
closed by symbolic forward proofs, rather than recovery from an accepted run:

- `HonestSparseLevel.run_construct` constructs only the missing sibling words
  in the exact `runLevel` order and proves exact consumption with an arbitrary
  suffix. `indices` identifies its parent indices and exact supplied-word count
  with `countLevel`, including the occupied adjacent-sibling branch.
- `HonestSparseLevels.run_construct` composes levels and retains the suffix;
  `bytes_length` proves `32 * nodeCount`. `padded_parts` proves exact prefix
  readback and the whole-word zero suffix.
- `HonestSparseIndices` proves shrinking, nonemptiness, provenance, strict
  order preservation and the conservation identity relating parent count,
  child count and missing-sibling count.
- `HonestSparseTree.level_tree` links each generated sparse parent digest to
  the query-independent full symbolic tree. `HonestSparseRoot.honest_root`
  constructs the actual `runLevels` bytes and proves the singleton root at any
  height for nonempty, strictly sorted in-range indices.
- `HonestSparseBudget.capacity296` and `capacity254` prove the exact merged
  capacities for at most 22 distinct full/folded indices. The latter uses
  16-bit indices within the actual depth-18 tree, retaining the two upper
  levels. A symbolic height split proves the bounds; no query/frontier
  recurrence is normalized.
- `HonestSparseLeaves.hashLeaves_forward` proves actual leaf ingestion for
  strictly increasing index order, with every leaf hash retained. It does not
  establish the packed bytes or canonical repeated-index ingestion.
- `HonestSparseInPlace.honest_capacity296` / `honest_capacity254` construct
  correctly padded slots whose actual `verifyInPlaceB 22` call returns true.
  Their only premises are the displayed index shape/range/length conditions;
  they do not assume execution, root equality, acceptance or collision freedom.

The remaining milestone-10 join is substantive: construct the actual stored
opening payloads/salts from the chosen words, bind their leaf hashes to the
full-tree leaf function at the actual `index`, derive the frozen `sortedAll`
frontier (handling duplicates, or prove the chosen full and folded indices are
all distinct), and place these padded bytes at `mergedStart` in the full wire.
Then prove `hashLeaves` followed by `tailB` is the actual `verifyMerged` for all
three chosen commitments. The in-place theorem alone does not close that join.

Milestones 11–15 remain open; no causal transcript or consistent oracle is
claimed this round. The final oracle **must answer the chosen theta = mu = 0
at their actual transcript addresses**, also chi = eta = 0 at the recorded
addresses, with successful row-31 blocks and repeated-address consistency.
The actual address distinctions, chronology, sampler success, row-33/final
round serialization, full stored parsing and acceptance assembly are unproved.
No new acceptance, Checks, semantic-endpoint, collision-free or runtime
hypothesis has been added to `model_accepted_run (D : Decoder)`.

Exact statements, full definitions, source hashes, scoped compile receipts,
axioms and reused object identity are in the Round 28 records referenced by
`P3-JOIN-20261116.md`. This is local model progress, not source refinement or
the separate pinned-proof/SHA-provenance result.

Status: target not yet established.

## Round 29 — milestone 10 closed; explicit oracle and sampler

Merged `origin/future-version` first. The OLD bind-first environment remains
of record; failed X20 is not used. Milestones **7–9 remain CLOSED locally**,
including milestone 7's digest/hash/copy linkage, chosen-commitment occupancy,
coefficient descent and typed serialization. They are not reopened or claimed
as full input/oracle/acceptance results.

**Milestone 10 is CLOSED locally.** `HonestChosenAuthentication.chosen_authentication`
instantiates the full leaf families with the existing placed trace's actual
C1/C2 words and its actual V. `HonestPackedOpenings` packs their unchanged
480/128/128-byte codecs and salts into actual 832-byte opening records.
`HonestMergedOrder` proves that q[i] = 4*i gives strictly increasing, distinct
full and folded indices and that the actual `sortedAll` is `List.range 22`.
`HonestMergedSlot.construct` generates padded sibling slots before taking a
Parsed argument; its local root/leaf/slice linkage premises are all discharged
by `HonestMergedWire.authenticated`. That theorem constructs one wire with
slots at the actual mergedStart offsets, computes its three full-tree roots
under H, and proves all three unchanged `verifyMerged` calls and
`verifyMergedAll`. It assumes no root, leaf hash, execution, acceptance,
collision-free or runtime fact. Prefix holes and certificate are data for
later serialization; the constructed Parsed is not claimed to be the result
of `parseSummed`. Its length is 55431 + certificate.length, hence 55815 for
the later 384-byte certificate. Full parsing/readback remains milestone 14.

**Milestone 13 is CLOSED locally.** The explicit total oracle
`HonestOracle.oracle HonestQueryWords.block` realizes an actual eight-state
row-31 chain. Its little-endian words enumerate 4*i. A generic prefix-growth
scanner theorem proves the first two blocks finish at boundaries without
completion detection, and the third detects exactly the 22-query prefix.
`HonestQuerySuccess.actual_good`/`actual_success` prove GoodBlocks and sampler
success at every prefix/message. `HonestQueryDecode.actual_result` and
`decode_chosen` identify the exact list and vector; the literal byte-level
`HonestAuthenticationJoin.byte_query_decode` returns exactly the same q used
by the authentication construction. No independently chosen query vector is
substituted for the sampler's output.

Milestones **11 and 12 are advanced, not marked closed**. The oracle is an
explicit total function fixed before the payload families: repeated addresses
have one answer, and all Merkle/root computations use that same function.
Every ordinary row is handled at an arbitrary prefix; row zero and row 26's
extra reseed are also retained. `HonestFinalCausal.pair_causal` proves the final
coefficient pair depends on preceding challenges only, supplementing the
existing semantic `polys_causal`. The remaining join is one complete causal
40-row message/proof construction, with all its semantic/final bytes and
readers, whose actual transcript is identified with these local constructors.
No complete causal transcript, stored parse, ModelAccepts or probability law
is inferred just from the universal local sampler lemmas.

### Running chosen-value table (Round 29 specialization)

Write `A_i(P,m)` for the actual `UnifiedSampler.absorb params i P m`, flattened
to bytes. For row zero use the actual `PublicInitFrame.row0` query after the
initialization answer. `code b` is the 32-byte state with byte zero b and all
other bytes zero. For i < 40, i ≠ 31, the chosen squeeze address is
`S_i = squeeze (bytes (code (label i)))`, with `label i = 160+i`.
`absorb_answer`, `ordinary_row`, `initial_bounded`/`initial_literal` and
`reseed_bounded` establish these addresses by the actual query order: absorb
first, then squeeze and advance. The payload is fixed before its absorb query.
The ordinary S_i are pairwise distinct; they are also distinct from the eight
query-block squeeze addresses. These are flattened shared-oracle addresses,
not a new disjoint address type.

| Rows / actual address | Chosen answer and resulting value | Consumer / evidence |
|---|---|---|
| 0, S_0 after initial and row-zero absorb | Raw block 0; lambda = 0 | `HonestOracleSchedule.initial_literal`; existing semantic constructor allows this specialization. |
| 1, S_1 | Raw 0; **chi = 0** | `HonestZeroChallenge.semantic_row_zero`; milestone 7. |
| 2, S_2 | Raw 0; **theta = 0** | Same actual sampler theorem; milestone 7. |
| 3–12, S_i | Raw 0; all zc = 0 | Same; existing arbitrary zc data specialized to zero. |
| 13, S_13 | Raw 0; **mu = 0** | Same; milestone 7. |
| 14, S_14 | Raw 0; **eta = 0** | Same; coefficient descent / typed serialization. |
| 15–24, S_i | Raw 0; all semantic alpha = 0, with low-wide witnesses | Same; existing semantic polynomial construction and opening alpha alignment. |
| 25–26, S_i | Raw 0; ordinary values 0, actual total circle maps at 0 | `literal_zero`, `reseed_literal`; existing total circle construction. Row 26 still queries the reseed frame and retains its computed continuation. |
| 27, S_27 | Raw 0; gamma = `R0C.ModuloField.gamma 0`, **nonzero** | `ordinary_literal`, `gamma_read`; gamma is not silently set to zero. |
| 28–30, S_i | Raw 0; kappa = alpha0 = alpha1 = 0 | `ordinary_zero`, `sigma_zero`, `literal_zero`; opening constructors quantify over these values. |
| 31, `squeeze(bytes(code(240+j)))`, j < 8 | `HonestQueryWords.block j`; advance answers `code(241+j)` | `query_squeeze`, `query_advance`, `row31_blocks`; actual successful decode q[i] = 4*i. |
| 32, S_32; 33, S_33; 34–39, S_i | Raw 0; rho, combining challenge and all six final challenges = 0 | `sigma_zero`, `literal_zero`; actual final sampler schedule is unchanged. Full final message serialization is still open. |
| Actual commitment/Merkle addresses | The explicit H's computed answer | `chosen_authentication` works for every H; specialize to this H. No independently forced digest table, hash injectivity or noncollision condition is introduced. |

Thus the final oracle **does answer the chosen theta = mu = 0 at the actual
sampler addresses**, together with chi = eta = 0. These are proved outputs
for every relevant prefix/message, not hypotheses on the eventual target.
The chosen-values realization and successful sampler are available for the
remaining causal/serialization join. The target
`model_accepted_run (D : Decoder)` and both original acceptance conjuncts are
unchanged and unproved. Milestones 11–12/14–15 and the separate pinned-proof /
SHA-provenance gate remain open. Exact claims and validation are in the
Round 29 record and its statement/compile/axioms/source-identity artifacts.

Status: target not yet established.


## Round 30 closure — milestones 11 and 12; full stored parser/alignment

Milestones **11 and 12 are CLOSED locally** at the scopes in the ledger.
Milestones 1–10 and 13 retain their previously accepted local scopes.
Milestones **14 and 15 remain OPEN**, as does the separate pinned SHA/proof
provenance gate. `model_accepted_run (D : Decoder)` and both original
existential acceptance conjuncts are unchanged and unproved.

The complete operational `rowsR33` result is joined to its actual mathematical
forty-row transcript, using the same explicit total oracle from Round 29.
The first 25 reached semantic entries have zero ordinary values and zero
continuations; chi (row 1), theta (row 2), mu (row 13) and eta (row 14) are
therefore all realized. Their actual squeeze query is identified at index 1
of the corresponding row trace. The addresses at increasing ordinary rows
are distinct. The chronological Program trace is the flattening of row traces
in increasing row order; every answer equals H at its address, even when an
address repeats. The row-26 reseed, nonzero gamma mapper, successful row-31
query vector and query continuation are preserved exactly. No independence,
freshness, collision-free or runtime hypothesis is introduced.

The final oracle must answer the chosen **theta = mu = 0 at those actual
transcript addresses**, and now does; the same reached-address proof realizes
**chi = eta = 0**. This discharges the remaining two chosen-zero entries from
the Round 29 lead review. Merkle computations continue to use H itself.
An overlap with a transcript address receives H's unique answer by construction.
This is an existential-oracle model construction, with no SHA identification.

`HonestStoredProof.parsed` proves forward parsing of the complete 55815-byte
wire with typed canonical field regions and actual packed C1/C2/V codecs.
`HonestCertificate` serializes all six canonical pairs into the 384-byte tail,
proves fixed-width readback, canonical pair decoding and actual row-34..39
alignment. `HonestStoredAlignment.reached` proves `parseReachedS` succeeds
on the same stored wire and causal run, using the independently constructed
valid public spend. This includes first-33 alignment and certificate alignment;
it does not assert that `input`/`LiteralMatchingData.read` succeeds or that
row 33's reader succeeds. Its zero fallback remains visible.

The construction still has typed payload, opening-family, slot and certificate
data parameters. They are data, not propositions carrying checks. The remaining
milestone-14 work is to instantiate them jointly from the existing placed
semantic/opening/final constructions, identify all restored word/claim reads,
select the authenticated slots on this same Parsed value, and prove the
terminal semantic/boundary/first-batch/final checks. Parsing and an arbitrary
canonical certificate do not establish those equations. Milestone 7's digest,
copy, occupancy, coefficient descent and semantic serialization results are
reused under their accepted scope, without promoting them to acceptance.

See Round 30 in [P3-JOIN-20261116.md](P3-JOIN-20261116.md) and the R30
statement/receipt/axiom/identity records. Symbolic count and codec lemmas replace
concrete transcript reduction; no resource or recursion limit was raised.

Status: target not yet established.

## Round 31 — restored readback and authentication integration

17 November 2026. **Milestones 14 and 15 remain OPEN.** Milestones 1–13 retain
their previously accepted local scopes; none is reopened or relabelled as
acceptance. The exact `model_accepted_run` statement at the start of this
record is unchanged. No acceptance, Checks, semantic-endpoint, collision-free,
runtime or completeness hypothesis has been introduced on that target.

The following milestone-14 sub-obligations are **CLOSED locally**:

- Full stored opening-stage serialization: rows 25–31 read to the two circle
  records, all 29 gamma/Y values, the inactive claim, both polynomials and all
  64 final claims. The second polynomial's root and coefficients are read
  jointly across their physical regions (`HonestStoredOpening.later_rows`).
- Actual restored-row readback, including selected C1/C2/V annotations, the
  semantic prefix and actual ordinary challenges (`HonestRestoredOpening`,
  `HonestRestoredMatching.matching_read`). These are the words selected by the
  unchanged byte-derived reader, not an assumed equality to the global ideal
  encoded words.
- Forward success of the actual source-input reader with independently
  constructed public/late fields and exact matching-data readback
  (`HonestRestoredInput.source_input`).
- Commitment-root readback and authenticated slots on the full parsed wire
  (`HonestStoredRoots.roots`, `HonestStoredAuthentication.authenticated`).
- A joint construction on the same actual forty-row causal run: full
  `parseReachedS`, actual chosen query decode, all three `verifyMerged` calls,
  their composition, and source-input success
  (`HonestAuthenticatedReadRun.constructed`). This theorem has typed data
  parameters only. It has no acceptance or terminal-equation premise.

Root computations are named by the transparent `HonestFrozenRoots.roots` and
kept locally opaque during composition. This avoids expansion of depth-18
Merkle trees and does not change H, the model, or the computed roots. The final
joint compile takes 4.79 seconds under the unchanged 8 GiB/no-swap cap.

**Still open for milestone 14:** instantiate semantic and opening payloads
jointly with the placed honest construction; prove the relevant selected-word
fibres/functional agreement rather than global-word equality by assumption;
prove the terminal boundary, semantic, first-batch and final equations on the
restored data; establish the derived row-33 reader/claims and six actual
certificate pairs; and assemble the unchanged terminal decision/ModelAccepts.
A concrete boundary-projection draft timed out in definitional comparison;
it is failed evidence, not a counterexample or a boundary theorem. The draft
and failure/replacement history are retained in `P3-JOIN-R31-PENDING.md` and the
compile receipts. Limits were not raised.

**Milestone 15:** still requires `model_accepted_run` itself and the experiment
flag from `Transport.experiment_acceptance`. Pinned-proof/SHA provenance
remains a separate stronger gate.

The final oracle remains the single total H from the accepted causal schedule.
It must answer, and the reused uniform reached-prefix theorems prove it answers,
**theta = mu = 0**, and **chi = eta = 0**, at the actual transcript addresses.
The actual query continuation and gamma image are retained. Round 30 supplies
the causal chronology/distinct later ordinary addresses and consistency; this
round does not replace that oracle with independent value assignments.

Validation and the one launch-overlap rule violation are recorded explicitly
in the Round 31 section of `P3-JOIN-20261116.md`. No complete milestone is
closed by the new sub-obligation results alone.

Status: target not yet established.


## Round 32 closure — milestones 14 and 15

17 November 2026. **Milestones 14 and 15 are CLOSED for model nonemptiness.**
Milestones 1–13 retain their previously accepted scopes. The 15-step model
construction is complete; the separate pinned-proof/SHA gate remains open.
This supersedes the historical open-status paragraphs above.

`AspisRefine.HonestAcceptedRun.model_accepted_run` proves the exact original
existential, with the decoder D as its sole parameter:

```lean
∃ (oracle : Bytes → State) (i : OraclePortStoredExperimentC4.Input),
  Transport.ModelAccepts D oracle i ∧
  (eval oracle (AspisR33.exp D (.done i : OraclePortStoredExperimentC4.Prover))).2.2 = true
```

`HonestAcceptedWitnessData` gives transparent definitions of the input,
full packed payload families, computed roots, serialized semantic/opening
payloads and proof messages. `HonestFinalPairs.pairs` fixes the six canonical
pairs independently of roots, slot bytes and certificate bytes. The slot
functions are constructed by the existing same-oracle authentication theorem.
No input record contains an acceptance proposition or Boolean supplied as true.
`accepted D d` proves model acceptance for every free `HonestSpend.Data`; the
existential uses the independently valid `HonestSpend.explicitData` public
spend. Its second conjunct is derived by `Transport.experiment_acceptance`.

The remaining Round 31 arithmetic joins are discharged on the actual restored
data. Named quadratic-field operation projection avoids concrete field
normalization. Exact first-occurrence packed reads preserve missing leaves;
queried C1/C2 and folded fibres agree with the original encoded words without
assuming global word equality. These fibre observations prove both ordered
fold matches and the first batch. Reached zero semantic challenges give the
same functionals as the low-wide construction. The serialized semantic claim,
ten polynomials and opened Y values prove the unchanged EquationEndpoint.
Pairing and final sumcheck equations then hold for the fixed certificate
rounds. The actual row-33 reader succeeds and emits the exact derived claims
message; all six actual certificate rows decode to the fixed pairs. The
schedule guard, full parse/alignment, source input, authentication and unchanged
terminal decision are assembled before proving ModelAccepts.

The single total H from R29–30 remains of record. R30's operational chronology,
distinct later ordinary squeeze addresses and per-query consistency theorems
specialize to these constructed bytes. The final oracle **answers the chosen
theta = mu = 0 at those actual transcript addresses**, together with chi = eta
= 0. The actual nonzero gamma image, row-26 reseed and query continuation are
retained. Merkle computations use that same H; no forced independent digest
table, collision exclusion, runtime premise or probability law is introduced.
Milestone 7's digest/hash/copy, commitment occupancy, coefficient descent and
serialization results are used on their original placed trace.

All new theorem statements and local helper premises are in
[P3-JOIN-R32-STATEMENTS.md](P3-JOIN-R32-STATEMENTS.md). The final imported audit
prints the exact top statement and only propext, Classical.choice, Quot.sound.
See Round 32 in [P3-JOIN-20261116.md](P3-JOIN-20261116.md) for receipts, failed
normalization attempts and their symbolic replacements. This is existential
model acceptance, not pinned SHA acceptance, source refinement, universal-H
completeness or a security/probability result.

Status: target not yet established.
