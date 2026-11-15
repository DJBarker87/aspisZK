# R33 phase 2a — reader, causal runner and budgets

Status: target not yet established.

The original stopped-attempt record is retained below. The resumed implementation,
full theorem statements, host receipts, and current handoff follow the lead ruling.

15 November 2026, lane R33. Inspection base
`8e5c3a372475cadb3086c23538389dde254cf7f7`, branch
`aspis/r33-model-20261115`. This is a stopped implementation attempt, not a
completed phase 2a. No Lean or Rust source was changed. The deployed packed
`verify_hooked` path and two-fold schedule are the only intended scope;
`verify_with_certificate` and the one-fold variant remain excluded.

Read `/Users/dominic/ZK/AGENTS.md` completely, the worktree AGENTS.md, and
R33-MODEL-CORRECTION.md sections 3, 4, 6 and the final Lead review. The owner's
explicit instruction to stop on a blocked 2a obligation applies here. No budget,
right-hand side, carrier, or security contract was changed to bypass the blocker.

## Blocked obligation and exact dependency

Job 1(c) requires an erased-prefix-only function

```lean
read33Bytes : RawCutTranscriptRun.ErasedPrefix → Option (EW × EW)
```

to agree on valid aligned prefixes with the pair

```lean
(d.p1.eval d.alpha1,
 rhs2Of LiteralOpeningView.eK rho (QueryResidualBridge.values d q))
```

where `d` is the matching data read from the restored/enriched typed rows.
The inspected definitions expose an unavailable input to the second component:
the folded opening word `d.V` is reconstructed from the **separate stored proof**,
not from the first 33 erased transcript entries. The required interface supplies
neither stored bytes nor the recovery table/log. This blocks implementation of
the stipulated reader and its typed-agreement proof. This record does not claim
a compiled impossibility theorem or a fully instantiated pair of counterexample
valid aligned prefixes.

The source dependency is explicit (L187 source references below are on the host
under `/home/dombarker/project-offloads/codex-cx-replay-l187-20261109/src/`):

1. `R1QueryResidualBridge.lean:21–23` defines
   `values d q i = curveValue (SecondFoldRestoration.channels d.V) d.alpha1
   (parentIndex (q i))`. `R1SecondFoldRestoration.lean:266–271` defines those
   channels by radix-4 decoding the four `V (childIndex i t)` values.
   [AspisFinalSumcheckModel.lean:595](lean/AspisFinalSumcheckModel.lean#L595)
   defines `rhs2Of iota rho G = ∑ i : Fin 22, (iota rho)^i.val * G i`.
2. `R1LiteralMatchingData.lean:20,34–35` reads `LiteralTranscript.vAt rs` and
   supplies it to `SelectedOpeningData.data`. `R1SelectedOpeningData.lean:35`
   sets the resulting data's `V := V`.
3. `R1LiteralTranscript.lean` defines `vAt` to read the word annotation of
   `.second bytes word` at row 30; `erase` maps that message to `.payload bytes`,
   discarding the word. Thus reading the old annotation would directly violate
   the required all-prefix enrichment invariance.
4. `OraclePortStoredDecisionDraftC4.lean:23–41` supplies the missing word in
   `typedRows p q tr`. `packed p q 2` reads `slice (opening p pos) 672 128`;
   `words p q` passes this map to `wordsFromMaps`; `restore` installs `w.final`
   at row 30. Its `typedRows` therefore has the additional arguments `p` and `q`.
5. `OraclePortSelectedDraft.lean:36` defines
   `opening p pos = slice p.wire (10055 + pos*832) 832`.
   These opening bytes are outside the transcript row payload ranges.
6. `OraclePortCompactDraft.lean:73–88` defines the entire alignment projection.
   Rows 27–31 contain slices at 7031/464 (expanded), 7495/32, 7527/224,
   7751/256, and 8007/2048; row 32 is framed empty bytes. Earlier rows use
   `p.semantic`; row 0 carries the root. `Aligned p tr` compares precisely
   these bytes, public parsing/tag, root and length. It does not compare the
   opening region starting at 10055. Alignment alone does not authenticate or
   recover the omitted opening values.
7. Independently, `R1OpeningRecordCodec.lean` defines `.second` payload as
   `State × (Fin 7 → Wide)` and `.final` as `Fin 64 → Wide`. The former encodes
   the root and polynomial coefficients, the latter the final-message
   coefficients. Neither is a serialization of the queried folded opening word.

Reading beyond row 33 is not the identified repair: these opening bytes are a
separate stored argument. A pure function of that argument and the prefix could
parse them without oracle calls, but that would change the reviewed reader and
causal-runner interfaces. It has not been implemented or approved here. Using
the final-message coefficients instead of `values d q` would require an equality
that valid/aligned prefixes do not supply and would change the specified
arbitrary-input behavior. Treating a commitment root as decoded openings would
also add an unsupported recovery assumption. None of these substitutions was
made.

## Source provenance and validation actually performed

Host access was read-only via
`ssh -o BatchMode=yes dombarker@100.108.41.90`. Read the slot wrapper, r6 driver
and plan; no wrapper invocation, Lean compile, Lake invocation, object creation,
overlay creation, process control, or host write occurred. No full replay ran.
No new theorem has an exit/wall/RSS/swap/scope/axioms receipt: all such fields
are **not run / not applicable**, not zero or passing. No `#print axioms` ran.
No historical compilation result is claimed as new validation.

The r6 plan points to `W/x3/trimmed4/OraclePortCompactDraft.lean` and
`W/x3/trimmed4/OraclePortStoredDecisionDraftC4.lean`, where
`W=/home/dombarker/project-offloads/future-version-20261111`.
Read-only `diff -u` against the L187 sources showed import changes only:
`OraclePortChecks` becomes `AspisLib_Guard`, `OraclePortConsumer`, `D0TypedChecks`;
`OraclePortStoredChecksC4` becomes `OraclePortStoredAdmissionC4`,
`OraclePortDataChoiceDraft`. Relevant definition bodies are unchanged. Trimmed
line references shift by +2 and +1 respectively. The r6 library SOURCE_COMMIT
reads `8a493a87b55966aa2bcc16ec0348d874dbd14f15`.

SHA-256 values obtained by `sha256sum` on the host, or `shasum -a 256` locally:

| Source | SHA-256 |
|---|---|
| L187 OraclePortStoredDecisionDraftC4.lean | `7d931afc3f80a77450b432461007aced00a832af653a82214b797d7a8e729835` |
| r6 trimmed OraclePortStoredDecisionDraftC4.lean | `2b1b06e0acbf6e375b2b354edbe9a57e57e0586a6b2d1b4e1ab04b5f7918b64c` |
| L187 OraclePortCompactDraft.lean | `f6437f4fd4687cebec0cdc27101d14491ca73858fc809ad185b91695b1e9fa02` |
| r6 trimmed OraclePortCompactDraft.lean | `a72943753d1d2cb0afb86126ab64f529b11018c58b9a05e526345045251eefd3` |
| L187 OraclePortSelectedDraft.lean | `914444e62fefb811dcff02577c7719c5ca5853f4ebcc1d93f48146aa2e70ae98` |
| L187 R1LiteralTranscript.lean | `a5e788e36016478d4d714d78ebca17be7d07199a1fcc5f0171246ca76b4e1311` |
| L187 R1LiteralMatchingData.lean | `abc312f7b2df337d96c97ebb4e8aab8eab70324d204751daf488d3e4206602b3` |
| L187 R1QueryResidualBridge.lean | `392317ece75d5d7b29d034d4425ffb4e95e52b71078e70317339b40fbf1b4aad` |
| L187 R1OpeningRecordCodec.lean | `7ac150cff7ede99cf4916e81e8ba348bdcf785e6d7771cf46aa9622756fd6387` |
| L187 R1SelectedOpeningData.lean | `035c7d6b52c7eb80f250414ed68e9711b0dd88e35a04247fa95dab55a2b4a824` |
| L187 R1SecondFoldRestoration.lean | `fdf4d5a8b349f11e46185c96ceab4623fe0fd5b74ec875ca12378146c3709127` |
| Local AspisOneTxDecision.lean | `0390bca5c7ea73d4347392e0cee2fb0d78d4713200b965d9051b97a7f1eff5e6` |
| Local AspisFinalSumcheckModel.lean | `5ce44cab5106e797e8bb53dcd3fa2c58355018b7b8aab4e8972607fe896cdd48` |
| Local R33-MODEL-CORRECTION.md | `2488c071d347f3a6226cf272e2f4ef7bf233f484b09272651ab04521ed028a52` |

## Handoff

Theorems established (full statements and references): **none**. No theorem
statement was added or changed, no assumption was discharged, and no new
assumption was introduced. Exactly which existing lemmas were reused in new
proofs: **none**. The existing definitions above are reused source evidence,
not replayed theorem evidence. New evidence is the dependency/offset inspection,
source hashes, and import-only comparison of the two trimmed r6 sources.

Remaining: every phase-2a proof obligation, including encoder round trip,
all-prefix erasure/enrichment invariance, first-33 restriction, typed agreement,
causal execution, first-33 agreement, ignored-slot program/output/trace equality,
flattened-chain evaluation, all-input 136/975 bounds and fallback rejection.
No Final/Follow/Charge/FailureBound/top theorem was changed. No Rust was edited.
No push or merge occurred.

Next deliverable: lead review of the missing stored-opening input in job 1(c).
Recommendation: explicitly revise the local reader/runner design to make the
already supplied stored bytes available before row 33, with pure parsing and
no additional oracle or prover calls; then re-audit ignored-slot invariance,
typed agreement and both unchanged budgets. This is a proposed interface change,
not an implemented repair or a claim that its causal accounting is proved.

Status: target not yet established.

## Lead ruling on the stored-opening blocker (zk-11, 15 November 2026)

The finding is correct, and the reviewed interface was wrong. rhs2 needs the folded opening word V, which the model takes from the stored proof's opening region (wire offset 10055 + 832·pos), not from rows 0–32. The Rust verifier holds the whole proof, opening region included, when it builds the row-33 bytes (`fold_sums(openings, ...)` at one_tx.rs:608, before 627). So the faithful reader takes the stored proof as an argument.

Revised interface:
- `read33 (stored) (P : prefix)` is a pure function with no H, no Program and no prover call. It parses `stored` with the SAME parser the decision uses (`OraclePortStoredParserC4.parseReached` or the Aspis `parseReachedS`, whichever dV_aspis uses), reads queries from the prefix, restores typed rows with `typedRows p q` on the first 33 erased entries, applies `LiteralMatchingData.read`, and returns `(d.p1.eval d.alpha1, rhs2Of eK rho (values d q))`. On any failure it returns none, and the fallback is `claimsMessage 0 0`.
- The causal runner takes `stored` as well as `pf`. The prover supplies it as part of its output, as it already does for the decision, so this makes no oracle call and is not a new channel.
- The obligations are restated:
  - (a) erasure/enrichment invariance is in the prefix, for every fixed stored;
  - (b) the reader depends only on stored and the first 33 entries;
  - (c) typed agreement is now with the decision's own `input`/`typedRows` on the same stored and prefix (this should be close to definitional; prove it);
  - (d) the ignored-slot theorem is for pf and pf' equal off index 33 with the SAME stored;
  - the budgets 136/975 are unchanged.
- Forbidden: reading V from the `.second` word annotation (it violates erasure invariance), substituting final-message coefficients, or treating a root as decoded openings, as the record says.
- Note for later stages, not for 2a: the row-33 absorb now depends on stored bytes that are not absorbed into the transcript before row 33. This is already true of the old model's FinalPart, through `rhs2Of ... (values data q)`, and it is the protocol as implemented (the openings are authenticated by Merkle, last on the packed path). The follow/decoder stages decode row-33 starts from query bytes and do not need stored.

Status: target not yet established.

## Resumed phase 2a after the stored-opening ruling

15 November 2026. The stopped-attempt narrative above is historical and is
superseded by this resumed implementation/evidence section. Resumption base is
`c591bbbc59e` (the lead ruling immediately after `d58e188c884`), branch
`aspis/r33-model-20261115`. Source revision for each receipt is this base plus
its recorded source SHA-256; the commit containing this record pins the final
three source files. No Rust or existing Lean module was edited. No push or merge.

Scope: model only, deployed packed `verify_hooked`, two-fold schedule.
`verify_with_certificate` and the one-fold variant are excluded. Phase 2a adds
`AspisR33Claims`, `AspisR33Reader`, and `AspisR33Protocol`; no Final, Follow,
Charge, FailureBound, or top theorem is changed. The 100-bit target and both top
right-hand sides are unchanged. Status: target not yet established.

### Interfaces and exact implementation choices

- `read33Bytes stored tr` consumes only `stored`, the public statement and
  `tr.rounds.take 33`; `read33 stored P` erases P before calling it.
  `derived33 stored P` encodes its result or the zero pair. The reader has no
  H, table, Program, proof-function or prover-call argument. It reconstructs V
  from `words p q` and the stored openings via the existing `typedRows`/`input`.
  It never reads the submitted `.second` word annotation, uses final-message
  coefficients as openings, or treats a root as decoded openings.
- Exact missing helper: `parseReachedS` checks both first-33 alignment and
  certificate alignment at 34–39, so directly running it on a 33-entry prefix
  would fail. `parsePrefix33S` uses **the same `parseSummed` byte parser** and
  exactly its first-33 alignment check. `parseReachedS_factor` proves that the
  unchanged terminal parser equals this helper followed by its original
  `AlignedCert` check. Thus no alternative byte parser or changed layout is
  substituted, and no certificate row is read by the causal reader. This is
  the explicit prefix-helper adjustment to the ruling's shorthand reference
  to `parseReachedS`, under the brief's low-level-helper allowance.
- The reader uses the decision's own `input p q (take33 tr)`, which itself
  applies `LiteralMatchingData.read (typedRows p q ...)` and checks existence
  of `D0InstanceAdmission.Fields`. `input_fields` identifies the resulting d
  and rho. `Fields` checks public parsing, query entry 31, ordinary rho entry
  32, and validity of those two payload constructors; it is an existing
  predicate, not a new assumed parser-correctness field. The new
  `typedRows_input_reads` additionally states all three matching-data/query/rho
  projections explicitly. Every unsuccessful Option read falls back; no
  acceptance hypothesis is needed for typed agreement.
- `ProtocolR33.msg` receives stored bytes explicitly, ahead of pf, index and
  prefix. `protocolR33` has 40 rows and ignores pf 33. Decoder and extractor
  are explicit parameters (no default extractor is introduced). Existing
  carriers remain unchanged. Generic rows accept any row count/start index;
  `verifierR33` fixes 40/0 and then calls the **unchanged** `dV_aspis` once,
  using pf 40 as terminal message. No second lambda read occurs in that decision.
- `transcriptR33`/`chainR33` are mathematical views; `rowsR33` contains only
  each current sampler and a bind to the next row. `rows_eval` proves equality
  with flattened chain traces. No transcript replay or H-dependent prover
  adapter occurs in a Program. Program equality under changes to pf 33 covers
  arbitrary prefixes, row ranges, messages, and oracle worlds. No statement
  restricts the prover's oracle queries, prequeries or cached answers.
- Failure is connected to the actual completed causal run: `read33_end`
  transports the reader from row 33 to the first 33 entries of row 40;
  `fallback_rejects` proves the Boolean output of `verifierR33` is false.
  `transcript_budget` is 136 on every input/prefix, the decision remains 975,
  and `verifier_budget` is their unchanged total 1111. The fallback makes no
  prover call by construction; its pure branch introduces no Program node.

These are local model/codec/execution laws. They do not prove Rust parsing or
encoding correspondence, accepted-run source refinement, prior-query follow,
first-hit charging, rejection-suffix source transport, extractor transport,
security probabilities, or either top theorem in the new execution environment.
Those remain later work requiring the next lead review. Imported generic
mathematics and the old decision budget retain all their original contracts.

### Theorem statements and limits

All names below are in `AspisR33`, in the open namespaces recorded in their
source modules. Each is a proved model statement with exactly the displayed
hypotheses. None establishes the Rust/source/security obligations listed above.

`AspisR33Claims.lean:16`, `claimsPayload_length`. The unframed canonical pair has 64 bytes.

```lean
theorem claimsPayload_length (a b : EW) : (claimsPayload a b).length = 64
```

`AspisR33Claims.lean:22`, `claimsMessage_payload`. The literal constructor is payload, with a 64-byte payload and its length frame.

```lean
theorem claimsMessage_payload (a b : EW) :
    ∃ (pl : Bytes) (h : pl.length = 64), claimsMessage a b =
      .payload (AspisRows40.Protocol.finalMessage pl h)
```

`AspisR33Claims.lean:27`, `decodePairS_claimsMessage`. The existing decision codec returns exactly the encoded pair.

```lean
theorem decodePairS_claimsMessage (a b : EW) :
    AspisOneTx.decodePairS (claimsMessage a b) = some (a, b)
```

`AspisR33Reader.lean:27`, `parseReachedS_factor`. Exact factorization of the unchanged full reached parser into the causal prefix phase and the later certificate-alignment check.

```lean
theorem parseReachedS_factor (stored : Bytes) (tr : ErasedPrefix) :
    parseReachedS stored tr = (parsePrefix33S stored tr).bind
      (fun p => if AlignedCert p tr then some p else none)
```

`AspisR33Reader.lean:37`, `parsePrefix33S_of_reached`. Every full reached parse supplies the same causal prefix parse.

```lean
theorem parsePrefix33S_of_reached (stored : Bytes) (tr : ErasedPrefix) (p : Parsed)
    (hp : parseReachedS stored tr = some p) : parsePrefix33S stored tr = some p
```

`AspisR33Reader.lean:61`, `derived33_failure`. Reader failure selects exactly the canonical zero pair.

```lean
theorem derived33_failure (stored : Bytes) (P : LiteralTranscript.Prefix)
    (h : read33 stored P = none) : derived33 stored P = claimsMessage 0 0
```

`AspisR33Reader.lean:65`, `derived33_success`. Reader success selects exactly the canonical computed pair.

```lean
theorem derived33_success (stored : Bytes) (P : LiteralTranscript.Prefix)
    (a b : EW) (h : read33 stored P = some (a, b)) :
    derived33 stored P = claimsMessage a b
```

`AspisR33Reader.lean:70`, `take33_idem`. Truncating an erased prefix twice has the same result.

```lean
theorem take33_idem (tr : ErasedPrefix) : take33 (take33 tr) = take33 tr
```

`AspisR33Reader.lean:74`, `read33Bytes_take33`. Reader truncation law on all prefixes, including short and malformed ones.

```lean
theorem read33Bytes_take33 (stored : Bytes) (tr : ErasedPrefix) :
    read33Bytes stored (take33 tr) = read33Bytes stored tr
```

`AspisR33Reader.lean:79`, `read33Bytes_first33`. Stored bytes, statement, and first 33 erased entries determine the result.

```lean
theorem read33Bytes_first33 (stored : Bytes) (P Q : ErasedPrefix)
    (hs : P.statement = Q.statement) (hr : P.rounds.take 33 = Q.rounds.take 33) :
    read33Bytes stored P = read33Bytes stored Q
```

`AspisR33Reader.lean:85`, `read33_erasure`. Equal erasures give equal reads for fixed stored bytes on all literal prefixes.

```lean
theorem read33_erasure (stored : Bytes) (P Q : LiteralTranscript.Prefix)
    (h : LiteralTranscript.erasePrefix P = LiteralTranscript.erasePrefix Q) :
    read33 stored P = read33 stored Q
```

`AspisR33Reader.lean:89`, `read33_enrich`. Arbitrary word enrichment preserves the read on every prefix.

```lean
theorem read33_enrich (stored : Bytes) (w : CanonicalCutEnrichedTranscript.Words)
    (P : LiteralTranscript.Prefix) :
    read33 stored (CanonicalCutEnrichedTranscript.enrichPrefix w P) = read33 stored P
```

`AspisR33Reader.lean:94`, `derived33_enrich`. Arbitrary word enrichment preserves the derived message on every prefix.

```lean
theorem derived33_enrich (stored : Bytes) (w : CanonicalCutEnrichedTranscript.Words)
    (P : LiteralTranscript.Prefix) :
    derived33 stored (CanonicalCutEnrichedTranscript.enrichPrefix w P) = derived33 stored P
```

`AspisR33Reader.lean:102`, `read33Bytes_typed_agreement`. On parsed/aligned prefix inputs, the computed pair agrees with the decision data and rho, and the exact typed matching-data read is supplied. Input success is an explicit domain hypothesis, not assumed globally.

```lean
theorem read33Bytes_typed_agreement (stored : Bytes) (tr : ErasedPrefix) (p : Parsed)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (hp : parseSummed stored = some p) (ha : Aligned p (take33 tr))
    (hq : queries (take33 tr) = some q) (hi : input p q (take33 tr) = some i) :
    read33Bytes stored tr = some (i.data.p1.eval i.data.alpha1,
      rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
        (QueryResidualBridge.values i.data q)) ∧
    D0InstanceAdmission.Fields (take33 tr) i ∧
      LiteralMatchingData.read (typedRows p q (take33 tr)) = some i.data
```

`AspisR33Reader.lean:116`, `typedRows_queries`. Restoring words preserves the exact ordered query reader on every prefix.

```lean
theorem typedRows_queries (p : Parsed) (q : Fin 22 → Fin 262144) (tr : ErasedPrefix) :
    LiteralQueryRead.queriesAt (typedRows p q tr) 31 = queries tr
```

`AspisR33Reader.lean:128`, `typedRows_rho`. The decision input rho equals the ordinary challenge read at row 32 of the restored typed rows.

```lean
theorem typedRows_rho (p : Parsed) (q : Fin 22 → Fin 262144) (tr : ErasedPrefix)
    (i : RecordedBinaryExperimentBin.SourceInputs) (hi : input p q tr = some i) :
    LiteralChallengeRead.ordinaryAt (typedRows p q tr) 32 = some i.rho
```

`AspisR33Reader.lean:135`, `typedRows_input_reads`. All three typed projections (matching data, ordered queries, rho) are identified with the same successful decision input.

```lean
theorem typedRows_input_reads (p : Parsed) (q : Fin 22 → Fin 262144) (tr : ErasedPrefix)
    (i : RecordedBinaryExperimentBin.SourceInputs) (hq : queries tr = some q)
    (hi : input p q tr = some i) :
    LiteralMatchingData.read (typedRows p q tr) = some i.data ∧
      LiteralQueryRead.queriesAt (typedRows p q tr) 31 = some q ∧
      LiteralChallengeRead.ordinaryAt (typedRows p q tr) 32 = some i.rho
```

`AspisR33Reader.lean:146`, `read33Bytes_of_input`. A full reached parse and successful decision input give the identical computed pair, without acceptance or freshness premises.

```lean
theorem read33Bytes_of_input (stored : Bytes) (tr : ErasedPrefix) (p : Parsed)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (hp : parseReachedS stored tr = some p) (hq : queries (take33 tr) = some q)
    (hi : input p q (take33 tr) = some i) :
    read33Bytes stored tr = some (i.data.p1.eval i.data.alpha1,
      rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
        (QueryResidualBridge.values i.data q))
```

`AspisR33Reader.lean:157`, `read33Bytes_failure_rejects`. If the pure reader fails, the unchanged terminal decision rejects for every H and terminal message.

```lean
theorem read33Bytes_failure_rejects (stored : Bytes) (tr : ErasedPrefix)
    (m : ErasedMessage) (H : Bytes → State) (hf : read33Bytes stored tr = none) :
    (eval H (dV_aspis stored tr m)).2 = false
```

`AspisR33Protocol.lean:56`, `message_off33`. Every submitted index other than 33 is unchanged.

```lean
theorem message_off33 (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pf : LiteralByteProtocol.Proof) (i : Nat) (P : LiteralTranscript.Prefix)
    (hi : i ≠ 33) : (protocolR33 D E).msg stored pf i P = pf i
```

`AspisR33Protocol.lean:60`, `message_33`. Index 33 is the internally derived message for the same stored bytes.

```lean
theorem message_33 (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pf : LiteralByteProtocol.Proof) (P : LiteralTranscript.Prefix) :
    (protocolR33 D E).msg stored pf 33 P = derived33 stored P
```

`AspisR33Protocol.lean:65`, `transcript_first33`. Mathematical prefixes through n = 33 equal the R1 transcript.

```lean
theorem transcript_first33 (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (pf : LiteralByteProtocol.Proof) (n : Nat) (hn : n ≤ 33) :
    transcriptR33 (protocolR33 D E) stored H pub pf n =
      (LiteralByteProtocol.protocol D E).transcript H pub pf n
```

`AspisR33Protocol.lean:81`, `chain_first33`. Each row-chain below 33 is the R1 chain.

```lean
theorem chain_first33 (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (pf : LiteralByteProtocol.Proof) (i : Nat) (hi : i < 33) :
    chainR33 (protocolR33 D E) stored H pub pf i =
      (LiteralByteProtocol.protocol D E).chain H pub pf i
```

`AspisR33Protocol.lean:92`, `message_ignore33`. Changing only submitted slot 33 leaves every actual chosen message unchanged.

```lean
theorem message_ignore33 (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pf pf' : LiteralByteProtocol.Proof)
    (hpf : ∀ i, i ≠ 33 → pf i = pf' i) (i : Nat) (P : LiteralTranscript.Prefix) :
    (protocolR33 D E).msg stored pf i P = (protocolR33 D E).msg stored pf' i P
```

`AspisR33Protocol.lean:102`, `rows_ignore33`. Literal Program equality under changes only to pf 33, for every starting prefix, index, and row count. Same stored bytes are used.

```lean
theorem rows_ignore33 (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pf pf' : LiteralByteProtocol.Proof)
    (hpf : ∀ i, i ≠ 33 → pf i = pf' i) (k i : Nat) (P : LiteralTranscript.Prefix) :
    rowsR33 (protocolR33 D E) stored pf k i P =
      rowsR33 (protocolR33 D E) stored pf' k i P
```

`AspisR33Protocol.lean:116`, `rows_eval_ignore33`. Every H gives identical complete trace/output pairs for those Programs.

```lean
theorem rows_eval_ignore33 (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pf pf' : LiteralByteProtocol.Proof)
    (hpf : ∀ i, i ≠ 33 → pf i = pf' i) (H : Bytes → State)
    (k i : Nat) (P : LiteralTranscript.Prefix) :
    eval H (rowsR33 (protocolR33 D E) stored pf k i P) =
      eval H (rowsR33 (protocolR33 D E) stored pf' k i P)
```

`AspisR33Protocol.lean:126`, `rows_eval`. Sequential runner evaluation is exactly the flattened chain traces and final mathematical prefix; the runner does not replay transcripts.

```lean
theorem rows_eval (pr : ProtocolR33) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (k i : Nat) :
    eval H (rowsR33 pr stored pf k i (transcriptR33 pr stored H pub pf i)) =
      (((List.range' i k).map fun j => (eval H (chainR33 pr stored H pub pf j).toProgram).1).flatten,
        transcriptR33 pr stored H pub pf (i+k))
```

`AspisR33Protocol.lean:144`, `sampler_length`. The existing per-row allowance holds for arbitrary literal prefixes/messages.

```lean
theorem sampler_length (H : Bytes → State) (n : Nat) (P : LiteralTranscript.Prefix)
    (m : LiteralTranscript.Message) :
    (eval H (LiteralByteSampler.samp n P m).toProgram).1.length ≤ rowBudget n
```

`AspisR33Protocol.lean:152`, `rows_budget`. The new runner meets the sum of row allowances on all prefixes and row ranges.

```lean
theorem rows_budget (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (H : Bytes → State) (pf : LiteralByteProtocol.Proof)
    (k i : Nat) (P : LiteralTranscript.Prefix) :
    (eval H (rowsR33 (protocolR33 D E) stored pf k i P)).1.length ≤
      ((List.range' i k).map rowBudget).sum
```

`AspisR33Protocol.lean:166`, `transcript_budget`. The actual new 40-row Program issues at most 136 calls on every input, including failure/fallback.

```lean
theorem transcript_budget (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (pf : LiteralByteProtocol.Proof) :
    (eval H (rowsR33 (protocolR33 D E) stored pf 40 0 ⟨pub, []⟩)).1.length ≤ 136
```

`AspisR33Protocol.lean:173`, `transcript_statement`. The causal transcript retains the initial public statement.

```lean
theorem transcript_statement (pr : ProtocolR33) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (n : Nat) :
    (transcriptR33 pr stored H pub pf n).statement = pub
```

`AspisR33Protocol.lean:180`, `transcript_length`. The causal transcript has exactly n entries.

```lean
theorem transcript_length (pr : ProtocolR33) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (n : Nat) :
    (transcriptR33 pr stored H pub pf n).rounds.length = n
```

`AspisR33Protocol.lean:187`, `transcript_take`. Earlier mathematical rows are the initial segment of later rows.

```lean
theorem transcript_take (pr : ProtocolR33) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (k i : Nat) :
    (transcriptR33 pr stored H pub pf (i+k)).rounds.take i =
      (transcriptR33 pr stored H pub pf i).rounds
```

`AspisR33Protocol.lean:200`, `read33_end`. The reader on the 40-entry output equals its read before internal row 33.

```lean
theorem read33_end (pr : ProtocolR33) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) :
    read33 stored (transcriptR33 pr stored H pub pf 40) =
      read33 stored (transcriptR33 pr stored H pub pf 33)
```

`AspisR33Protocol.lean:218`, `verifier_eval`. Exact trace and output of the local runner plus the unchanged terminal decision.

```lean
theorem verifier_eval (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (pf : LiteralByteProtocol.Proof) :
    eval H (verifierR33 D E stored pub pf) =
      let P := transcriptR33 (protocolR33 D E) stored H pub pf 40
      let terminal := eval H (AspisOneTx.dV_aspis stored (LiteralTranscript.erasePrefix P)
        (LiteralTranscript.erase (pf 40)))
      ((((List.range 40).map fun j =>
        (eval H (chainR33 (protocolR33 D E) stored H pub pf j).toProgram).1).flatten) ++ terminal.1,
        terminal.2)
```

`AspisR33Protocol.lean:233`, `verifier_ignore33`. Complete verifier Program equality, including terminal checking, under changes only to pf 33.

```lean
theorem verifier_ignore33 (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pub : LiteralTranscript.Public) (pf pf' : LiteralByteProtocol.Proof)
    (hpf : ∀ i, i ≠ 33 → pf i = pf' i) :
    verifierR33 D E stored pub pf = verifierR33 D E stored pub pf'
```

`AspisR33Protocol.lean:240`, `fallback_rejects`. Failure before row 33 makes the actual complete causal verifier return false, for every H.

```lean
theorem fallback_rejects (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (pf : LiteralByteProtocol.Proof)
    (hf : read33 stored (transcriptR33 (protocolR33 D E) stored H pub pf 33) = none) :
    (eval H (verifierR33 D E stored pub pf)).2 = false
```

`AspisR33Protocol.lean:249`, `decision_budget`. The unchanged decision on the new causal transcript issues at most 975 calls on every input.

```lean
theorem decision_budget (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (pf : LiteralByteProtocol.Proof) :
    (eval H (AspisOneTx.dV_aspis stored
      (LiteralTranscript.erasePrefix (transcriptR33 (protocolR33 D E) stored H pub pf 40))
      (LiteralTranscript.erase (pf 40)))).1.length ≤ 975
```

`AspisR33Protocol.lean:258`, `verifier_budget`. The new complete causal verifier has the unchanged 1111-call total.

```lean
theorem verifier_budget (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (pf : LiteralByteProtocol.Proof) :
    (eval H (verifierR33 D E stored pub pf)).1.length ≤ 1111
```

### Reused versus new evidence

Existing protocol/model lemmas explicitly reused in the new proofs are exactly:
`SelectedFieldSequenceCodec.encodeWide_length`,
`SelectedFieldSequenceCodec.decodeWide_encode`,
`AspisRows40.Protocol.payloadOf_final`, `AspisOneTx.parsedS`,
`OraclePortStoredDecisionDraftC4.input_fields`,
`CanonicalCutEnrichedTranscript.erasePrefix_enrich`,
`AspisOneTx.accepted_detailsS`, `LiteralByteSampler.eval_eq`,
`OracleDecisionPrereqSampler.sampler_length`,
`AspisRec40.CallBudget.budget_sum`, and `AspisOneTx.decision_budgetS`.
The existing definitions (not extra hypotheses) reused are `parseSummed`,
`parseReachedS`, `Aligned`, `AlignedCert`, `take33`, `queries`, `input`,
`typedRows`, `rhs2Of`, `values`, `rhoOf`, `finalMessage`, `decodePairS`,
`LiteralTranscript.erase/erasePrefix`, `LiteralByteSampler.samp`, the existing
R1 protocol and carriers, `rowBudget`, `D0InstanceAdmission.Fields`, and the
three typed reader definitions. New lemmas in these files are reused locally.

Structural library lemmas explicitly named in proofs are `Option.bind_some`,
`Option.map_some`, `Matrix.cons_val_zero`, `Matrix.cons_val_one`,
`Matrix.head_cons` (the last is an unused simp argument), `List.take_take`,
`Nat.min_self`, `congrArg₂`, `congrArg`, `Bool.eq_false_iff`, `if_neg`,
`eval_bind`, `List.range'_succ`, `Nat.add_comm`, `Nat.add_left_comm`,
`List.length_map`, `List.length_append`, `Nat.add_le_add`,
`List.range_eq_range'`, `Nat.zero_add`, `List.take_append_of_le_length`,
`List.map_take`, `List.take_of_length_le`, and `Nat.succ` congruence.
Standard `simp`/`omega`, constructor reduction and equality induction are also
used; the axiom audit covers their kernel terms. No old global chain/transcript
identity after row 33, imported compiler instance, probability theorem or
H-dependent prover transformation is used.

New evidence consists of the exact theorem statements above, new source and
object hashes, and the focused host receipts below. The r6 cache/closure
results in the earlier record remain **historical reused evidence**, not newly
replayed results. No package-wide, frozen-manifest, runtime, adversarial,
Aeneas, SBF, Rust, or top-theorem build ran. No new coherent release closure or
source-to-artifact refinement is claimed. No key/wallet work occurred.

### Host build provenance, commands and receipts

Host: `ssh -o BatchMode=yes dombarker@100.108.41.90`.
`W=/home/dombarker/project-offloads/future-version-20261111`,
`L=/home/dombarker/project-offloads/codex-cx-replay-l187-20261109`.
All new host source/object/script writes are under `W/r33`; the slot wrapper
writes its required receipts under `W/receipts/<attempt>`. No source/object was
copied or hardlinked into the reused r6 workspace. No raw L187 `objs` path was
used. No process other than our launched jobs was controlled; no deletion ran.
The new compile script was written as `compile.sh.new` and renamed into place.
Nothing approaching 2 GB was written.

Every command in the receipt table is exactly
`bash $W/fv_slot.sh <attempt> 180 bash $W/r33/compile.sh <target>`;
long launches used `nohup` in a separate ssh call and were subsequently polled.
The first claims attempt was a short foreground ssh call. Every invocation ran
one smallest affected new module, never a dependency build. The script is:

```bash
#!/bin/bash
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
L=/home/dombarker/project-offloads/codex-cx-replay-l187-20261109
TCD=$HOME/.elan/toolchains/leanprover--lean4---v4.32.0
cd "$W/r33"
export PATH="$TCD/bin:/usr/bin:/bin"
export LEAN_PATH="$W/r33/out:$W/x3/map4-old/out:$W/x3/l187-carried4:$L/base_ref"
echo "LEAN_PATH=$LEAN_PATH"
lean --version
sha256sum "src/$1.lean"
lake env lean -j1 -M7000 -DElab.async=false -R src -o "out/$1.olean" "src/$1.lean"
```

`lake env lean` outside a Lake project uses the explicitly supplied pinned
native toolchain and LEAN_PATH; no dependency fetch/build is requested. The
printed version is Lean 4.32.0, commit
`8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Release, x86_64 Linux.
The script SHA-256 is
`216f45c21cd67842563f755f2d67865cfbbb33724ef43469165d0729f8599f16`.
All final local source hashes were compared with `sha256sum` on the host.

r6 SOURCE_COMMIT is `8a493a87b55966aa2bcc16ec0348d874dbd14f15`.
Checked reused source hashes (paths relative to W/x3 unless prefixed L/src):

| Source | SHA-256 |
|---|---|
| chain4-trimmed/AspisOneTxDecision.lean | `0390bca5c7ea73d4347392e0cee2fb0d78d4713200b965d9051b97a7f1eff5e6` |
| chain4-trimmed/AspisRows40Protocol.lean | `b7164ca6b7f39d52a6f0649cb35ade79156761f7db190970528840433f0f66cc` |
| chain4-trimmed/AspisRec40CallBudget.lean | `ec324a479209efb443b6a7f123c3eb74463adc7e9ae629f00932ffbc312d8340` |
| chain4-trimmed/AspisOneTxSummedLayout.lean | `081883a481dfe7601047b9e0d783ae1ec8a24c117b8e69fdac7f23647d4927b9` |
| trimmed4/OraclePortStoredDecisionDraftC4.lean | `2b1b06e0acbf6e375b2b354edbe9a57e57e0586a6b2d1b4e1ab04b5f7918b64c` |
| L/src/R1LiteralMatchingData.lean | `abc312f7b2df337d96c97ebb4e8aab8eab70324d204751daf488d3e4206602b3` |
| L/src/R1SelectedFieldSequenceCodec.lean | `20b160b54b5db27d09e0d5461aeb9839897d454546924d5695bde87854261342` |
| L/src/OracleDecisionPrereqSampler.lean | `042bf27a3f1d4da6c1c10f6b8ee65536ca065fb79ead719b27bf941599a4cda5` |
| L/src/OraclePortSelectedDraft.lean | `914444e62fefb811dcff02577c7719c5ca5853f4ebcc1d93f48146aa2e70ae98` |
| L/src/D0InstanceAdmission.lean | `5044ebb5aed162707bb09835ac0adf3a110bd5ef920099dac2771aade6453fa6` |

Checked reused direct object hashes:
`map4-old/out/AspisOneTxDecision.olean` =
`5359f606b14b98987d6b54fb4155a225677440b21856ff6030ed79c8536df4a2`;
`map4-old/out/AspisRec40CallBudget.olean` =
`ee705c62ab2cc882fdcb8d005ec3e5fdb44843143544d5549dbed3bc991ab801`;
`l187-carried4/R1SelectedFieldSequenceCodec.olean` =
`793f09f3da32b86d17722a7df78f361ca52d52ffecd0c5af487ff02bf448c4a1`.
The cache's recorded `env.txt` agrees with the three r6 paths after our overlay.
These checks identify reused inputs, not a cold recompilation of dependencies.

Final source and object hashes:

| Module | Source SHA-256 | W/r33/out object SHA-256 |
|---|---|---|
| AspisR33Claims | `cc1daa52aa2a7ad079168c1508a88b98db33c5f6594028b3141da1e0b3ccb31c` | `0b8aa50a201ebaa49b8c21ac217de23f38b18b71144d43f774ab202868652571` |
| AspisR33Reader | `a62c7a155edb2a4896854f79fa01e1c06b7105d4bbdc9a7661bf1651990137f7` | `e3e51cee7076a642e35cab970dd08eb203bb9ec9df2c8cb9eb2eadbeaca92845` |
| AspisR33Protocol | `e657bc5a703e370180fa323e98e3362eee883a4692d83a86081386721f3ac315` | `8265f0ae03d423fd47d0832e3f12f427da499153905ecf6c9bf596e2f12abaf5` |

Every scope has `memory.high 6442450944`, `memory.max 8589934592`,
`memory.swap.max 0`, `pids.max 256`; per-module options are `-j1 -M7000
-DElab.async=false`. All receipts report `Swaps: 0` and all six scope memory
counters (`low`, `high`, `max`, `oom`, `oom_kill`, `oom_group_kill`) are zero.
Peak RSS below is `/usr/bin/time -v`; cgroup peak is separately recorded in
bytes (shared mapped pages account differently). Each admission line below
records the aggregate reservations and available memory before launch. No job
was memory-killed or hit a review threshold. The wrapper admission policy was
read, not modified.

| Attempt | Target | Source SHA-256 | Exit | Wall | Peak RSS kB | cgroup peak bytes | Swaps |
|---|---|---|---:|---|---:|---:|---:|
| R33-claims-1 | AspisR33Claims | `e78bf3a4d0f6c72aaaca43532faa6381719a8cd0032cf5149346737fda2763f6` | 1 | 0:12.19 | 4086492 | 5002641408 | 0 |
| R33-claims-2 | AspisR33Claims | `cc1daa52aa2a7ad079168c1508a88b98db33c5f6594028b3141da1e0b3ccb31c` | 0 | 0:04.38 | 4168996 | 515584000 | 0 |
| R33-reader-1 | AspisR33Reader | `3ac9dcd7d3864872cec3aae4784508375dbe93a661f91ef3155d99942309e69d` | 1 | 0:04.82 | 4157720 | 468631552 | 0 |
| R33-reader-2 | AspisR33Reader | `dd72bd5ad65796b351a975c54d1be645fdc21f7c72854c01034132d74f94ae59` | 0 | 0:07.41 | 4183448 | 483823616 | 0 |
| R33-reader-3 | AspisR33Reader | `68203dce9771244e665b1ccfaba88fcc76339a0e2b0c501528bbeefb697018e2` | 0 | 0:05.94 | 4186644 | 450310144 | 0 |
| R33-reader-4 | AspisR33Reader | `4a03351c3adc647811d63bf2a602a41c34626164db6329d6ba9732a289ee3e3e` | 0 | 0:07.04 | 4188112 | 450588672 | 0 |
| R33-reader-5 | AspisR33Reader | `6976a1fb7bddc850408e3d511616872775203078fe907e26ee5e3dca4985d678` | 1 | 0:08.71 | 4172136 | 445231104 | 0 |
| R33-reader-6 | AspisR33Reader | `a62c7a155edb2a4896854f79fa01e1c06b7105d4bbdc9a7661bf1651990137f7` | 0 | 0:10.26 | 4190180 | 452038656 | 0 |
| R33-protocol-1 | AspisR33Protocol | `58df493bbb2bd8f4e397d51b82aa55d731bf72cde82ea3eff0c76d1f4cb02cb4` | 1 | 0:04.41 | 4178184 | 452362240 | 0 |
| R33-protocol-2 | AspisR33Protocol | `8c549364d2146b5b36de00e5394a9d2431c636252deb49e921c09eeacc4d221e` | 1 | 0:04.81 | 4175548 | 442867712 | 0 |
| R33-protocol-3 | AspisR33Protocol | `e657bc5a703e370180fa323e98e3362eee883a4692d83a86081386721f3ac315` | 0 | 0:05.27 | 4194884 | 453894144 | 0 |
| R33-protocol-4 | AspisR33Protocol | `e657bc5a703e370180fa323e98e3362eee883a4692d83a86081386721f3ac315` | 0 | 0:05.47 | 4195104 | 455335936 | 0 |

Attempt reasons/results: claims-1 fixed a namespace and erasure projection;
claims-2 passed. reader-1 fixed a namespace, monadic simplification and prefix
constructor equality; reader-2 passed the core reader; reader-3 added and
compiled prefix-only typed agreement; reader-4 added and compiled explicit
success/fallback message equations; reader-5 added query/rho projections and
found an unresolved query-value match; reader-6 case-split that small tagged
value and passed the final reader. protocol-1 found local elaboration/range
lemma/prefix proof errors; protocol-2 isolated the sampler field projection in
the budget; protocol-3 fixed it and passed. protocol-4 is the single dependent
check against the final reader-6 object, which adds the explicit query/rho
projections; it passed. No unchanged full regression was repeated.

Receipt key lines and complete `#print axioms` output follow. Failed attempts
are **not theorem evidence**: Lean's error recovery prints `sorryAx` for the
unresolved declarations/dependents in those failed runs. No `sorry`, axiom,
admitted fact or correctness field occurs in the committed sources. Every
printed theorem in each final passing module has exactly
`[propext, Classical.choice, Quot.sound]`. The only final warnings are unused
simp arguments in claims/reader; the final protocol has no warning.

`W/receipts/R33-claims-1/` (command as above; argv target `AspisR33Claims`):

```text
slot.txt:
slot 3
cpus 8-11
cap 8G high 6144M
scope_wall:
1794774654.064933291 1794774666.322389070
admission.log:
2026-11-15T20:30:54Z try=0 running_scopes=4 running_memory_max_bytes=19327352832 mem_available_bytes=56388456448 load=7 admit
limits.txt:
memory.high 6442450944
memory.max 8589934592
memory.swap.max 0
pids.max 256
memory_events:
low 0
high 0
max 0
oom 0
oom_kill 0
oom_group_kill 0
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:12.19
Maximum resident set size (kbytes): 4086492
Swaps: 0
Exit status: 1
cgroup_memory_peak: 5002641408
exit: 1
'AspisR33.claimsPayload_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.claimsMessage_payload' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisR33.decodePairS_claimsMessage' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

`W/receipts/R33-claims-2/` (command as above; argv target `AspisR33Claims`):

```text
slot.txt:
slot 2
cpus 4-7
cap 8G high 6144M
scope_wall:
1794774715.110425125 1794774719.554153560
admission.log:
2026-11-15T20:31:55Z try=0 running_scopes=4 running_memory_max_bytes=19327352832 mem_available_bytes=56831315968 load=6 admit
limits.txt:
memory.high 6442450944
memory.max 8589934592
memory.swap.max 0
pids.max 256
memory_events:
low 0
high 0
max 0
oom 0
oom_kill 0
oom_group_kill 0
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:04.38
Maximum resident set size (kbytes): 4168996
Swaps: 0
Exit status: 0
cgroup_memory_peak: 515584000
exit: 0
'AspisR33.claimsPayload_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.claimsMessage_payload' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.decodePairS_claimsMessage' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`W/receipts/R33-reader-1/` (command as above; argv target `AspisR33Reader`):

```text
slot.txt:
slot 2
cpus 4-7
cap 8G high 6144M
scope_wall:
1794774797.176833394 1794774802.062060732
admission.log:
2026-11-15T20:33:17Z try=0 running_scopes=3 running_memory_max_bytes=15032385536 mem_available_bytes=56754634752 load=7 admit
limits.txt:
memory.high 6442450944
memory.max 8589934592
memory.swap.max 0
pids.max 256
memory_events:
low 0
high 0
max 0
oom 0
oom_kill 0
oom_group_kill 0
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:04.82
Maximum resident set size (kbytes): 4157720
Swaps: 0
Exit status: 1
cgroup_memory_peak: 468631552
exit: 1
'AspisR33.parseReachedS_factor' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisR33.parsePrefix33S_of_reached' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisR33.take33_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_take33' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_first33' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisR33.read33_erasure' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisR33.read33_enrich' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisR33.derived33_enrich' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_failure_rejects' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

`W/receipts/R33-reader-2/` (command as above; argv target `AspisR33Reader`):

```text
slot.txt:
slot 4
cpus 12-15
cap 8G high 6144M
scope_wall:
1794774840.630936581 1794774848.120114527
admission.log:
2026-11-15T20:34:00Z try=0 running_scopes=6 running_memory_max_bytes=27917287424 mem_available_bytes=56485322752 load=9 admit
limits.txt:
memory.high 6442450944
memory.max 8589934592
memory.swap.max 0
pids.max 256
memory_events:
low 0
high 0
max 0
oom 0
oom_kill 0
oom_group_kill 0
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:07.41
Maximum resident set size (kbytes): 4183448
Swaps: 0
Exit status: 0
cgroup_memory_peak: 483823616
exit: 0
'AspisR33.parseReachedS_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.parsePrefix33S_of_reached' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.take33_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_take33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_first33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33_erasure' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.derived33_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_of_input' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_failure_rejects' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`W/receipts/R33-reader-3/` (command as above; argv target `AspisR33Reader`):

```text
slot.txt:
slot 2
cpus 4-7
cap 8G high 6144M
scope_wall:
1794774900.377317838 1794774906.389733462
admission.log:
2026-11-15T20:35:00Z try=0 running_scopes=3 running_memory_max_bytes=15032385536 mem_available_bytes=55956385792 load=9 admit
limits.txt:
memory.high 6442450944
memory.max 8589934592
memory.swap.max 0
pids.max 256
memory_events:
low 0
high 0
max 0
oom 0
oom_kill 0
oom_group_kill 0
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:05.94
Maximum resident set size (kbytes): 4186644
Swaps: 0
Exit status: 0
cgroup_memory_peak: 450310144
exit: 0
'AspisR33.parseReachedS_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.parsePrefix33S_of_reached' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.take33_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_take33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_first33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33_erasure' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.derived33_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_typed_agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_of_input' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_failure_rejects' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`W/receipts/R33-reader-4/` (command as above; argv target `AspisR33Reader`):

```text
slot.txt:
slot 2
cpus 4-7
cap 8G high 6144M
scope_wall:
1794775012.441599428 1794775019.598911224
admission.log:
2026-11-15T20:36:52Z try=0 running_scopes=6 running_memory_max_bytes=27917287424 mem_available_bytes=54459748352 load=11 admit
limits.txt:
memory.high 6442450944
memory.max 8589934592
memory.swap.max 0
pids.max 256
memory_events:
low 0
high 0
max 0
oom 0
oom_kill 0
oom_group_kill 0
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:07.04
Maximum resident set size (kbytes): 4188112
Swaps: 0
Exit status: 0
cgroup_memory_peak: 450588672
exit: 0
'AspisR33.parseReachedS_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.parsePrefix33S_of_reached' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.derived33_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.derived33_success' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.take33_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_take33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_first33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33_erasure' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.derived33_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_typed_agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_of_input' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_failure_rejects' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`W/receipts/R33-reader-5/` (command as above; argv target `AspisR33Reader`):

```text
slot.txt:
slot 2
cpus 4-7
cap 8G high 6144M
scope_wall:
1794775156.488910090 1794775165.267570854
admission.log:
2026-11-15T20:39:16Z try=0 running_scopes=7 running_memory_max_bytes=32212254720 mem_available_bytes=54646226944 load=11 admit
limits.txt:
memory.high 6442450944
memory.max 8589934592
memory.swap.max 0
pids.max 256
memory_events:
low 0
high 0
max 0
oom 0
oom_kill 0
oom_group_kill 0
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:08.71
Maximum resident set size (kbytes): 4172136
Swaps: 0
Exit status: 1
cgroup_memory_peak: 445231104
exit: 1
'AspisR33.parseReachedS_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.parsePrefix33S_of_reached' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.derived33_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.derived33_success' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.take33_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_take33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_first33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33_erasure' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.derived33_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_typed_agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.typedRows_queries' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisR33.typedRows_rho' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.typedRows_input_reads' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_of_input' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_failure_rejects' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`W/receipts/R33-reader-6/` (command as above; argv target `AspisR33Reader`):

```text
slot.txt:
slot 2
cpus 4-7
cap 8G high 6144M
scope_wall:
1794775224.761025057 1794775235.104891368
admission.log:
2026-11-15T20:40:24Z try=0 running_scopes=9 running_memory_max_bytes=40802189312 mem_available_bytes=53819375616 load=13 admit
limits.txt:
memory.high 6442450944
memory.max 8589934592
memory.swap.max 0
pids.max 256
memory_events:
low 0
high 0
max 0
oom 0
oom_kill 0
oom_group_kill 0
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:10.26
Maximum resident set size (kbytes): 4190180
Swaps: 0
Exit status: 0
cgroup_memory_peak: 452038656
exit: 0
'AspisR33.parseReachedS_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.parsePrefix33S_of_reached' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.derived33_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.derived33_success' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.take33_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_take33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_first33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33_erasure' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.derived33_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_typed_agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.typedRows_queries' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.typedRows_rho' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.typedRows_input_reads' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_of_input' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_failure_rejects' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`W/receipts/R33-protocol-1/` (command as above; argv target `AspisR33Protocol`):

```text
slot.txt:
slot 2
cpus 4-7
cap 8G high 6144M
scope_wall:
1794774929.379092648 1794774933.860374202
admission.log:
2026-11-15T20:35:29Z try=0 running_scopes=3 running_memory_max_bytes=15032385536 mem_available_bytes=56075587584 load=9 admit
limits.txt:
memory.high 6442450944
memory.max 8589934592
memory.swap.max 0
pids.max 256
memory_events:
low 0
high 0
max 0
oom 0
oom_kill 0
oom_group_kill 0
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:04.41
Maximum resident set size (kbytes): 4178184
Swaps: 0
Exit status: 1
cgroup_memory_peak: 452362240
exit: 1
'AspisR33.message_off33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.message_33' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisR33.transcript_first33' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisR33.chain_first33' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisR33.message_ignore33' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisR33.rows_ignore33' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisR33.rows_eval_ignore33' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisR33.rows_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.sampler_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.rows_budget' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisR33.transcript_budget' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisR33.transcript_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_take' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisR33.read33_end' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisR33.verifier_eval' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisR33.verifier_ignore33' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisR33.fallback_rejects' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisR33.decision_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`W/receipts/R33-protocol-2/` (command as above; argv target `AspisR33Protocol`):

```text
slot.txt:
slot 2
cpus 4-7
cap 8G high 6144M
scope_wall:
1794775060.924791259 1794775065.809956596
admission.log:
2026-11-15T20:37:40Z try=0 running_scopes=6 running_memory_max_bytes=27917287424 mem_available_bytes=55465746432 load=11 admit
limits.txt:
memory.high 6442450944
memory.max 8589934592
memory.swap.max 0
pids.max 256
memory_events:
low 0
high 0
max 0
oom 0
oom_kill 0
oom_group_kill 0
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:04.81
Maximum resident set size (kbytes): 4175548
Swaps: 0
Exit status: 1
cgroup_memory_peak: 442867712
exit: 1
'AspisR33.message_off33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.message_33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_first33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.chain_first33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.message_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.rows_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.rows_eval_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.rows_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.sampler_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.rows_budget' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisR33.transcript_budget' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisR33.transcript_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_take' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33_end' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.verifier_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.verifier_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.fallback_rejects' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.decision_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.verifier_budget' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

`W/receipts/R33-protocol-3/` (command as above; argv target `AspisR33Protocol`):

```text
slot.txt:
slot 2
cpus 4-7
cap 8G high 6144M
scope_wall:
1794775116.522104241 1794775121.877059605
admission.log:
2026-11-15T20:38:36Z try=0 running_scopes=6 running_memory_max_bytes=27917287424 mem_available_bytes=54987485184 load=11 admit
limits.txt:
memory.high 6442450944
memory.max 8589934592
memory.swap.max 0
pids.max 256
memory_events:
low 0
high 0
max 0
oom 0
oom_kill 0
oom_group_kill 0
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:05.27
Maximum resident set size (kbytes): 4194884
Swaps: 0
Exit status: 0
cgroup_memory_peak: 453894144
exit: 0
'AspisR33.message_off33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.message_33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_first33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.chain_first33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.message_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.rows_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.rows_eval_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.rows_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.sampler_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.rows_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_take' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33_end' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.verifier_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.verifier_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.fallback_rejects' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.decision_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.verifier_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`W/receipts/R33-protocol-4/` (command as above; argv target `AspisR33Protocol`):

```text
slot.txt:
slot 2
cpus 4-7
cap 8G high 6144M
scope_wall:
1794775292.249821178 1794775297.777413595
admission.log:
2026-11-15T20:41:32Z try=0 running_scopes=8 running_memory_max_bytes=36507222016 mem_available_bytes=54499299328 load=13 admit
limits.txt:
memory.high 6442450944
memory.max 8589934592
memory.swap.max 0
pids.max 256
memory_events:
low 0
high 0
max 0
oom 0
oom_kill 0
oom_group_kill 0
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:05.47
Maximum resident set size (kbytes): 4195104
Swaps: 0
Exit status: 0
cgroup_memory_peak: 455335936
exit: 0
'AspisR33.message_off33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.message_33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_first33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.chain_first33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.message_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.rows_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.rows_eval_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.rows_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.sampler_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.rows_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_take' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33_end' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.verifier_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.verifier_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.fallback_rejects' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.decision_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.verifier_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Phase-2a handoff

Established model statements (full quantifiers/hypotheses and all supporting
statements are reproduced in the theorem inventory above):

- For every a,b, `decodePairS (claimsMessage a b) = some (a,b)`;
  the message is payload-tagged and the unframed payload length is 64:
  `AspisR33Claims.lean:27`,
  `AspisR33Claims.lean:22`,
  `AspisR33Claims.lean:16`.
- For every fixed stored, `read33Bytes stored (take33 tr) = read33Bytes stored tr`;
  equal erased prefixes and arbitrary word enrichment preserve the read:
  `AspisR33Reader.lean:74`,
  `AspisR33Reader.lean:85`,
  `AspisR33Reader.lean:89`. Parsed/aligned successful inputs return
  `(i.data.p1.eval i.data.alpha1,
  rhs2Of eK (rhoOf i.rho) (values i.data q))`, with the same typed data,
  ordered queries and rho as the decision:
  `AspisR33Reader.lean:102`,
  `AspisR33Reader.lean:135`.
- For all H, stored, pub, pf, the new transcript at n≤33 and chains i<33
  equal R1's: `AspisR33Protocol.lean:65`,
  `AspisR33Protocol.lean:81`. If `∀i, i≠33 → pf i=pf' i`, the same stored
  gives equal `rowsR33` Programs for every k,i,P, hence equal trace/output
  pairs for every H, and equal complete verifier Programs:
  `AspisR33Protocol.lean:102`,
  `AspisR33Protocol.lean:116`,
  `AspisR33Protocol.lean:233`.
- `eval H (rowsR33 pr stored pf k i (transcriptR33 ... i))` is exactly
  `(flatten (map (row-chain trace) (range' i k)), transcriptR33 ... (i+k))`:
  `AspisR33Protocol.lean:126`. No mathematical transcript is replayed in the Program.
- For all inputs, the actual new 40-row runner has trace length ≤136,
  its unchanged decision has trace length ≤975, and its complete verifier
  has trace length ≤1111:
  `AspisR33Protocol.lean:166`,
  `AspisR33Protocol.lean:249`,
  `AspisR33Protocol.lean:258`. `read33 ... transcript33 = none` implies
  `derived33 ... = claimsMessage 0 0` and the complete verifier output is
  false: `AspisR33Reader.lean:61`,
  `AspisR33Protocol.lean:240`. No added prover call or oracle-freshness
  premise is used.

New versus reused evidence: the pure codec/reader, exact reached-parser
factorization, causal execution and ignored-slot proofs are new, as are their
focused host receipts. The canonical field codec, erasure/enrichment lemma,
existing input/acceptance projections, generic per-row bound, 40-row budget
sum, and 975 decision bound are reused exactly as enumerated above. Final
passing receipts are `R33-claims-2`, `R33-reader-6`, and `R33-protocol-4`.
Their axioms are only `propext`, `Classical.choice`, `Quot.sound`; no swap or
scope memory event occurred. The peak RSS across all attempts is 4,195,104 kB.
No full manifest replay ran, as required for 2a.

Remaining: lead review of phase 2a, including the explicit prefix-parser
factorization adjustment; phase 2b and later adaptation of derived-message
acceptance/checks and compiler/experiment interfaces, prior-query/cached-answer
follow and first-hit charging, subsequent joins/top theorems, and the later
coherent release replay and source/artifact refinement. The new local verifier
continues to use the unchanged terminal arithmetic check in this stage. No
claim is made that an old top/probability theorem already applies to the new
causal experiment. Rust/source refinement and the release target remain open.

Next deliverable: the lead's 2a review; only after that, the authorized 2b
acceptance/check bridge and remaining causal interfaces. No 2b work was started.
No push or merge occurred. Model record, nothing about the Rust proved.

Status: target not yet established.

## Lead review of phase 2a (zk-11, 15 November 2026)

Accepted. I checked the statements against the ruling:
- the reader takes the stored proof and uses the decision's own parser (`parsePrefix33S` with the exact factorization `parseReachedS_factor`);
- it reads only the first 33 entries and is erasure- and enrichment-invariant;
- typed agreement holds with `input` and `typedRows`;
- the ignored-slot theorems hold at the level of the rowsR33 Program and the complete verifier, for the same stored proof;
- the fallback makes no prover call and rejects;
- the budgets are 136, 975 and 1111.
ProtocolR33 has no field carrying a fact. No sorry, axiom or raised limit appears. On the host, receipts R33-claims-2, R33-reader-6 and R33-protocol-4 have exit 0 and axioms [propext, Classical.choice, Quot.sound]; the peak was 4.17 GB.
Not established by 2a, and correctly not claimed:
- the new FinalPart and checks;
- the new experiment;
- follow and charge;
- the top theorems.
The verifier still uses the old dV_aspis; 2b replaces it.
Phase 2b is authorized: job 3 together with the remaining causal compiler, decision and experiment wrappers. Status: target not yet established.
