# R33 phase 2a — reader interface blocker

Status: target not yet established.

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
