# Round 109 — STOP: all-seven advance receipt is not supplied before the cut

Status: target not yet established.

## Exact field and scope of STOP

The ONE deliverable is not established. The unavailable strict-prefix field is
`sb`, when interpreted as the exact selector-side premise of
`Round103.chain_overlap` (AspisRR103ChainInjection.lean:31):

```lean
∀ n, n < 7 → Read f.beforeLog (Fixed.advanceInput (chainState H b n))
```

Here b is the selected non-advance absorb. This requires the seven forward
advance addresses, including advances AFTER the current squeeze. It is stronger
than having the producing chain through the selected offset. Round108's review
says all these reads lie before the cut; the sampler's actual query order does
not supply that assertion. The required STOP is taken before introducing
Eligible' or assuming its accepted-candidate attachment.

This is an interface/chronology finding. No complete accepted-game
counterexample, false security obligation, or impossibility of a corrected
prefix-only selector is claimed. In particular a predicate testing whether all
seven reads are already in a supplied log can be prefix-only. What is missing
is a derivation that the accepted candidate satisfies that stronger predicate
at its earliest cut. The schedule does not generally supply future reads there.
No claim is made that the frame, non-advance flag, absorb read, or state at the
CURRENT offset is intrinsically unavailable.

## Source evidence

The unchanged model sampler reads, in order:

```
absorb b; squeeze(s0); advance(s0); squeeze(s1); advance(s1); ...
```

- AspisDigOperations.lean:18–23 defines pairs by asking squeeze BEFORE advance.
  Lines49–51 instantiate eight such pairs at row31, after its absorb.
  pairs_eq:56 and row_eq:72 connect this schedule to the unchanged sampler.
- Read-only W/x6/ported-src/R1QuerySampler.lean:20–26 independently defines
  QuerySampler.chain with the same squeeze-then-advance order.
- At the row's first squeeze, its sampler-local strict prefix contains the
  absorb but none of the seven following advances. At squeeze offset d, the
  local prefix supplies the advances with n < d, not all n < 7.
  Prior activity could supply additional reads, but that is additional evidence
  to prove, not a consequence of completing this sampler later.
- Round77.query_advance_read (AspisRR77QueryReceipts.lean:17) and
  QuerySamplerBridge.reads_pairs (host source:36) establish membership in the
  evaluated COMPLETE row log. Neither states strict-prefix membership.
- Round103.accepted_decoder_at uses recorded_prefix to recover
  BuildRecorded H pre ... (64+d) (AspisRR103Decoder.lean:50).
  query_state_build relates offset d to buildState at phase64+d
  (AspisRR77QueryReceipts.lean:42). This gives the producers up to d;
  it does not extend the pre-answer log to phase71 when d < 7.
- chain_overlap asks for all seven advances on BOTH sides (:30–31), even
  though its descent proof uses only the predecessors of the compared offsets.
  Promoting a full-log receipt to f.beforeLog would therefore be unjustified.

The cut has d : Fin8, and the existing earliest attachment imposes no d = 7
restriction. Moving the cut after the advances would also move it after earlier
squeeze answers, changing the conditioning interface; that is not performed.

All inspected source hashes, host read exit0, starting revision and initial
merge result are in RR-LEAN-ROUND109-INPUTS.json. No pinned emission was read
or used in this audit, so emitted-source hash checks are not applicable.
No Rust/emission/Aeneas/library, old definition, model event, key, or selector
was changed. The client pin remains aee17fea8c4c1a015fe04de70cef1a283be2519e.

## Validation and remaining work

Read /Users/dominic/ZK/AGENTS.md in full, including security sections1–8,
Round55's complete thirteen obligations, Round108's record, and Round108's
lead review in RR-LEAN-ROUND21.md. Initial fetch/merge exit0, already up to date
at 9046b933ce1bba737f87ca9b1f35cef70730fccc, before source inspection.
Branch aspis/rr-lean-20261116. X20 remains the environment of record.

No new Lean source, theorem, hypothesis, axiom or contract. No compile launched;
therefore there is no new target/command/exit/wall/RSS/swap/axioms receipt.
No HOLD bypass, retired overlay, full regression or host build occurred.
Prior Round107 exact-source X20 receipts are reused only as evidence of the
UNCHANGED residual, not unconditional coverage:
W/receipts/rr-r107-cut-roots-1 (exit0, wall2.21s, peak4435556KiB, swap0) and
W/receipts/rr-r107-chosen-residual-1 (exit0, wall2.27s, peak4438996KiB, swap0).
Their commands, revisions, source hashes, paths and axioms audits remain in
RR-LEAN-ROUND107-RECEIPTS.json. Both audits use only propext, Classical.choice
and Quot.sound. No new theorem-statement/hypothesis inventory is applicable.

Next concrete deliverable: prove a local overlap lemma needing only advances
n < i and n < j, retaining the same consistency/budget/noColl/frame premises
and the same absorb/offset equality conclusion. Then define Eligible' using
logged producers only THROUGH its chosen offset, prove the accepted earliest
attachment, and eliminate the mismatch with that lemma. This is a proposed
repair of an overstrong helper interface, not a silently weakened theorem or
a new retained assumption. The existing chain_overlap remains unchanged.
It is not implemented here because this brief explicitly requires STOP if a
required field cannot be supplied from the strict prefix.

Obligation4 remains DONE at its Round90 lead-accepted conditional authored
operational-model scope. Obligation9 remains OPEN; no unconditional coverage,
E_i inclusion or campaign sum is established. Out of scope: obligations10–13;
joins(2)/(3); the endpoint; Rust conformance.
Landing hygiene is recorded in RR-LEAN-ROUND109-LANDING.json; it is not proof
of the missing prefix receipt. Status: target not yet established.

Round109 landing review: review_landing.py HEAD origin/future-version exit0, wall0.191s, reviewed55c19d1e8a6, target56af2f2cfaf. Final fetch/merge exit0; merge has no source-tree change relative to its lane parent. No new Lean or compile; the authorized master append is the only non-additive change. No out-of-lane change, unsound construct, raised limit or co-author line. Subsequent changes are records only. Status: target not yet established.
