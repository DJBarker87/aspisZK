# Round 99 — per-cut raw law audit; obligation 9 remains open

Status: target not yet established.

Merged origin/future-version FIRST: fetch exit 0; fast-forward merge exit 0,
10b0b3f640a -> 51597c6591d. Branch aspis/rr-lean-20261116. Read complete
/Users/dominic/ZK/AGENTS.md, Round55's thirteen obligations and the full
Round98 lead review in RR-LEAN-ROUND21.md. Client pin remains
**aee17fea8c4c1a015fe04de70cef1a283be2519e**. No Rust, emitted Lean, historical
model, event or library is changed. New files only except the authorized
Round99 append to RR-LEAN-20261116.md. No key/wallet operation.

## Finding and exact scope

**STOP on the proposed per-cut raw-Q22 law. Obligation9 is NOT done.**
The implication “first (d=0) squeeze fresh, hence the whole raw Q22 choice is
uniform conditional on that cut's history” is false for the existing shared,
memoized oracle and unrestricted adversary query order. This is not a domain
mismatch in an emitted partial function. The schedule below is on the model's
ordinary oracle-program domain. The joint simulator law does not restrict
adversary query order or refresh previously queried answers.

There are two distinct issues. The literal “every paid cut is fresh” already
fails because Round75.paid intentionally retains repeated/cache occurrences.
The substantive issue survives restriction to Round98's FIRST d=0 definition:
advancing a duplex state does not require first squeezing it.

A finite chronological schedule at an already known row31 state s0 is:

1. Query advance(s0), receiving s1. Query advance(s1), receiving s2, and
   advance(s2), receiving s3; retain distinct states.
2. Query squeeze(s1), squeeze(s2), squeeze(s3), recording their answers.
3. Only now query squeeze(s0). This last input is fresh if it was not otherwise
   queried. All the preceding queries and their values are in its strict
   pre-answer history. They are paid adversary occurrences. They can be made
   after the unchanged root-bearing producing prefix and completed call
   inventory, without changing that prefix or inventory.

The actual Q22 state recurrence is s(i+1)=H(advance(si)); its first four
squeeze blocks therefore have exactly the above inputs. The future blocks
squeeze(s1..s3) are CACHED, even though squeeze(s0) is first-defined now.
The fresh first answer contributes eight independent masked 18-bit words,
NOT twenty-two fresh indices. This uses the actual eight-u32-word decoder,
not an alternative sampler. Subsequent reads preserve the table.

For a direct finite conditional-law counterexample, fix a set S of m indices,
22 <= m < 262144, in the pre-answer history. Consider histories whose three
cached blocks enumerate 22 distinct elements of S in their first 22 word
slots (the two remaining slots may repeat S). These histories have positive
probability: prescribe the low18 word bits, with the remaining word bits
available for distinct answers. They need no repeated state or cycle.
If all eight first-block words lie in S, the actual scanner succeeds by the
fourth block and its whole 22-element raw choice lies in S. Thus, conditional
on this history, the successful containment mass is at least

    (m/262144)^8 > (m/262144)^22.

No conditioning on success is used for this inequality; failure contributes
zero. This refutes the proposed pointwise product bound, not just exact
uniformity. Alternatively, when the first word of the second cached block
is y, every successful choice contains y: the first block has only eight
slots and cannot finish 22. Sets omitting y cannot have the asserted uniform
law. This last scanner implication and the legal first-cut query order are
proved symbolically in the new Lean module.

This is a conditional-law counterexample, **not** a counterexample to the
unconditional campaign bound or to an accepted end-to-end security theorem.
The prescribed histories themselves cost probability and paid queries.
A campaign proof may charge those earlier queries; it cannot replace that
argument by freshening the whole sampler at the d=0 cut. No actual accepted
Candidate satisfying all Round98 premises is constructed here. No theorem
about the mass of the SAME accepted coverage event is claimed. In particular
this record does not invalidate Round98's pointwise event inclusion.

## Kernel evidence and hypotheses

Full statements and line numbers: RR-LEAN-ROUND99-STATEMENTS.md. Every theorem
is an authored mathematical/model diagnostic, not source refinement.

- paid_cached (AspisRR99RawLawAudit.lean:22): the second occurrence of a
  two-query trace is in the unchanged paid list and its answer is already
  in its beforeLog. H/a are arbitrary data; no Prop hypotheses.
- cached_atom (:29): under t i = some a, the exact lazyMean of the equality
  atom at the next query is 1. The premise is the cache case being audited,
  not a premise for any coverage closure. Generic finite answer/input types.
- law_with_cached_paid (:38): ConditionalTableLawFixed has the existing
  abort simulator/code satisfier simultaneously with a cached paid cut.
  No Prop hypotheses. This diagnoses the universal-paid claim; it is not
  an accepted-candidate fixture or the strengthened honest joint fixture.
- prefetched_cut (:49): the actual paid list for advance(s), squeeze(t),
  squeeze(s) contains the last cut at index2, the second block's value is
  in beforeLog, and the last input is absent from beforeLog iff s != t.
  t is the RECEIVED advance answer, not a supplied independent state.
  No Prop hypotheses. No collision/cycle is required for this query order.
- scan_preserves (:77): given membership in the incoming accepted list,
  scanning retains it. This is the local scanner invariant being proved.
- scan_short (:89): if accepted.length+block.length <22 and
  draws+block.length <64, the scanner does not stop, grows by at most the
  block length and increments draws exactly. These are local arithmetic
  input conditions, instantiated from the eight-word length theorem.
- scanOut_preserves (:118): incoming word membership and a successful
  scanOut result imply final membership, for arbitrary bounded block count.
  These are local scanner data conditions, not statistical premises.
- prefetched_second_forces (:140): for the ACTUAL eight-block raw scanOut,
  words(18,b1)=y::tail and success imply y in the returned list, for EVERY
  first block b0. These two explicit data equalities describe the diagnostic
  branch. No fresh-tail, probability, opened-set or target claim is assumed.

The scanner results do not themselves formalize the entire positive-mass
prefetch experiment or its numerical conditional mass. The conditional-mass
counterexample above is a mathematical schedule argument, using the actual
word extraction and memoized interpreter; its formal components and their
limits are stated separately. No successful axioms audit of an epsilon bound
or of a full accepted counterexample is reported.

Readonly source excerpts and SHA256s are retained in
RR-LEAN-ROUND99-RECEIPTS.json: R1QuerySampler.state/chain,
R1QuerySamplerBridge.sampler/output, SamplerWords.words/words_length,
Q22WordScan.scan/finish, R0C.V3.Q22.scanOut, MemoizedProgramLaw.lazyMean.
The existing R0C.QuerySource.successful_subset_exact/le theorem is explicitly
about independentMean: its exact successful-event law has the successMass
factor. It is not a law refreshing cached future blocks under lazyMean.
No internet/Rust/source-refinement claim is required for this model finding.

## Round98 inclusion, cap, and constants

The exact event inclusion retained is AspisRR.Round98.obligation8
(AspisRR98Obligation8.lean:21). On the SAME p/q/kind/k/v and off the SAME
five exclusions, it outputs the first d=0 cut, selected instance, paid/final
index, family<=Q_H+Q_S+1, prior legality and

    rawChoice q ⊆ Round73.opened f (s.2.1,kind).

It is imported unchanged. SourceOpeningBudget and Round73.opened_cap /
Round92 supply m<=264*k; they supply no raw challenge law. These premises,
the strengthened honest-code requirements and all source-conformance items
remain as in Round98/Round92. Obligation4 remains DONE (Round90 lead accepted).
No inclusion event, adversary domain, Q_S accounting or model is redefined to
make a kernel apply. **There is no probability attachment to this inclusion.**

The requested power expression, if a valid campaign argument establishes it,
is exactly (k,Q_S symbolic):

    (Q_H + Q_S + 1) * (264*k/262144)^22
      = (Q_H + Q_S + 1) * (33*k/32768)^22.

At wallet-conformant k=1, its factor is exactly
33^22/2^330 = 1.1679065878916687e-66, approximately 2^-219.023329374114.
Q_S is EXPLICIT and has not been absorbed into Q_H. This is arithmetic for
a proposed bound, not proved epsilonCoverage. For comparison the old Round44
kernel factor C(264,22)/C(262144,22) is 4.753634299697613e-67, approximately
2^-220.3201514374094. It assumes the uniform-subset kernel; that assumption is
not supplied at this cut. All exact rational values, including the schedule's
(m=264) lower factor (264/262144)^8, are in RR-LEAN-ROUND99-CONSTANTS.json.
Python integer arithmetic evaluated these small constants outside Lean.
No large numeral, binomial or recurrence was kernel-reduced.

## Validation and receipts

RR-LEAN-ROUND99-RECEIPTS.json contains every raw capped attempt, exact
source_revision/source_sha256, target, command, expanded LEAN_PATH, exit,
wall, peak RSS, swaps, axioms, admission, cgroup limits and memory events.

| Attempt W/receipts/ | Source revision | Exit | Wall | Peak RSS KiB | Swap |
|---|---|---:|---:|---:|---:|
| rr-r99-raw-audit-1 | 89502e623d0 | 1 | 2.71s | 4429576 | 0 |
| rr-r99-raw-audit-2 | 6bfbc7b37a6 | 1 | 4.93s | 4429256 | 0 |
| rr-r99-raw-audit-3 | 5d56d43eb21 | 0 | 4.88s | 4437380 | 0 |
| rr-r99-raw-audit-4 | eb38dabb816 | 1 | 4.86s | 4430192 | 0 |
| rr-r99-raw-audit-5 | 22380b3376b | 0 | 4.98s | 4438600 | 0 |

Final attempt5 compiles the exact final source; all EIGHT audits print only
[propext, Classical.choice, Quot.sound]. No external axiom, new axiom,
admission or prohibited reducer. Earlier failed attempts are diagnostics,
not successful evidence; attempt3 is superseded after adding prefetched_cut.
Failures were namespace, reserved-name, dependent-rewrite and equality
elaboration issues; none was a memory failure. No limits were raised.

Each launch checked HOLD immediately before FV_CAP_G=8/fv_slot.sh, and the
wrapper checked again. Every compile used lean -j1 -M7000 -DElab.async=false,
MemoryHigh6GiB/MemoryMax8GiB/MemorySwapMax0, one lane scope at a time.
Exact example: FV_CAP_G=8 bash W/fv_slot.sh rr-r99-raw-audit-5 180 bash
W/p0/rr/rr50-compile.sh AspisRR99RawLawAudit 22380b3376b.
X20 overlay rr/objs-x20 followed by the rebuild-x20 path of record; base path
SHA256 f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2.
Existing Round98 and ported dependency objects were reused by reference;
no retired overlay, object-tree copy, cold build, package/manifest replay,
Rust gate, Aeneas/SBF/runtime gate or unchanged full regression.

Next concrete deliverable: a causal first-hit/campaign treatment of the whole
Q22 squeeze/advance chain that charges prepared reads before conditioning,
then attachment to the SAME Round98 event inclusion. Audit the existing
UnifiedQueryDensity/UnifiedCausalBound interfaces for this use. Do not add a
fresh-tail/independence assumption or silently change the candidate cut.
Obligations10–13, joins(2)/(3), and the endpoint remain out of scope.
Status: target not yet established.
