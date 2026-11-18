# Round 116 — EarliestEligible and the per-index bound; count and sum OPEN

The permitted fallback is established at the conditional authored operational-model
boundary. The ONE full deliverable is **incomplete**: obligation 9 remains OPEN.
No campaign sum, epsilonCoverage attachment, instantiated client theorem or endpoint
is claimed. Client pin: `aee17fea8c4c1a015fe04de70cef1a283be2519e`.

Merged origin/future-version FIRST: fetch/merge exit0, fast-forward
`9cab30fb26d` to `e8b866b625f`. Read the complete root AGENTS.md/security1–8,
worktree instructions, Round55's thirteen obligations and the entire Round115
lead review in RR-LEAN-ROUND21.md:7638. Ten new Lean files; the authorized
Round116 master-record append is the sole authored existing-file change. No wallet/key,
Rust, emission, model, selector, decoder, old event or external library changed.

## Exact claims

Full line-numbered statements, definitions and proofs are in
[RR-LEAN-ROUND116-STATEMENTS.md](RR-LEAN-ROUND116-STATEMENTS.md).
The inferred type of the `event_disintegration` proof definition is also printed
in the final ProductBound receipt. These are model results, not source-to-model
refinements or proofs of the source/provider contracts at the client pin.

- `Determined log a i v` means the absorb answer and every advance through i
  are logged, witnessed by states with final value v. `EarliestEligible f s`
  is exactly Eligible' plus absence of every determined squeeze in its selected
  decoded chain. It uses the unchanged Round110 selector. No all-eight future
  state, oracle argument, current answer or Invocation.after enters the test.
  `prefix_checkable` evaluates it through an actual stopped prefixProgram.
  This is mathematical prefix-checkability, with the existing classical
  selectors/decidability; no executable complexity bound is claimed.
- `queried_determined` proves off the existing Coll that an earlier squeeze
  forces all its producers into that prefix, using the parsed-target arm
  already covered by Round79. `all_eight_fresh` therefore includes the
  undetermined-state case. No prediction/independence assumption is added.
- `at_most_one_per_chain` proves equality of actual chronological indices for
  two EarliestEligible cuts whose selected absorbs identify the same chain.
  `cut_order` supplies strict-prefix nesting and the earlier input's presence.
  This does NOT by itself establish that all verifier-eligible indices belong
  to one chain, or the full paid-plus-ONE-verifier count.
- `E_j` retains the exact cut, selector, selected owner inventory, origin gate
  and full ChainScannerEvent from Round115, replacing only Eligible' by
  EarliestEligible. `E_double_prime_subset` proves the old event supplies the
  new test: the full scanner receipt already certifies all-eight absence.
  `accepted_E_inclusion` has precisely Round115's accepted-game premises,
  with no candidate, selected-chain agreement or freshness assumption added.
  Thus the accepted earliest witness satisfies the new test at its same cut.
- `prefixOpened_cut` identifies the data-only prefix inventory with the actual
  Round73.opened. `selected_prefix_kernel` derives its frame and cached-absorb
  receipts from Eligible', rather than assuming them. A needed kernel extension
  `CachedScanner.cached_absorb_coverage` covers a selected absorb whose frame
  itself is squeeze: PrefixChain allows that malformed prefix. Only advance
  addresses are presampled; the already cached absorb remains fixed. The proof
  reuses Round102's linkage/distinctness, reservation, background integration
  and rawScanner_kernel argument. The original not-squeeze theorem is unchanged.
- `indexed_scanner_bound` lifts that kernel through the actual stopped query
  recursion, preserving every prefix's exact mass and exact inventory kernel.
  No large binomial coefficient or recurrence is reduced. `scanAt_iff` proves
  the Boolean observer recognizes exactly E_j for every H and j, including
  absent indices. `observed_event_mass` transports the actual event score on
  Round104.materialize T via the existing finite-support oracle law, not a new
  law premise. `event_disintegration` specializes Round104.trace_indexed_law
  to this SAME event score; the weighted induction proves its needed inequality.
- `per_index_inventory_bound` has **no hypotheses**: the actual chronological
  E_j mass is <= the prefix expectation of the gated sharp kernel
  `C(prefixOpened.card,22)/C(262144,22)`. It does not replace the experiment.
- `per_index_product` bounds that same mass by
  `E_prefix[1{selector succeeds AND EarliestEligible AND OriginGate}] * coverage K`.
  Its explicit envelope hypotheses are: (1) every actual returned private run
  obeys OpeningBudget, uniformly over H; (2) at this index, every selected owner's
  Round71.k is <= K, uniformly over H. The latter is the scalar selected-owner
  envelope precondition, **not proved here**, not a count hypothesis, not a new
  conditional/independence law, and not carried inside EarliestEligible or E_j.
  `operational_per_index_product` derives (1) from the existing
  SourceOpeningBudget on the exact VisitTrace.game/experiment; it retains (2)
  explicitly. There is no unconditional K=1 or fixed-K campaign claim. The
  unconditional inventory-weighted form above needs neither envelope hypothesis.

## Hypothesis audit

Parameters H/J, iv, Q, K, indices, trace, source programs, log, tables, frames,
selections and finite inventories are data. No proof-carrying structure/class
was introduced. Prefix and Selection are the existing data records.

Local deterministic helpers use only their stated receipts: log consistency,
containing-log/cut decomposition, total first-read budget, existing no-Coll,
logged start/advances or ChainReceipt, known prefix cached entries, and Eligible'
or EarliestEligible. These describe the branches being classified; they are
not added game preconditions. Determined equality uses consistency; the
prediction theorem additionally uses first-read budget and no-Coll. Local
all-eight and later-exclusion hypotheses are discharged in the accepted-event
and actual ordered-cut transports. Same-chain equality is the meaning of the
per-chain uniqueness statement, not an assumption of at-most-one.

Accepted inclusion retains: ChronologicalProviderFixed, ConditionalTableLawFixed,
SourceOpeningBudget, HonestRunsClassified, universal total-first-read Q,
RootSplit.ReusedAccept, exclusion of MissingLabelSHA2/Collision/
DuplicateHonestLeaf/Outside2/Reuse, hashCalls<=Q_H, and samplerReads=Q_S.
Their source/client attachments remain open at the same scope as Round115.
None was discharged or strengthened; no new accepted-game premise was added.

The fixed-envelope product's selected-owner k<=K precondition remains explicit.
The source envelope alone does not bound the number of saving calls. It would
be incorrect to claim this theorem supplies an unconditional fixed K, or to
silently insert a cap test into the counting gate. No such test is inserted.

## Validation

[RR-LEAN-ROUND116-RECEIPTS.json](RR-LEAN-ROUND116-RECEIPTS.json) contains every
attempt's exact source revision/SHA256, command, expanded LEAN_PATH, raw logs,
exit, wall time, peak RSS, swaps, admission, cgroup limits/events and timestamps.
[RR-LEAN-ROUND116-COLLECT.py](RR-LEAN-ROUND116-COLLECT.py) reads receipts only.
Two wrapper revision LABELS were transcribed incorrectly (`HEAD-66` for Inclusion
and `d787` for PrefixScanner attempt1); receipts are unmodified. The collector
records the actual source commits `57fd8f60562` and `34d19637dfa`, verifies their
exact git-show bytes against each logged SHA256, and preserves the original
command labels separately. All other labels name their source commits.

Every launch checked HOLD immediately before fv_slot, and the compile wrapper
checked it again. One scope at a time; cap8GiB, MemoryHigh6GiB, MemorySwapMax0.
LEAN_PATH is W/p0/rr/objs-x20 followed by the exact X20 environment-of-record
roots; base-path SHA256 remains f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2.
Sources were uploaded to .new and renamed; compiled objects were also replaced
by rename. Existing committed-source dependency objects were reused by reference.
Host lane footprint90M. No retired overlay or object-tree copy was used.

Final successful focused receipts (W=/home/dombarker/project-offloads/future-version-20261111):

| W/receipts/ | Target | Exit | Wall | Peak RSS KiB | Swaps |
| --- | --- | ---: | --- | ---: | ---: |
| rr-r116-earliest-2 | AspisRR116EarliestEligible | 0 | 0:02.23 | 4435676 | 0 |
| rr-r116-prediction-2 | AspisRR116Prediction | 0 | 0:02.40 | 4434704 | 0 |
| rr-r116-inclusion-1 | AspisRR116Inclusion | 0 | 0:02.53 | 4434656 | 0 |
| rr-r116-cached-1 | AspisRR116CachedScanner | 0 | 0:02.46 | 4437972 | 0 |
| rr-r116-prefix-2 | AspisRR116PrefixScanner | 0 | 0:02.49 | 4435464 | 0 |
| rr-r116-indexed-5 | AspisRR116IndexedScanner | 0 | 0:03.13 | 4439416 | 0 |
| rr-r116-observer-2 | AspisRR116IndexedEvent | 0 | 0:04.58 | 4437660 | 0 |
| rr-r116-product-6 | AspisRR116ProductBound | 0 | 0:02.39 | 4460048 | 0 |
| rr-r116-operational-1 | AspisRR116OperationalBound | 0 | 0:02.12 | 4451960 | 0 |
| rr-r116-unique-1 | AspisRR116ChainUniqueness | 0 | 0:02.79 | 4432276 | 0 |

All final top-theorem #print axioms outputs contain only propext,
Classical.choice and Quot.sound (some subsets). No emission external occurs.
Thirteen failed attempts are retained: prefix-evaluation rewriting, projection
of Before.2, implicit result type, bind namespace, Boolean score map, gate
normalization, metadata/option rewrites, decision-instance equality and the
redundant disintegration-wrapper type/syntax. They were corrected before retry.
No failed source is represented as accepted proof evidence; no successful
committed-source receipt contains sorryAx. No memory kill or raised cap occurred.

Smallest generic module first, then prediction, inclusion, cached-kernel,
prefix specialization, indexed lifting, observer equivalence, product and
operational bridge; uniqueness independently consumes the earliest module.
No unchanged regression or package/full manifest was repeated. No Rust, SBF,
Aeneas, dense arithmetic, emission replay or source-emission hash validation ran.
Only focused Lean checks and their axiom audits ran. Existing dependency evidence
was reused. The invalid exploratory review_landing.py --help invocation exited1
because the script treats its first argument as a revision; the actual landing
review uses HEAD origin/future-version and is recorded separately.

## Remaining work and scope

Stopping at the permitted per-index fallback. The pointwise Q_H+Q_S+1 count,
the weighted SUM, and epsilonCoverage attachment remain OPEN. The next task
must prove the verifier part of the prefix gate admits at most one index in
the actual operational experiment (per-chain uniqueness alone is insufficient),
combine it with the paid-origin counts, and sum the SAME event and gate masses.
A chosen fixed K still needs its stated uniform selected-owner saving-call cap.
No counterexample to the accepted game or false-obligation ruling is claimed.

Obligation4 remains DONE at its Round90 lead-accepted conditional authored
operational-model scope. Obligations10–13; joins(2)/(3); the endpoint; Rust
conformance are out of scope. Status: target not yet established.

## Theorem/source index

- `AspisRR116CachedScanner.lean:177` — `cached_absorb_coverage`; full statement and proof in STATEMENTS.
- `AspisRR116ChainUniqueness.lean:13` — `cut_order`; full statement and proof in STATEMENTS.
- `AspisRR116ChainUniqueness.lean:42` — `at_most_one_per_chain`; full statement and proof in STATEMENTS.
- `AspisRR116EarliestEligible.lean:38` — `prefix_checkable`; full statement and proof in STATEMENTS.
- `AspisRR116EarliestEligible.lean:53` — `determined_eq`; full statement and proof in STATEMENTS.
- `AspisRR116EarliestEligible.lean:61` — `current_determined`; full statement and proof in STATEMENTS.
- `AspisRR116EarliestEligible.lean:72` — `of_all_absent`; full statement and proof in STATEMENTS.
- `AspisRR116EarliestEligible.lean:85` — `later_excluded`; full statement and proof in STATEMENTS.
- `AspisRR116Inclusion.lean:29` — `prefixTable_cached`; full statement and proof in STATEMENTS.
- `AspisRR116Inclusion.lean:64` — `receipt_states`; full statement and proof in STATEMENTS.
- `AspisRR116Inclusion.lean:83` — `E_double_prime_subset`; full statement and proof in STATEMENTS.
- `AspisRR116Inclusion.lean:120` — `accepted_E_inclusion`; full statement and proof in STATEMENTS.
- `AspisRR116IndexedEvent.lean:23` — `scanAt_eval`; full statement and proof in STATEMENTS.
- `AspisRR116IndexedEvent.lean:57` — `scanAt_iff`; full statement and proof in STATEMENTS.
- `AspisRR116IndexedScanner.lean:56` — `indexed_scanner_bound`; full statement and proof in STATEMENTS.
- `AspisRR116IndexedScanner.lean:128` — `empty_indexed_scanner_bound`; full statement and proof in STATEMENTS.
- `AspisRR116OperationalBound.lean:17` — `operational_per_index_product`; full statement and proof in STATEMENTS.
- `AspisRR116OperationalBound.lean:38` — `per_index_inventory_bound`; full statement and proof in STATEMENTS.
- `AspisRR116Prediction.lean:22` — `queried_determined`; full statement and proof in STATEMENTS.
- `AspisRR116Prediction.lean:86` — `all_eight_fresh`; full statement and proof in STATEMENTS.
- `AspisRR116PrefixScanner.lean:19` — `prefixOpened_cut`; full statement and proof in STATEMENTS.
- `AspisRR116PrefixScanner.lean:26` — `selected_prefix_kernel`; full statement and proof in STATEMENTS.
- `AspisRR116ProductBound.lean:16` — `scanAt_agrees`; full statement and proof in STATEMENTS.
- `AspisRR116ProductBound.lean:38` — `observed_event_mass`; full statement and proof in STATEMENTS.
- `AspisRR116ProductBound.lean:83` — `per_index_product`; full statement and proof in STATEMENTS.

## Final merge and landing review

Final fetch/merge exit0 integrated origin/future-version
`64132ac0ee314793ac3d356a23db2ec4f013e349` in
`02ff590315038eb193fc79bbaaec6759e6d6ed07`. Incoming Lean files are new
MarkerOwner/State/EntryOwner helpers, outside the RR dependency closure; no
existing RR source or environment-of-record changed. Focused exact-source
receipts are therefore reused, with no unchanged replay.

review_landing.py HEAD origin/future-version exit0, wall0.634s, reviewed
02ff5903150, trial merged tree270a2bd86192. **10/10 exact-source clean X20**
compile entries, no successful committed-source sorryAx, unsound constructs,
raised limits, missing hashes, co-author lines or out-of-lane changes.
X21 is informational; no Pool-dependent credit. This is landing hygiene,
not a proof of the open count or sum. Subsequent edits are records only.

The trial diff has TWO modified records: the authorized RR-LEAN-20261116.md
append and a pre-existing lead note in RR-LEAN-ROUND21.md. The latter is the
sampler-counting-rulings status note authored as zk-11 in913ba6aa963 at
06:48:09UTC, whose parent is this run's9ad5864cd51. It was committed onto the
shared branch while this run was active, between this agent's commits; it
was NOT in the initial e8b866b625f merge. This agent never edited that file.
The final target lacks that concurrent lead note; it is preserved, not removed.
An earlier record wording attributed it to the initial merge; checking the
commit's parent disproved that attribution, and this record corrects it.
All newly authored proof files are additions. The JSON landing artifact
preserves the full output and its reviewed revisions.
