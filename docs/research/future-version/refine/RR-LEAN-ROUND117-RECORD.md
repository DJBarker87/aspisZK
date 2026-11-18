# Round 117 — exact expectation sum; requested numerical deliverable incomplete

Status: target not yet established. **Obligation 9 remains OPEN.** The ONE
requested deliverable requires both the operational pointwise count with a
ONE verifier contribution and the numerical accepted-event sum. Neither is
claimed here. The compiled result retains the exact selecting-cut expectation.
This is an intermediate result, not an authorized replacement of the target.

Initial fetch/merge exit0, fast-forward b53b36066b6 to fbeebec0517, before
source changes or compilation. Read root AGENTS.md/security1–8, worktree
AGENTS.md, Round55's thirteen obligations, Round116 record and complete
Round116 lead review in RR-LEAN-ROUND21.md. Client pin remains
**aee17fea8c4c1a015fe04de70cef1a283be2519e**. The current on-chain Pool pin
noted in ASPIS-PIN-RECORD is not used or claimed by this model-only work.
Three new Lean files. The expressly requested master append is the only
authored existing-file change. Rust, emitted Lean, library, model definitions,
selector, EarliestEligible and Round116's event/gate are unchanged.

## Exact results and scope

Full line-numbered definitions, statements and proofs are in
RR-LEAN-ROUND117-STATEMENTS.md. Successful compiler stdout in
RR-LEAN-ROUND117-RECEIPTS.json prints the two public sum statements in full
(with proof bodies suppressed), their hypotheses and axiom sets.

1. **AspisRR117Count.lean:26, origin_accounting.** For every chronological
   cut list xs, gateCount xs is at most the total adversary-origin occurrence
   count plus total sampler-origin occurrence count plus verifierCount xs.
   Simulator-origin cuts cannot satisfy Round116.Gate. This is accounting,
   not a verifier-chain assertion.
2. **AspisRR117Count.lean:44, operational_paid_accounting.** In the existing
   operational experiment, hashCalls≤Q_H and samplerReads=Q_S imply exactly
   `gateCount(cuts H T [] []) ≤ Q_H + Q_S + verifierCount(cuts H T [] [])`.
   gateCount counts the actual prefix-selected EarliestEligible AND origin
   gate, with cached/repeated asks retained as chronological occurrences.
   The verifier contribution has NOT been replaced by 1.
3. **AspisRR117Sum.lean:26, length_le_horizon.** A deterministic finite
   query horizon derived from the finite-branching trace bounds its actual
   chronological cut length under every oracle. It is not a work or Q budget.
   The finite-state maximum is symbolic; le_univ_sup is first proved over
   an arbitrary finite type. The state universe is never enumerated.
4. **AspisRR117Sum.lean:60, cuts_agree.** Agreement on actual reads preserves
   the entire chronological cut ledger, including origins, strict prefixes
   and invocation suffix data. This uses the existing run-agreement theorem.
5. **AspisRR117Sum.lean:85, gate_mass.** The mass of Round116's original
   stopped prefix gate equals the same gate's mass on materialize with the
   replay oracle. No completed-run condition is added to the prefix gate.
6. **AspisRR117Sum.lean:124, chronological_sum.** Under the existing per-call
   OpeningBudget and explicit uniform selected-owner k≤K envelope:

   `Pr[∃ j, Round116.E_j] ≤ E[gateCount(cuts replayOracle T [] [])] * coverage K`.

   The union is over ALL natural chronological indices. A deterministic finite
   horizon justifies the finite sum; it does not truncate the event. The proof
   sums Round116.per_index_product, transports each stopped gate by gate_mass,
   and proves the exact finite indicator sum equals gateCount. There is no
   pointwise-count or independence hypothesis.
7. **AspisRR117AcceptedSum.lean:26, accepted_residual_sum.** On the SAME
   materialized operational observation:

   `Pr[accepted reused ∧ ¬MissingLabelSHA2 ∧ ¬Collision ∧
       ¬DuplicateHonestLeaf ∧ ¬Outside2 ∧ ¬Reuse]`
   `≤ E[gateCount(cuts replayOracle T [] [])] * C(264*K,22)/C(262144,22)`.

   acceptedResidual at :16 is exactly that conjunction; no budget or gate
   has been inserted into the event. Outside2 and Reuse retain their original
   existential OutsideAt2/ReuseAt meanings. Round116's inclusion is applied
   using replay agreement. Its numeric Q_H/Q_S arguments can be instantiated
   by the actual totals because inclusion itself needs no uniform work cap.
   OpeningBudget is DERIVED from SourceOpeningBudget. No k=1 specialization
   or numerical reduction is made.

These are conditional authored operational-MODEL results. None is emitted
refinement, client conformance, a joined component, or the endpoint.

## Hypothesis audit

- origin_accounting: no Prop premises; xs is data.
- operational_paid_accounting: sample/code/nc/pc/adv/D/H/Q_H/Q_S are execution
  data; hashCalls≤Q_H and exact samplerReads=Q_S are the brief's accounting
  preconditions. Neither contains a selecting-cut or verifier-count bound.
- length_le_horizon: no Prop premises, H/T are data.
- cuts_agree: agreement of J with H's actual logged answers; a local replay
  premise, discharged by oracleOf_eq in gate_mass/accepted_residual_sum.
- gate_mass: no Prop premises, T/j are data.
- chronological_sum: per-run OpeningBudget, inherited from Round116's
  per-index theorem, and the explicitly requested uniform selected-owner
  Round71.k≤K at every selected cut. No target-count hypothesis.
- accepted_residual_sum: existing ChronologicalProviderFixed,
  ConditionalTableLawFixed, SourceOpeningBudget; classification of the actual
  honest runs under every oracle; the existing universal TOTAL-first-read
  budget Q; and the explicitly requested selected-owner k≤K. These are the
  prior operational premises, made universal where a mass claim requires
  the per-run inclusion under every oracle. Classification is NOT discharged
  at the client pin. sample/runs/code/seeds/adversary/decoder/coins/x0/iv and
  n/c/Q/K are data. x0 is retained from the existing accepted inclusion.
- No new trust contract, external axiom, independence law, uniform challenge
  law, count bound, one-chain field, or fact-carrying structure is added.

## Missing requested implication

Round116.at_most_one_per_chain requires equality of the TWO prefix-selected
absorbs. This round does not prove that equality for all actual verifier-origin
EarliestEligible cuts. One submission is an operational fact, but the origin
.verifier covers its other transcript and terminal reads as well. A bridge
must classify eligible reads among those actual reads and connect their
prefix-selected chains to the submission's Q22 chain. The needed universal
operational `verifierCount ≤ 1` has NOT been proved here. No full-game
counterexample, false-obligation ruling or impossibility claim is made.

Therefore the expectation on the right-hand side above has NOT been bounded
by Q_H+Q_S+1, and the requested full numerical inequality is NOT a theorem
in these files. This limitation is not hidden as a new assumption. Next
concrete deliverable remains that operational verifier bridge and pointwise
count, followed by replacing this exact expectation in the compiled sum.

## Validation and receipts

All twelve attempts, including failed elaborations, are preserved in
RR-LEAN-ROUND117-RECEIPTS.json. The collector reads receipts only, and verifies
SHA256 against the exact committed source revision. count-2's wrapper label
`438-verify-hash` was erroneous; the collector maps it to source revision
911ccfe0c66 and verifies the source hash. It is a FAILED attempt and supplies
no validation credit. All other labels match source revisions (short or full).

| Final receipt under W/receipts | Target | Exit | Wall | Peak RSS KiB | Swaps |
|---|---|---:|---:|---:|---:|
| rr-r117-count-3 | AspisRR117Count | 0 | 2.48s | 4456288 | 0 |
| rr-r117-sum-6 | AspisRR117Sum | 0 | 4.56s | 4457472 | 0 |
| rr-r117-accepted-3 | AspisRR117AcceptedSum | 0 | 3.05s | 4450156 | 0 |

Exact commands, revisions/hashes, expanded LEAN_PATH, admission records,
cgroup limits/events, stdout, stderr and time logs are in the JSON. Each
command is `FV_CAP_G=8 bash W/fv_slot.sh <attempt> 180 bash
W/p0/rr/rr50-compile.sh <target> <revision>`; the wrapper invokes
Lean4.36.0-rc2 `-j1 -M7000 -DElab.async=false`, writes a new object and renames
it. HOLD absent before every launch, checked again by wrapper. One lane scope
at a time, MemoryHigh6GiB/MemoryMax8GiB/MemorySwapMax0. Host admission records
aggregate reservations; no high/max/oom/oom_kill event in the final receipts.

Fresh X20 lane overlay objs-x20 first, followed by the exact rebuild-x20 path
of record, base-path hash f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2.
Round116 and earlier dependencies reused by reference. No retired overlay,
object-tree copy, cold build, package/manifest replay, unchanged regression,
Rust, Aeneas, SBF or runtime suite. No emission directly consumed; no new
emission-hash verification or pinned-source attachment claimed.

Every final public theorem's #print axioms is exactly
`[propext, Classical.choice, Quot.sound]`. No emitted external axiom appears.
Failed-attempt sorryAx diagnostics are retained as failures; no final source
contains an admission or unapproved reducer. No raised limits. Initial finite-
universe inference errors were replaced by a symbolic generic finite-type
lemma, not by an increased recursion or heartbeat limit.

Obligation4 remains DONE at its Round90 lead-accepted conditional authored
operational-model scope. Obligation9 OPEN. Out of scope: obligations10–13;
joins(2)/(3); the endpoint; Rust conformance.
Status: target not yet established.

Final fetch/merge exit0 integrated origin/future-version f2cc2bd5a3676089e6de9a3be62af5951ecacfa4 in
39fffe0a22ce3bf5f1d5097477fe985bfffe9ef7. Incoming StateRaw sources and devnet records do not
change the RR dependency closure or X20 environment. Exact-source focused
evidence is reused; no unchanged recompilation. Landing review follows.


Round117 landing review: review_landing.py HEAD origin/future-version exit0,
tool wall0.423s, reviewed2a92751b45c againstf2cc2bd5a36, trial merged
treec38b1d09e76d. **3/3 exact-source clean X20** entries; no successful
committed-source sorryAx, unsound constructs, raised limits, missing hashes,
co-author lines or out-of-lane changes. Only the authorized master append
is non-additive. Full observed output: RR-LEAN-ROUND117-LANDING.json.
Final merge integratedf2cc2bd5a36; incoming StateRaw/devnet records do not
change the RR dependency closure or X20 environment. Focused evidence reused;
subsequent changes are records only. This review validates landing hygiene,
not the missing verifier count or requested numerical inequality. Obligation4
DONE at accepted scope; obligation9 OPEN. Status: target not yet established.
