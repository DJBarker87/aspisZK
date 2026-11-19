Consumer: **Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse**.
**The terminal-arm target for every END adversary is NOT proved.**

This is a partial delivery. The whole-campaign class and round168 membership requested in (1), and the general terminal-arm substitution requested in (2), remain open. The round establishes a conditional-uniformity finding, a corrected unnormalized adaptive transport, a structural finite-frontier publication/cache law and its arbitrary-suffix window/seed estimate, and the collision-partition END instance on round168's existing adversary. No earlier Lean source, theorem, event or premise is changed.

All claims are MODEL results. Full theorem statements and source lines are in [RR-LEAN-ROUND171-STATEMENTS.md](RR-LEAN-ROUND171-STATEMENTS.md). This record distinguishes the finite-frontier class from the full END campaign; neither class membership nor an event-law attachment is inferred from a theorem name.

## Publication finding and corrected statement

`indexed_root_issued` and `campaign_root_issued` establish the actual parent read producing the first published root. `round168_leaf_ne_public_root` proves, on the original round168 campaign with its full existing Collision event excluded, that EVERY first-call leaf answer differs from that public root. This applies in particular to any of those leaves satisfying KnownLabel's complement. The proof uses actual logged reads, the leaf/parent frame-length separation, the existing first-read budget and round170's collision inclusion. It does not assume a new oracle law.

`oneLeaf_product` gives the exact unconditional independent product law for one actual salted leaf followed by a parent publication. `rootSlice_denominator` and `conditional_uniformity_counterexample` then calculate the normalized slice after the parent root is fixed and its equal-answer collision with the leaf is excluded: the denominator is positive, the conditional probability that the leaf equals the public root is zero, and the uniform probability is `1/2^256`. There is no suffix in this example. Thus literal normalized independent uniformity after collision exclusion is not the law to use. This calculation excludes the named leaf/parent collision pair; it is not advertised as a complete terminal-event counterexample or a calculation of the full campaign's conditional distribution.

`complement_mass`, `round168_clean_mass_positive` and `round168_clean_oracle_exists` additionally prove that the FULL Collision complement on the actual round168 campaign is nonempty and has positive mass, for every private tape, decoder, submission parameter and initial state. They use the existing collision target and its existing Q, whose collision epsilon is strictly below one. The actual root/leaf exclusion above is therefore not an empty-branch assertion. No positive acceptance off Collision is claimed.

The corrected form is an UNNORMALIZED equality or domination: retain the good-branch indicator while transporting to independent samples, then drop it only for a nonnegative score. Do not divide by the good branch's mass. This correction does not refute the intended unnormalized collision-partition terminal estimate; that estimate still needs the campaign attachment below.

## Adaptive transport and structural honest class

`renewalMean` explicitly draws an independent uniform answer at each node of a finite adaptive query tree. The address type need not be finite. `FreshLog` recursively tests freshness against the chronological table. `fresh_log_law` proves equality between the original lazy oracle and this renewal sum with the FreshLog indicator retained on BOTH sides, for every complete-log/output score. `fresh_log_domination` drops that indicator for nonnegative scores. `fresh_log_no_repeat` and `fresh_log_nodup` expose its structural content. `renewalMean_const` and `renewalMean_mono` are the algebraic helpers. `oneLeaf_off_collision_domination` instantiates the corrected inequality for the leaf/parent publication example.

This is finite-support adaptive transport, not a finite-table oracle replacement. It is not yet the full campaign transport: honest opening and semantic replays are legitimate repeated reads, and the campaign cannot simply be declared FreshLog. Those repeats must be preserved or factored through their logical cells before the fresh transport can be applied.

`PublicationFrontier` is a Prop about HONEST code only. Its two clauses are:

1. each parent input is exactly `nodeAddress` applied to a selected hidden left-child coordinate and an arbitrary right-child value;
2. every additional honest cache write contains a hidden-label window or a secret-decoder match.

It has no adversary, suffix, probability, entropy, event-mass or transport field. `parent_frontier_membership` proves membership of the displayed parent-encoder syntax with no extra writes. It does NOT prove membership of round168's complete campaign.

`publication_frontier_write_shape` derives the boundary classification for the union of all extra writes and the actual frontier log. `publication_frontier_stopped_law` proves the full joint law of published roots and EVERY stopped suffix observable, including cached answers, output and query order, on each injective honest-frontier branch. `publication_frontier_first_bad_law` proves the corresponding equality of first-bad probabilities without stopping the actual suffix. The root law is derived by pre-sampling; the retained-cache law is derived from the honest write grammar. Neither is a class field.

`publication_frontier_bound` keeps the injective-branch indicator, gives it zero mass on the excluded branch, and integrates the two independent hidden vectors. Its conclusion is

```text
first-bad submass <= W*B/2^256 + Q*S/2^256.
```

It holds for every suffix program, with a query cap Q and window cap W on the reference program. The reference program may depend arbitrarily on the published roots. The bound adds no alias or birthday term. `frontier_work_bound` substitutes `W = 64*(C_H + k*C_V)` and obtains `terminalEps B C_H k Q S`. The estimate is a frontier-boundary estimate, NOT yet an END TerminalArm estimate. In particular, B here indexes its explicit hidden vector; identifying it with the campaign's KnownLabel-eligible leaf count is still owed.

## Terminal epsilon and END instance

`terminalEps_formula` states the two terms exactly:

```text
terminalEps B C_H k Q S
  = 64*(C_H + k*C_V)*B/2^256 + Q*S/2^256.
```

`round168_charged_terminal` bounds round170's disjoint collision-free terminal charge on the existing round168 fixture by this epsilon with `B=524288`, `C_H=0`, `k=1`, `Q=1574126`, `S=2`. It reuses round168's single-probe terminal gate and its `1/2^256` bound. It is not derived from campaign blindness, and does not change that fixture's adversary into an arbitrary adversary.

`round168_END` applies **Round170.RR_end_collision_partition**, retaining the original consumer's proved structural premises. With only OutsideTarget left as an epsilon premise, it proves on that fixture:

```text
weakMass(erase T) <= mass(FreshKS)
  + 525402*C(264,22)/C(262144,22)
  + terminalEps 524288 0 1 1574126 2
  + 6*1574126^2/256^32 + eps_outside.
```

`round168_average_END` proves its honest-tape average under pointwise OutsideTarget with the same epsilon. Collision is charged once. No separate duplicate-leaf, noninjective-salt or honest-parent birthday term appears. This is the requested algebraic partition instance at the fixture's existing one-adversary scope; the general one-outside-epsilon theorem is not established.

## Hypotheses and scope audit

The finding's actual-campaign inequality takes only the existing Collision exclusion and a valid leaf index. The mini-publication calculations have no Prop hypotheses. Their salt and public-root parameters fix the displayed honest branch; they do not supply an independence assumption. The nonvacuity theorems add no hypotheses.

The fresh-log equality has no freshness hypothesis: its explicit indicator is part of both scores. Domination requires only nonnegativity of the score. The no-repeat helpers assume FreshLog solely to describe that data predicate; they are not used to assert freshness of the full campaign.

The frontier law requires PublicationFrontier's two honest-code clauses and injectivity of the FIXED honest frontier on the branch being evaluated. The integrated frontier bound puts that injectivity condition inside its score rather than assuming it globally. Its work bounds quantify over all reference-root vectors and all oracle evaluations. They are the named query/window budgets, not conditions on allowed submitted bytes or query values. Arbitrary hidden values, arbitrary root-dependent suffixes, and every cache answer remain quantified. There is no StoredRouting, ParsedLeafInventory, TerminalTransport, or new event-mass target premise.

The fixture END theorems retain all of round168's established provider, conditional law, opening-budget, honest-classification, first-read/hash/sampler budgets and FreshSaltInventory premises by theorem application. The only remaining hypothesis is OutsideTarget (pointwise for the averaged theorem). No implementation or emission contract is added.

## Exact stopping point

1. Normalized uniformity after collision exclusion is corrected explicitly; the source-dependent root/leaf exclusion and positive clean campaign mass compile.
2. A structural finite-frontier class, every-observable publication/cache law, and arbitrary-suffix window/seed bound compile. The full campaign is NOT proved to inhabit this class or a larger suitable class.
3. The outstanding join must preserve legitimate repeated queries, handle hidden salts and internal tree values, and identify every KnownLabel-eligible leaf coordinate through all calls and semantic writes. Round170's salt/child-window guard is not silently replaced by a leaf-only guard.
4. The general original-experiment domination of `chargedTerminal` by the independent frontier first-bad experiment is unproved. No proposition constraining an adversary's submissions or queries is substituted for it.
5. The collision-partition END theorem is instantiated with the two-term epsilon on round168's existing fixture, including the honest-tape average. Its every-adversary extension remains open.

Next deliverable: a full honest-DAG/cache representation with round168 membership, an eligibility-preserving pruning of opened coordinates, and the unnormalized END-to-reference join. Then apply the already compiled window/seed estimate and substitute it into RR_end_collision_partition for arbitrary adversaries.

Out of scope: OutsideTarget (11); FreshKS; the real program; any bit figure.
Status: target not yet established.

## Evidence

[RR-LEAN-ROUND171-RECEIPTS.json](RR-LEAN-ROUND171-RECEIPTS.json) records each changed-source attempt, its source revision and hash, resource measurements and axiom output. [RR-LEAN-ROUND171-LEAN-PATH.txt](RR-LEAN-ROUND171-LEAN-PATH.txt) gives the ordered X20 path. The 13 attempts comprise seven successes (including the changed audit) and six failed changed-source versions. Every final source has a clean focused receipt. The final combined audit rr-r171-audit-2 exits 0, wall 0:01.49, peak RSS 4467036 KiB, swap 0; it covers 26 declarations and uses only propext, Classical.choice and Quot.sound. The path-list sha256 is d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0.

All compilation used the X20 overlay and unchanged dependency objects by reference, one HOLD-gated scope at a time, with MemoryHigh 6 GiB, MemoryMax 8 GiB and MemorySwapMax 0. The maximum peak RSS was 6212340 KiB; swap was zero. Source changes precede every retry. The combined audit changed when the positive-clean-mass module was added; no unchanged compile or package-wide replay was repeated.

origin/future-version was current before the first compile. The later lead changes were merged at 9938a1b01d5; they add no change to the imported RR dependency sources. Free disk was checked before every commit, including that merge, and remained above 5 GiB. Only new round171 Lean files and records are added; the requested obligation-list append is the only existing lane document changed.

landing check exits 0
