# RR-LEAN Round 137 — generic joint vector transport and adaptive guessing

The generic joint vector transport and adaptive guessing theorem are proved
in the positive-denominator range **W < |A|**. The literal unrestricted
formula is false: zero_denominator_counterexample proves the singleton
alphabet, B=W=1 case has hit probability 1 and proposed upper bound 0.
No unrestricted claim is made or silently weakened. This necessary budget
range was not explicit in the brief and is now explicit in every relevant
statement and this record. It is a parameter restriction, not an entropy,
coverage or probability-bound assumption. The unrestricted item is stopped
on that diagnostic; the other requested generic results are completed.

Read /Users/dominic/ZK/AGENTS.md completely, security sections 1–8, Round55's
thirteen obligations, and the Round136 step-back in RR-LEAN-ROUND21.md.
Initial fetch/merge fast-forwarded 6f8d53f13e4 to origin/future-version
70b5e81f039. Client pin remains aee17fea8c4c1a015fe04de70cef1a283be2519e
(commit object checked); ASPIS-PIN-RECORD.md read. This is mathematical/model
work, with no on-chain emission, X21/Pool, Rust/client-conformance or endpoint
claim. New files only, except the expressly authorized master-record append.
No existing Lean definition, event, model, Rust or emission is modified.

## Exact experiment and proof

The hidden carrier is Fin B → V. VectorHiddenHistoryTransport instantiates
Round128's generic HiddenHistoryTransport ONCE with that entire carrier.
Both full tables and both programs vary with the whole vector. Control and
FreshCoverage quantify over pairs of whole vectors. There is no sequence of
label-by-label transports, no assertion that stopping makes coverage true,
and no new conclusion-carrying interface. Every baseline populated entry is
retained in every initial table; FreshCoverage allows cached reads only with
the same address/answer. Both sides of every changed read must be fresh.
Output O is the complete public view selected by the caller; the private
interpreter log is erased as in Round128. The caller must include all public
observations in O; generic transport does not prove that source attachment.

The theorem holds for EVERY rational test O → (Fin B → V) → ℚ.
vector_uniform_product proves that uniform sampling of the finite function
carrier equals B independent uniform coordinate means, explicitly including
B=0. Therefore its conclusion is exactly (view, vector) = view-law × uniform^B,
under the stated syntactic/control/full-cache/baseline conditions. The
baseline premise is a retained-entry precondition; the probability equality
already follows from coverage and the Round128 coupling, so its proof does
not need to use that redundant premise separately. Round128 similarly
includes the control certificate separately from its stronger coverage proof.

The guesser choose : O → List A → Option A sees an arbitrary independent
view and its complete prior miss history. The view can include all its coins
and an independent feedback tape. Some q spends ONE window guess; duplicates
count; None terminates. All-miss history is defined recursively. The actual
hits execution stops consulting choices once a hit occurs and uses the SAME
hidden vector throughout. Choices need not be fixed in advance of the view.
Until the first hit all hit/miss feedback is false, so this all-miss branch
represents the adaptive choices relevant to the first-hit event. No hidden
value is an argument of choose, and no extra secret-dependent signal is
permitted before hit. This is the brief's independent-view experiment, not a
proof that any protocol supplies such an experiment.

Let S_j be the alphabet minus distinct guesses in the all-miss history.
misses_iff identifies the actual survivor event with every coordinate in S_j.
mean_membership and survival_law compute its exact original-experiment mass
s_j = (|S_j|/|A|)^B. available_budget proves |S_j| ≥ |A|−j, without assuming
distinct guesses. first_hit_law proves that the original probability of
surviving j guesses and first hitting at the next is exactly s_j−s_(j+1).
The symbolic power_loss lemma yields
  s_j−s_(j+1) ≤ s_j · B/(|A|−j).
conditional_first_hit divides by positive survival mass and proves the
requested conditional hit bound. survival_weighted_induction then retains
s_j at each step, bounds it by 1, and accumulates through at most W guesses:
  Pr[hit] = 1−s_W ≤ W·B/(|A|−W), W<|A|.
The proof is induction over guesses, not an assumed conditional probability
bound or a union-bound premise. No concrete large numeral is normalized.

adaptive_guessing_view averages this pointwise result under ANY finite
nonnegative normalized rational view law, independently of the uniform
vector. transported_adaptive_guessing composes the actual joint transport
identity, commutation of finite means with lazy evaluation, and the guessing
bound. Its program/table family can depend on the entire hidden vector;
all joint transport premises remain explicit. adaptive_guessing_256 gives
the displayed W·B/(2^256−W) bound for an arbitrary alphabet of that size.
No RR-specific type or event occurs in the new statements.

Round136's diagnostic is the reason for the denominator: for one uniform
hidden value and two distinct fixed guesses a,b, reaching the second guess
means v≠a. Its conditional hit probability is 1/(|A|−1), greater than 1/|A|.
That diagnostic and its actual 256-bit instance are reused, not recompiled.
This round preserves survivor weights instead of claiming the surviving
prefix retains the original uniform law. Joint-vector transport does not
itself repair a done/ask coverage mismatch in a concrete stopped program.

## Complete statements, locations, and all hypotheses

RR-LEAN-ROUND137-STATEMENTS.md preserves every definition and FULL theorem
statement with exact source line numbers. The table lists their premises
and meanings. Every entry is a mathematical/model theorem, including the
composition; none is a source-helper refinement or source-to-model theorem.
All conclusions are limited to the explicitly defined generic experiment.

Common carrier assumptions: finite A/V gives the uniform finite mean;
Nonempty gives a normalized law; DecidableEq gives table updates, finite
sets and equality guesses. These are carrier infrastructure, not security
claims. I and O otherwise arbitrary. All functions, vectors, tables, tests,
B/W/j and guesses are universally quantified data, not probability premises.

| File (AspisGeneric prefix) and line | Theorem | Every logical premise and exact meaning |
| --- | --- | --- |
| VectorTransport:11 | mean_vector_succ | Finite V only; splits one uniform function coordinate from its tail. |
| VectorTransport:26 | vector_uniform_product | Finite V only; productMean equals the function-carrier uniform mean. |
| VectorTransport:41 | VectorHiddenHistoryTransport | Finite oracle answers A, finite nonempty hidden V, decidable I. Baseline retained in all full tables; vector-pair ControlOblivious and FreshCoverage, exactly the brief's control/freshness/coverage/baseline conditions. Conclusion: every rational joint test equals view-law × uniform^B. No premise is proved for a protocol. |
| AdaptiveGuessing:35 | misses_iff | Common finite/nonempty/equality carrier infrastructure; no logical premise. Actual hit-free event iff all vector coordinates remain available. |
| AdaptiveGuessing:45 | mean_membership | No logical premise; exact mass of a product membership event. |
| AdaptiveGuessing:67 | survival_law | No logical premise; exact original product-experiment survivor mass. |
| AdaptiveGuessing:73 | erase_step (private) | No logical premise; next available set is unchanged or erases the next guess. |
| AdaptiveGuessing:79 | available_budget | No logical premise; at most j distinct values removed in j positions. |
| AdaptiveGuessing:93 | power_loss | 0≤y, y≤x, x−y≤x*d are the elementary numeric conditions for this helper inequality; all are discharged from exact cardinalities in weighted_step. No carrier/probability hypothesis. |
| AdaptiveGuessing:110 | weighted_step | j<card A is the positive denominator range; weighted first-hit bound from the proved survival/cardinality facts. |
| AdaptiveGuessing:159 | conditional_step | j<card A and positive s_j to define conditioning on a nonnull event; these are range/conditioning preconditions, not a uniformity or hit-bound premise. |
| AdaptiveGuessing:169 | survival_weighted_induction | W<card A and j≤W; induction bounds cumulative hit mass, retaining survival weights in the step. |
| AdaptiveGuessing:205 | adaptive_guessing | W<card A, the necessary positive-denominator range; probability under the explicit product-uniform vector is bounded. |
| GuessingView:12 | mean_bound (private) | A pointwise numeric f(t)≤c, discharged by proved guessing/recursive bounds at all uses; finite nonempty T. Elementary averaging helper. |
| GuessingView:24 | adaptive_guessing_view | Finite O, nonnegative weights summing to 1 are exactly a finite view law; W<card A. Independence is BUILT INTO the product experiment, not assumed as the desired conclusion. |
| GuessingView:39 | first_hit_law | No logical premise; actual first-hit-and-survival mass equals s_j−s_(j+1). |
| GuessingView:58 | conditional_first_hit | j<card A and positive s_j; actual conditional first-hit mass≤B/(card A−j). |
| GuessingView:68 | mean_public_comm (private) | Finite T/A and decidable I only; no logical premise. Swaps hidden test mean with a fixed public program. |
| GuessingView:83 | lazy_public_bound (private) | Pointwise score(o)≤c, discharged by adaptive_guessing in the composition; finite nonempty A and decidable I. Elementary interpreter bound. |
| GuessingView:99 | transported_adaptive_guessing | The SAME vector baseline/control/coverage premises, nonempty oracle answers for normalized interpreter averaging, hidden equality, and W<card V; no probability-bound or posterior-law premise. |
| GuessingView:122 | adaptive_guessing_256 | card A=2^256 is the generic alphabet-size instance; W<2^256 is the necessary range. No protocol carrier. |
| GuessingView:132 | zero_denominator_counterexample | No logical premise. Singleton alphabet, B=W=1 disproves the formula without a range restriction. |

No structure/class/contract is introduced carrying a desired conclusion.
No uniformity, guessed-hit bound, source attachment, or actual-game coverage
fact is assumed beyond the brief's explicit joint transport conditions.
The positive-denominator budget range is separately disclosed above because
it is mathematically necessary and was not explicit in the brief.

## Validation and receipts

RR-LEAN-ROUND137-RECEIPTS.json retains ALL seven attempts, including failed
elaborations. Each has exact target/command, source SHA256, matching committed
source revision, expanded X20 LEAN_PATH, exit status, GNU time wall/peak RSS/
swaps, cgroup limits/memory events, admission reservation and stdout with
#print axioms. RR-LEAN-ROUND137-COLLECT.py reads receipts only, matches source
hashes to committed blobs, and writes the statement listing; it launches no
compiler. Source revisions in every raw receipt already match the blobs.

| Attempt | Exact source revision | Exit | Wall mm:ss | Peak RSS KiB | Swaps |
| --- | --- | ---: | ---: | ---: | ---: |
| rr-r137-guess-1 | 16adf12360a6 | 1 | 0:02.45 | 1877236 | 0 |
| rr-r137-guess-2 | d4972de94bdb | 1 | 0:02.94 | 1904524 | 0 |
| rr-r137-guess-3 | ce845d6ed8a2 | 0 | 0:02.61 | 1916436 | 0 |
| rr-r137-vector-1 | 16adf12360a6 | 0 | 0:01.19 | 1867960 | 0 |
| rr-r137-view-1 | 594f493dafa8 | 1 | 0:01.43 | 1880756 | 0 |
| rr-r137-view-2 | c00a960fe66f | 0 | 0:01.63 | 1891240 | 0 |
| rr-r137-view-3 | f17e5d775de0 | 0 | 0:01.63 | 1891628 | 0 |

Final exact-source targets and hashes:

- AspisGenericVectorTransport.lean: `a8a00a8bb80bf3f7e2e0aa4a89a9d7cbf31dba0ab05e9cb6cad763dd6734a052`.

- AspisGenericAdaptiveGuessing.lean: `b57ebd0225b504419d18821eff3bb0ab19016021c708219e04baad8df0711393`.

- AspisGenericGuessingView.lean: `2975eb00d4e69c34dbff28a376a00bed652c725f66efade542571c24908aac87`.

Final successes: vector-1, guess-3, view-3. All EIGHTEEN public theorem axiom
audits across the three final modules are exactly
[propext, Classical.choice, Quot.sound]. Private helpers are transitively
covered by those audits. No emitted external axiom. Failed attempts retain
elaborator-generated sorryAx diagnostics as failure evidence, never as proof
validation. Failures concerned parsing, missing imports, Boolean case proofs,
rewrite inference and symbolic arithmetic. No memory failure, raised cap or
large reduction. view-2 was rerun only after adding the boundary diagnostic;
no unchanged final regression or dependency replay was repeated.

Every compile checked HOLD immediately before launch; rr50-compile.sh checks
it again. No HOLD encountered. Each ran singly for this lane through:
FV_CAP_G=8 bash W/fv_slot.sh ATTEMPT 120 bash W/p0/rr/rr50-compile.sh MODULE REV.
W=/home/dombarker/project-offloads/future-version-20261111.
Compiler lean -j1 -M7000 -DElab.async=false, Lean4.36.0-rc2.
MemoryHigh6442450944, MemoryMax8589934592, MemorySwapMax0. Admission receipts
record aggregate host reservations; no lane overlap. LEAN_PATH starts at
W/p0/rr/objs-x20 followed by the exact contents of
W/p0/rebuild-x20/final/lean_path_verifier_bind.txt. Only committed source bytes
were compiled. Existing X20 objects were reused by reference; no retired
objs path, tree copy, package-wide build, frozen-manifest replay, Rust,
Aeneas, SBF or unrelated runtime gate. No emission was imported, so raw
emission hashes were not rechecked. No wallets or keys were touched.

Obligation4 remains DONE at Round90's lead-accepted conditional authored
operational-model scope. Obligations11–13, joins, the endpoint and Rust/client
conformance are explicitly out of scope. Obligation12 gets NO closure credit
from a generic theorem. Its actual B-slot inventory, jointly oblivious public
view/full-history construction, cache-loss routing, total window budget,
real-game mass and epsilon12 attachment remain open. Next deliverable is
that concrete instantiation, including W_total<2^256. The literal formula
outside the positive-denominator range is false as recorded above.
Status: target not yet established.


Round137 landing review: review_landing.py HEAD origin/future-version exit0,
wall0.652s; reviewed628e0a3e825 againstdc85553c353.
Receipt: RR-LEAN-ROUND137-LANDING.json. Reports3/3 exact-source clean X20
compiles, no forbidden constructs, raised limits, missing source hashes,
successful-source sorryAx, out-of-lane paths or co-author lines. Only the
authorized master append is non-additive. No X21/Pool credit. Final
fetch/merge incorporated only the lead's pin-record note and borrow-vacuity
finding; no imported source/dependency changed, so no unchanged proof replay.
The landing check was repeated after amending only the merge commit message
to the required suffix; the source tree was identical. Subsequent changes
are records only. Obligations11–13, joins and endpoint remain out of scope.
The positive-denominator generic theorem is proved; the unrestricted formula
is false at the explicitly proved boundary. Actual obligation12 attachment
remains next. Status: target not yet established.
