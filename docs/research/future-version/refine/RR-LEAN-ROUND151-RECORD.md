# Round 151 — integrated path-class bound

The ONE requested MODEL deliverable is complete: stable class extensions,
actual inventory budgets, the fresh and actual-game bounds, the composed
bound, all requested fixture shapes, and four final-premise diagnostics.
Obligation 12 stays OPEN. Status: target not yet established.

This is an abstract-program result. Out of scope: the real program, its
class count, its carriers and its addressing certificate (attachment);
obligations 11 and 13; joins; the endpoint. No bit figure is claimed.

## Integration and the single class factor

AspisRR151Cells.disintegration sums the globally stable extension's cells
with EXACT weights `card(cell)/card(original dependent product)`.
weights_sum proves that these weights sum to one. The selected coordinates
in a cell have the full dependent-product law, by round150.cellEquiv and
cell_weighted_sampling. coordinate_mean proves its one-coordinate marginal
using piSplitAt; coordinate_window applies the existing window-list bound.
Neither a posterior law nor an independence premise is added.

cell_window_bound keeps the class indicator inside that product. If the
cell has no safe run in the class, its contribution is zero. Otherwise
choose such a run v. Stability makes its extension selection equal to the
cell selection; extension agreement makes that selection ACTUAL(v).
Consequently only the actual inventory at v is charged. There is NO bound
on the size of an extension in cells disjoint from its class.

Within the cell and class, AddressOnly gives the same publication, hence
the same ENTIRE programmed suffix simulation. Its complete query log
supplies each coordinate's window list. The whole-Hidden map covers every
address counted by Hit. A finite union over the selected coordinates gives
its coordinate cost. Sum cells using weights_sum, then reachable classes
using round150.class_sum_bound. **This last sum is the sole source of P.**
There is no separate guessing-class factor: the representative and the
window estimate are inside this same class sum. The bound has one P.

AspisRR151Path.fresh_hit_bound concludes, at the original normalized
uniform rest/product law,

`fresh mass(not Alias AND Hit) <= P*d`.

For two alphabets, inventory_two derives

`d = W1*B1/(card(A)-W1) + W2*B2/(card(K)-W2)`

from the counts of ACTUALLY selected answer and coin coordinates, not the
candidate dimension. maximumInventory is the finite maximum over actual
(rest,sample) inputs. actual_le_maximum discharges its count caps;
actual_hidden_maximum_bound sets B1 and B2 to these maxima in its statement.
Thus no extension-size correction is needed. The maximum may overapproximate
a smaller chosen cap; the theorem also accepts directly checked actual caps.

Round150's correction is retained exactly. Before: the actual switched
selector itself must be globally stable, which fixture (v) refutes
(switch_not_stable and stopping_cell_masses, reused unchanged). After:
one globally stable extension per class, agreeing with the actual selection
ON that class. Class-restricted sampling keeps the class indicator inside
the product. Round151 finishes that corrected integration; it does not
claim that the actual switched selector has a full-product cell law.

## Actual game and composition

AspisRR151Bounds.actual_hidden_bound applies round148.actual_hidden_transfer
and an exact placement law for EVERY test. It adds exactly one fresh-game
mass of Alias OR PreAny. The sample space throughout is round149.Space:
uniform coins, uniform baseline oracle, uniform finite honest tape. The
explicit product equivalence reindexes this very space; H is fixed by rest.
No run is resampled, no rare class is renormalized, and Bad is not multiplied
by P.

actual_hidden_two_kind_bound gives `actual Hidden <= P*d + mass(Bad)`.
composed_hidden_two_kind_bound applies the UNCHANGED round149.bad_bound:

`actual mass(the suffix asks a Hidden address)
 <= P*(W1*B1/(card(A)-W1) + W2*B2/(card(K)-W2))
    + (PA+QA)/card(A) + (PK+QK)/card(K)`.

Addressing and all four equation counts refer to that same original law.
The prefix retains its complete baseline-only evaluation. There is one
Alias-or-PreAny union term, not separate transfer penalties.

constant_certificate proves the P=1 constant-selection specialization for
arbitrary dependent alphabets. blockEquiv and block_window_map transport
the old two-block presentation literally to answer/coin coordinates.
constant_selection_certificate and constant_selection_bound also instantiate
the old one-block signature directly, with the old off-Alias observations
and consumption. Round148's actual bound and round149's composed bound are
these P=1 cases; the numerical factor is exactly `1*d=d`.

## Acceptance fixtures and exact terms

Every row below has a compiled PathCertificate (the WHOLE structural
conjunction), an Addressing certificate, a final-theorem instantiation, and
an exact actual-game mass. All salt/answer draws are tape coordinates of
the same finite product; the baseline is averaged uniformly. The literal
source is a0(seed), as in round150: its upstream seed is retained and
counted, so the whole-Hidden map never omits a public constant source.
Sources for salt answers also carry that seed.

| Fixture | P | A size; W1,B1 | K size; W2,B2 | PA,QA,PK,QK | Exact actual | Exact Bad | Final bound |
|---|---:|---|---|---|---:|---:|---:|
| (i), One | 2 | 8; 1,2 | 8; 0,0 | 0,0,0,0 | 1/8 | 0 | 4/7 |
| (ii), Fragments false | 2 | 4; 1,1 | 4; 0,1 | 0,0,0,0 | 3/16 | 0 | 2/3 |
| (iii), Fragments true | 2 | 4; 1,1 | 4; 0,1 | 0,0,0,0 | 3/16 | 0 | 2/3 |
| (v), Switch | 2 | 4; 1,1 | 4; 0,1 | 0,0,0,0 | 3/16 | 0 | 2/3 |
| ORIGINAL round147 | 1 | 8; 1,3 | 8; 0,0 | 1,2,0,0 | 1/8 | 11/32 | 45/56 |

(ii) asks a0(seed), receives t, stops at t=0; otherwise receives s from its
seeded salt source and asks leaf(payload,s). Payload is independent rest.
The actual selected tape slot is 0 on stopping runs and 1 on continuing
runs; only the latter designates s. The seed remains selected. Each class's
extension is constant and globally stable. Consumption is checked on its
own actual class, including early exits. Actual maxima are one answer and
one seed. Its terms are `1*1/(4-1)=1/3`, `0*1/(4-0)=0`,
`2*(1/3+0)=2/3`, and both equation-count terms zero.
The compiled numerical inequality is `3/16 <= 2/3`.

(iii) is the SAME program family with guard t=payload instead of t=0.
The payload is an independent rest coin. jointly_dependent proves that
changing rest alone OR the candidate answer alone changes the class.
The full premise conjunction holds at both choices, not just a class-count
witness. Its exact masses and all bound terms are the same as (ii).

(v) asks a0(seed), gets t, stops at t=0; otherwise publishes t, sets
q=false at t=1 and q=true otherwise, draws s0 and s1 from separate seeded
sources, asks leaf(false,s0) and leaf(true,s1), and publishes the opening
(s_q, answer_q) of leaf q. Its fixed distinct payload tags are false and
true. Hidden tape selection is t on the stopping class, s_(1-q) on the
continuing class, plus the upstream seed in both. The continuing extension
reads non-selected t and selects the opposite salt. Publication, shape,
shared classification and non-carrier answers are invariant within each
class and rest cell; consumed selected slots are 0 or 1/2 as appropriate.
The whole-Hidden map includes the source and BOTH salt sources, as well as
the unopened leaf. No Alias or PreAny is possible. The suffix guesses salt
zero at the unopened payload. Its mass is `(3/4)*(1/4)=3/16`; retained_sampling
proves this is the ACTUAL-game mass. evaluated includes every displayed
term, the full PathCertificate and Addressing, and `3/16 <= 2/3`.

(i) is restated in One at EVERY fixed externally known payload. Its honest
program is literally round150.FragmentOne.honest with coins [seed,payload];
this makes the formerly rest-parameterized suffix an actual-game suffix.
The publication remains the original stop/continue bit. Uniformly averaging
these per-payload instances preserves the result. The uniform seed and t
are the two actual answer-alphabet coordinates, even on stopping runs.
Its terms are `1*2/(8-1)=2/7`, factor 2 giving 4/7, zero second-alphabet
and equation terms. actual_mass is exactly 1/8; bound_instance proves
`1/8 <= 4/7` via the final actual theorem. No old fixture file is edited.

The ORIGINAL round147 program, hidden tape carriers and CACHE re-read are
imported unchanged. Reuse.Original.integrated applies the NEW integrated
constant-selection bound, then the old graph certificate. evaluated retains
actual 1/8 and checks `1*(1*3/(8-1))=3/7`, `(1+2)/8=3/8`,
`(0+0)/8=0`, `3/7+3/8=45/56`, `1/8 <= 45/56`.
Its exact Bad remains 11/32, so its actual-game bound using that exact
union is 173/224. None of these fixture figures is a client parameter.

## Four violations of final premises, with masses

AspisRR151Violators checks the FINAL predicate/certificate rather than
only round150's unintegrated guessing interface.

- Underdeclared P: Switch.reachable_count is exactly 2 at every rest;
  underdeclared_rejected refutes PathCertificate with P=1. The unchanged
  actual Hidden mass is 3/16 and Bad is zero. This fixture rejects the
  count premise; its smaller numerical RHS 1/3 happens still to exceed
  3/16. The separate round150 factor_needed witness (reused) has mass 1/2,
  exceeding the P=1 formula 1/3 and satisfying P=2's 2/3.
- Publication within one class: Publishing.rejected refutes the final
  AddressOnly predicate when the selected leaf answer is published in a
  constant class. Publishing.actual_mass proves actual mass 1. The
  unchanged leaf_answer_mass supplies fresh Hit 1, Bad 0, and `1 > 1/7+0`.
  Thus the P=1 candidate bound fails numerically if this premise is omitted.
- Discarded slot: designating slot 5 in Switch fails the final consumption
  clause, including on the continuing class. discarded gives none at that
  trace position on EVERY run, discard_mass is exactly 1, and
  discarded_rejected refutes AddressOnly. The game itself still has actual
  mass 3/16 and Bad 0; no new sampling law is asserted for that designation.
- Disagreeing extension: wrongExtension always uses the stopping extension.
  It is globally Stable and has the correct size, but disagrees precisely
  on continuing runs. disagreement_mass is 3/4; disagreement_rejected
  refutes the FINAL PathCertificate's agreement clause. Actual Hidden mass
  is still 3/16 and Bad 0. Stability and size alone are insufficient.

## Complete statements and hypotheses

RR-LEAN-ROUND151-STATEMENTS.md lists every theorem's full source signature,
ambient binders, repository-relative file:line and source hash. The sources
expand every definition. Every result is MODEL, not a source refinement,
source-helper claim about the emission, or endpoint theorem.

The named structural hypotheses are exactly:

1. Finite, nonempty uniform alphabets; finite coordinate/rest types and
   equality instances. The class type need not be finite. Rest is independent
   through the explicit full-product equivalence, not a probability premise.
2. The program's all-branch ask bound, Valid, and publication Coverage.
3. Product placement for every test; the baseline depends only on rest.
4. At most P reachable classes for each fixed rest. A class may depend jointly
   on rest and all candidate coordinates; there is no posterior assumption.
5. One globally Stable extension for each rest and class; equality with the
   actual selection on its own class. Stability is the one-coordinate update
   equation of round150; it is never assumed for the switched actual selector.
6. Changing only actual selected coordinates preserves physical SameRest.
   Physical coin/slot sets may depend on the actual sample and its cell rest.
7. AddressOnly observations only within a class and between non-Alias runs:
   same publication, ask count/mode sequence, shared flags and all logged
   answers outside the actual physical selected slots. Every designated tape
   slot is actually consumed on that run. There is no global consumption clause.
8. The whole-Hidden window cover using actual selected coordinates; window
   length budgets on the COMPLETE programmed suffix evaluation; strict W ranges.
9. Actual coordinate counts bounded by B1,B2. These are finite inventory
   bounds, not estimates of any event. maximumInventory discharges them by
   definition when B1,B2 are the actual maxima. Extensions off-class have no cap.
10. For composition only, the unchanged Addressing finite erased-equation
    cover, with its four explicit pair/incidence index types and their counts.

PathCertificate is a transparent conjunction of items 2–8, with NO
probability inequality. The generic fresh/actual helpers separately take a
nonnegative rational d and the arithmetic sum-of-coordinate-cost cap;
inventory_two proves this cap from item 9 inside the two-kind top theorem.
Generic partition/finite-union helpers accept arbitrary tests or local bounds;
the game theorems prove those local window bounds internally. No theorem
assumes Hit, actual Hidden, or a bound on them. All concrete fixture and
violator results have no external Prop assumptions. No emitted external or
contract hypothesis is used.

## Validation and provenance

Merged origin/future-version first: already up to date at 922628858b7;
there was no merge commit. Read the complete repository rules, round150
lead review and record, all nine round150 Lean files, the requested
round148/149 bounds and Addressing, and RR-ATTACHMENT-NOTES-20261118.txt in
the lead infra directory read-only. No attachment count or carrier fact is
used. No keys, Rust, emission, old source or old receipt was changed.
Only new round151 files and the requested master-record append are landed.

RR-LEAN-ROUND151-RECEIPTS.json contains the permitted SHORT public fields
for all 42 attempts, including 25 failures and 17 successful attempts.
Each git_revision identifies the exact source snapshot hashed in that
entry. Fourteen final module hashes, including the frozen audit, have clean
exit-0 X20 receipts. Earlier successful Inventory and Bounds snapshots were
subsequently changed; no unchanged successful compile was rerun.

Every launch checked HOLD, used fv_slot, one worker and one capped scope,
MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. All recorded swap is zero;
peak RSS over all attempts is 2109832 KiB. The retained lane footprint was
143 MiB before the final audit. No missing dependency, wall-clock timeout, memory kill,
cap increase, package replay, cold rebuild or heavy arithmetic gate occurred.
Failures included elaboration heartbeat limits, resolved by separating the
restricted-cell lemma and transporting indicators explicitly, and local
proof/indicator-instance errors, including
a rejected Boolean equality-instance attempt; every final source was fixed
and compiled. No failed attempt is treated as validation.

The ordered LEAN_PATH is RR-LEAN-ROUND151-LEAN-PATH.txt, sha256
42bbb249e1a89688914bf9005ad111edc47372fbec5079cfe820fb48b7160614.
It begins with fresh objs-x20 and uses the X20 rebuild roots by reference.
No retired overlay or copied object tree is used. Existing round141 and
146–150 dependencies and old fixture masses reuse their accepted receipts.

The ONE frozen manifest rr-r151-audit-1 exits 0, wall 0:00.73, peak RSS
1930864 KiB, swap 0. It imports all final modules and prints axioms for all
93 new theorems. Every set is a subset of propext, Classical.choice,
Quot.sound. No external axiom is used. Its exact source hash, revision,
cgroup cap, path-list hash and all axioms lines are in the short receipt.
Source inspection found no prohibited proof construct or raised limit.

Landing review and push evidence follow below. The next deliverable is
attachment of the real composed program, actual classes, carriers, windows,
counts, and addressing certificate. That work is not assumed or discharged
by these model fixtures. Obligations 11, 12 and 13 remain OPEN; joins and the
endpoint are not established. Status: target not yet established.

## Landing review and synchronization

review_landing.py HEAD origin/future-version exits 0 on c8cd2dcb488
against e13300ab116. Short evidence is RR-LEAN-ROUND151-LANDING.json:
14/14 exact-source clean X20 entries; no identifiers, missing hashes,
unsound constructs, raised limits, successful disallowed axioms, or conflict.

The final fetch found e13300ab116. Its tree equals the initially merged
922628858b7 tree. The lane merged it at f3f503bf40d after a fresh Mac free-space
check, without changing any source or dependency. The receipts-only landing
update does not warrant another compile or manifest replay. A final landing
check and push follow this record. The result remains MODEL; obligation 12
stays OPEN. Status: target not yet established.
