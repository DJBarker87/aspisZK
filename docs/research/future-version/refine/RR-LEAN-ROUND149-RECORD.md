# Round 149 — structural bound for the fresh Alias-or-PreAny union

The ONE deliverable is established for abstract moded programs, at MODEL
level. `Round149.bad_bound` bounds the unchanged round146 fresh Bad event
by four explicit incidence counts over the two independently uniform
coordinate alphabets. `Round149.actual_hidden_bound` and
`actual_hidden_two_kind_bound` substitute that bound into round148's
actual-game theorem. There is one union charge, no additional Alias term.
Obligation 12 stays OPEN until concrete attachment.
Status: target not yet established.

## Provenance

Read the repository AGENTS rules in full, the lead's round148 review at the
end of RR-LEAN-ROUND21.md, the round148 record and OffAlias/Bounds/Joint/Fixture
sources, the round146 Core events and round143/146 games, round141's
finite_tape_law, and round137's generic transport/guessing lemmas. Read
RR-FRESHTAPE-NOTES.txt and RR-ATTACHMENT-NOTES-20261118.txt in the lead infra
directory read-only; neither is committed. The reference inspected, never
imported, is codex/pv-game-20261118 at `24861b0d583`,
`lean/PrivacyGame5.lean`, its pre_any_bound and Alias treatment.

The initial merge of origin/future-version was already up to date at
`4d9bd749c35d6a86f9816c53449620d0df46f855`. The final synchronization
incorporates the accepted round148 landing `c4d55e06346`; it changes no
source or dependency. All compilation is in X20. No round139–148 file,
Rust, emission or library was edited. Only new round149 sources/evidence
and the requested master-record append are landing changes. Disk checks
immediately preceded every commit, including the merge; every check was
above 5 GiB. No keys or funds were touched.

## Structural condition and exact independence

The chosen replacement for the suggested per-pair presentation is a finite
**graph-cover certificate**, `Addressing` in AspisRR149Addressing.lean.
Its four index types are the supplied lists of collidable pairs and allowed
prefix incidences, split by answer or coin carrier. A list entry supplies
one designated coordinate and one target function. The certificate checks:

- Each target is unchanged when its designated coordinate is replaced by
  ANY alphabet value, keeping all other coordinates fixed (`Erased`).
- On every coin/baseline/tape input, the code's Alias test implies an
  equation from the alias lists.
- On every such input, the code's PreAny test against the FULL baseline
  prefix cache implies an equation from the prefix-incidence lists.

These are universal equations and implications on the existing code
interpreter, not probability statements, distribution hypotheses, suffix
properties or hidden-address bounds. For finite input types they can be
checked from the code by finite case analysis; symbolic code proofs avoid
large enumeration. The graphs must be supplied and checked, not chosen
from the event's measured mass. A structurally distinct pair/incidence
needs no entry. Entries may be repeated, but every repetition is counted;
there is no subtraction for overlapping events. In the usual per-pair
certificate one graph is supplied for each collidable pair and one per
allowed prefix incidence. The global cover check replaces the bookkeeping
proof that each event reaches one of those cases. It also permits a tighter
symbolic cover where the code proves it; its counts always count the actual
supplied tests, never an unstated square bound. The ORIGINAL fixture below
has exactly one test per possible pair/incidence, with completeness checked
separately by pair_list and incidence_list.

The full fresh sampling space is literally
`(C → K) × ((I → A) × (Fin n → A))`, with a nested uniform rational mean.
Each tape coordinate and coin coordinate is sampled ONCE. graph_mass uses
coordinate resampling only as an averaging identity; it does not replace
values during execution or assert posterior uniformity. For an answer
coordinate j, the target check is for every c,H,u,a:
`target(c,H,update u j a) = target(c,H,u)`; the coin version fixes H,u
and updates c. Thus the target is determined by the complementary
coordinates. No relation between the cardinalities of A and K is assumed.

The prefix evaluates against the baseline H alone. It sees neither honest
coins nor the honest tape. `prefix_independence` proves equality of its
ENTIRE evaluation (log and retained state) with either honest coordinate
block changed. Consequently its queries and full cache are functions of
the complementary coordinates in every allowed graph. This is exactly the
carrier condition emphasized in the privacy lead's pre_any_bound note;
no real-oracle answer is declared independent of that same oracle.

A SHARED honest read returns H(i); its dummy tape slot is not its answer.
The prefix can know that baseline answer, so using the shared answer as a
fresh independent coordinate would break this reasoning. The coordinate
checks are on actual tape/coin projections, not on a derived shared answer.
The existing events still exclude shared renewing reads. No change to
modes, shared classification, memoization, prefix semantics or events occurs.

Addresses may depend adaptively on all earlier honest answers and coins.
An earlier consumed coordinate is not automatically safe merely because it
was initially uniform. If control flow uses a to choose BOTH addresses,
equality can become a=a; solving it with a target that also reads a is
invalid. Erased checks the whole target function under EVERY replacement,
including any indirect dependence through control flow. feedback_target_rejected
refutes that target and feedback_mass is 1, exceeding 1/8. Honest use of a
coordinate to form its own address is allowed when the collision equation
still has a target independent of it, as in the ORIGINAL fixture.

## Bounds and every count

Write P_alias,A = card PA, P_pre,A = card QA,
P_alias,K = card PK and P_pre,K = card QK. bad_bound proves

`Pr_fresh[Alias OR PreAny] ≤ P_alias,A/|A| + P_pre,A/|A|
                            + P_alias,K/|K| + P_pre,K/|K|`.

The four counts are separate; none is replaced by n², a maximum, or a
birthday shortcut. The finite union proof counts each supplied test once,
including overlapping tests. Answer and coin graph masses are individually
EXACTLY 1/|A| and 1/|K| before the event-to-graph inclusion. No independence
BETWEEN the bad tests is required. bad_bound_one_alphabet combines the four
numerators when K=A.

Under ALL the premises of round148.actual_hidden_bound, together with the
new Addressing condition, the composed theorem is one statement:

`Pr_actual[suffix asks a Hidden address] ≤ W*B/(|A|-W)
  + P_alias,A/|A| + P_pre,A/|A| + P_alias,K/|K| + P_pre,K/|K|`.

The two-kind form replaces the guessing term by
`W1*B1/(|A|-W1) + W2*B2/(|K|-W2)` and adds the SAME four-count union
bound. The old Valid, Bounded, Coverage, explicit product equivalence,
baseline projection, SameRest, AddressOnlyOffAlias, whole-Hidden map,
window budgets and strict denominator ranges remain unchanged. The new
condition does not assume any mass or the composed conclusion.

## Required ORIGINAL fixture acceptance test

The program is imported from AspisRR147FixtureObstruction, namespace
Round147.Original, exactly the object of Round148.Original.joint_satisfier.
No operation, publication, coin, prefix, suffix, det or mode is changed.
The audit imports that old joint_satisfier and the new addressing result
together. The old satisfier supplies all round148 guessing/actual-game
premises on this SAME program; the new certificate is unconditional.

Positions are zero-based. The effective non-shared renewing positions are
`{1,2,3,4,6,7}`; position 7 is the first-touch MEMO. Position 0 is shared;
positions 5 and 8 are own-cache hits. There are 15 ordered j<k pairs among
these six positions. Fourteen are structurally distinct by source tags or
address constructors. pair_list proves that equality at such a pair forces
j=3, k=4 and u1=u2. Thus the COMPLETE collidable-pair list is:

| Honest pair | Addresses | Designated coordinate | Target |
| --- | --- | --- | --- |
| (3,4) | leaf(u1), leaf(u2) | answer slot 2, consumed at position 2 < 4 | u1 |

The prefix queries are 0: inl(0), 1: inl(1), 2: leaf(H(inl(1))).
Among the 18 renewing-position/prefix-query incidences, incidence_list proves
that address equality forces exactly one of these TWO possible locations:

| Honest position, prefix query | Designated coordinate | Target |
| --- | --- | --- |
| (3,2) | answer slot 1, consumed before 3 | H(inl(1)) |
| (4,2) | answer slot 2, consumed before 4 | H(inl(1)) |

pre_formula proves their exact event disjunction. Every target is erased
from the designated coordinate. The alias graph uses u2=u1, the symmetric
version of the unchanged alias_formula. All coin lists are empty.
The counts are therefore `(P_alias,A,P_pre,A,P_alias,K,P_pre,K)=(1,2,0,0)`.

union_bound evaluates the structural bound to `1/8 + 2/8 = 3/8`.
evaluated reuses the accepted exact Bad mass on the same uniform product
space and proves `11/32 ≤ 3/8 < 1`. This is 11/32 ≤ 12/32; the count was
not reduced to fit. The original eight-element alphabet already suffices;
a larger-alphabet witness is unnecessary. composed gives the actual bound
`3/7 + 3/8 = 45/56`; the unchanged actual mass is 1/8. These are model fixture
numbers, not client constants or release security figures.

## Violators and the corrected independence requirement

- twice: two renewing asks at the public constant Unit address. alias_certain
  and alias_mass give Alias mass 1. alias_rejected proves NO one-pair answer
  graph certificate exists, for any target. Prefix and other lists are empty.
- once with certainPre: the renewing address is the prefix's certain query.
  pre_certain and pre_mass give PreAny mass 1. pre_rejected proves NO
  one-incidence answer graph certificate exists, for any target. Other lists
  are empty. These rejections do not just test a poorly chosen graph target.
- dependentProgram with diagonal coins: two renewing addresses are c0,c1,
  sampled as (z,z). dependence_masses proves BOTH coordinates have uniform
  marginals, but Alias mass 1 and `NOT (1 ≤ 1/8)`. The designated coordinate
  is determined by the other. other_coordinate_erased shows that the target
  c1 is erased from c0 on the FULL function space; the failure here is the
  diagonal sampling law, which is not the theorem's product-uniform law.
- The separate a=a feedback target has mass 1 even on the full uniform
  space; feedback_target_rejected identifies its failed erasure condition.

Before/after correction: marginal uniformity plus a claimed designated
coordinate is FALSE as a sufficient condition (the compiled diagonal
counterexample). Joint product sampling plus a target invariant under all
updates of that coordinate is the proved condition. This explicitly
corrects the possible independence omission, not the game or target event.
No requested statement was silently weakened and no conclusion is assumed.
The constant-address rejections use exactly their full one-pair or
one-incidence lists. Adding extraneous graph entries would change the
reported count and can make a bound vacuous; no such increase is hidden.

## Hypotheses and statement inventory

RR-LEAN-ROUND149-STATEMENTS.md contains every complete theorem signature,
repository-relative file:line and source hash. All results are MODEL
lemmas or model helpers; none refines emitted code.

- graph_mass: finite coordinate index with equality, finite nonempty
  alphabet with equality, a designated index and Erased target. These are
  exactly the coordinate independence checks requested in the brief.
- mean_mono/mean_sum/cover_mass: finite sample/index types; pointwise order
  or event-to-cell cover. These generic averaging lemmas prove the union
  accounting, not any program-specific event estimate.
- mass_flat: finite full product types; its displayed nonempty/equality
  instances are ordinary sampling context, some unused. answer_mass and
  coin_mass add the corresponding erased target condition. No empirical law.
- bad_bound: finite addresses and coin indices, finite nonempty A and K,
  explicit four finite incidence families and Addressing. No Valid, Bounded,
  Coverage, output restriction, suffix budget or guessing lemma is needed
  for this standalone fresh-event bound.
- actual_hidden_bound and actual_hidden_two_kind_bound: exactly round148's
  hypotheses listed above, plus four finite incidence families and
  Addressing. Only the old bare fresh Bad mass is discharged/replaced.
- prefix_independence: arbitrary prefix and fixed baseline; arbitrary two
  honest coin/tape blocks. It is definitional, with no axiom or probability.
- Fixture statements: fixed original definitions; pair_list takes membership
  of both renewing positions, j<k and address equality; incidence_list takes
  renewing membership and address equality to a prefix query. The formula,
  addressing and evaluated/bound statements have no external Prop hypothesis.
- Violator rejection statements quantify over arbitrary graph targets with
  the exact one-pair/one-incidence index. Uniform-marginal and mass statements
  are concrete finite calculations, not assumptions supplied to the theorem.

## Validation and reusable evidence

RR-LEAN-ROUND149-RECEIPTS.json contains only short per-attempt receipts:
module path and source_sha256, exact git revision, unique attempt, exit,
wall time, peak RSS, swap, cgroup cap, printed axioms, committed path-list
hash, and ordered relative LEAN_PATH. The path list is
RR-LEAN-ROUND149-LEAN-PATH.txt, sha256
`42bbb249e1a89688914bf9005ad111edc47372fbec5079cfe820fb48b7160614`.
It is the fresh objs-x20 overlay followed by the X20 roots by reference;
no old overlay or copied object tree was used.

Every launch checked HOLD and used one capped scope at a time: MemoryHigh
6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, one Lean worker and the required
elaboration settings. No memory kill or missing read-only object occurred.
All swaps are zero. Focused dependency order was Graphs, Addressing,
Bounds/Fixture/Violators, Consequences, then ONE final Audit import closure.
No unchanged successful compile or regression was rerun. The final
synchronization changes no source, so it needs no compile rerun.

There are 21 attempts: seven final successful sources and fourteen retained
proof-error attempts. Errors were local rewriting/decidable-instance and
finite-mean enumeration issues, corrected in committed new source before
retry. No failed attempt is counted as validation. No limits were raised.
All final axioms are subsets of propext, Classical.choice, Quot.sound;
prefix_independence has no axioms. The final audit also prints the old
joint_satisfier's accepted axioms. No external axiom is involved.

| Final module | Attempt | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | ---: | --- | ---: | ---: |
| Graphs | rr-r149-graphs-2 | 0 | 0:04.11 | 1916884 | 0 |
| Addressing | rr-r149-addressing-9 | 0 | 0:03.32 | 1935360 | 0 |
| Bounds | rr-r149-bounds-3 | 0 | 0:02.92 | 1938752 | 0 |
| Fixture | rr-r149-fixture-2 | 0 | 0:20.61 | 2001728 | 0 |
| Violators | rr-r149-violators-3 | 0 | 0:04.64 | 1946780 | 0 |
| Consequences | rr-r149-consequences-1 | 0 | 0:02.33 | 1929916 | 0 |
| Audit | rr-r149-audit-1 | 0 | 0:02.31 | 1925616 | 0 |

Unchanged round148 evidence is reused from RR-LEAN-ROUND148-RECEIPTS.json,
especially rr-r148-offalias-2, rr-r148-bounds-3, rr-r148-fixture-1 and
rr-r148-joint-1. The original round147 evidence remains in
RR-LEAN-ROUND147-RECEIPTS.json (rr-r147-obstruction-2 included), and the
round146 chain in its corresponding receipt file. Those sources were not
recompiled. The final import audit is the new closure check.

## Scope and relation to the old architecture

Attachment to the concrete client program, the Bytes domain, real counts
and constants is OUT OF SCOPE. Obligations 11 and 13, joins and endpoint
are out of scope. The attachment notes' seed alphabet, entropy failures,
mask-versus-salt carrier selection, cuts/refusals, whole-call program,
pack/self-check classification and budgets remain attachment obligations.
No wallet-source test is promoted to a Lean premise discharge here.

Relation to round79/124, without a routing proof: this Alias term concerns
collisions of all non-shared effective renewing reads in the fresh moded
program; DuplicateHonestLeaf from round124 is one intended subfamily,
not an already-proved identification. PreAny concerns those reads hitting
the baseline prefix cache. Round79 routes a parsed prediction of a later
unread answer into the existing Coll event, and separately shows that
unpublished need not mean unread. The new safe-Hit/PreAny separation must
be attached to those unread versus already-cached branches; no identification
with Coll, SeedGuess or a numeric old term follows from their names. Their
counts and experiments cannot simply be substituted for the new incidence
lists. These identifications and any reuse/deduplication of charges await
same-program, same-event attachment. No proof of that routing is claimed.

Remaining blocker: structural graph-cover, carrier, window, sampling and
budget attachment for the concrete composed honest call. Next deliverable:
that attachment, including the Bytes finite-support reduction and real
alphabet/count choices. Obligation 12 stays OPEN.
Status: target not yet established.

## Landing review

review_landing.py HEAD origin/future-version on `bb14df891e86893cd74e2ab6daf87afa89751689` against
`c4d55e063463e67ae25ca775ad34793330221c60` exits 0. Short result: RR-LEAN-ROUND149-LANDING.json.
Seven of seven new Lean sources have matching clean X20 receipts, with no
successful disallowed axioms, forbidden identifiers, raised limits, unsound
constructs or outside paths. The trial merge is conflict-free. The only
non-additive path is the requested master-record append. This final evidence
commit changes no Lean source and requires no unchanged compile rerun.
Obligation 12 remains OPEN until attachment. Status: target not yet established.
