# Round 150 — path classes and stable product cells (partial)

This is the brief's permitted partial delivery. Items (a), (b), and the
complete fresh-game acceptance fixture (i) are proved. The one-step stable
selection sampling law in (c) is proved, with dependent coordinate
alphabets, exact cell weights, and a proved correction for class-restricted
cells. **The integration that replaces the fixed block dimension by the
maximum number of coordinates actually selected is NOT delivered.**
Consequently the new actual-game and composed bounds in (d), and the full
program fixtures (ii), (iii), and (v), are NOT delivered. Obligation 12 stays
OPEN. Status: target not yet established.

All new results are MODEL theorems or elementary model helpers. None is a
source refinement or an attachment to the client. The new Hit bounds still
take explicit independently uniform blocks of dimensions B, or B1 and B2.
The carrier sets and physical placement can vary with rest and class; that
alone does not establish that B is the largest actual hidden inventory.

## Provenance and permitted changes

The initial synchronization fast-forwarded the lane from c87e19891e9 to
origin/future-version at 7ca75add497. No merge commit was created. Free disk
space was checked before this merge and immediately before every commit,
always above 5 GiB. No keys or funds were touched.

Read the repository operating/security rules, the full round149 lead
review at the end of RR-LEAN-ROUND21.md, the round141, round147, round148,
and round149 Lean sources, and AspisGenericAdaptiveGuessing and
AspisGenericGuessingView. In particular the new proof retains round141's
rest-dependent coin/tape placement and uses its window-list lemma. Read
RR-ATTACHMENT-NOTES-20261118.txt in the lead infra directory read-only,
including ATTACHMENT STATEMENT PASS RESULT, its two smallest fragments,
and the subsequent answers. No attachment count or client constant is used.
The lead infra directory was not changed or committed.

No round139–149 source, Rust, emission, library, or old receipt is edited.
All Lean changes are new round150 files. The only existing-file edit is
the explicitly requested Round 150 append to RR-LEAN-20261116.md.

## (a) Exact claim and the class factor

`adaptive_guessing_class` in AspisRR150Guessing.lean proves

`sum_x weight(x) * Pr_v[hits(choose(x,g(x,v)),v,W)]
   <= P * W*B/(card(A)-W)`.

Here v is ONE originally sampled uniform function Fin B -> A; the finite
rest x has arbitrary nonnegative normalized rational weight. The view is
represented by choose(x,class), with arbitrary functions of previous
misses, repeated guesses, and termination. An arbitrary view function of
(x,class) can be composed into choose. g may depend jointly on x and v.
Only `(univ.image (g x)).card <= P` is required at each fixed x. The Class
type itself need not be finite, and no bound on classes across different
rests is required. W < card(A) is retained from the existing lemma.

`adaptive_guessing_class_two` allows an independent A block and K block,
with one class function of rest AND BOTH blocks. Its conclusion is

`hit either kind <= P * (W1*B1/(card(A)-W1) + W2*B2/(card(K)-W2))`.

The two guessing streams represent their respective all-miss branches.
Arbitrary miss-dependent interleaving can be enumerated on that branch;
the first hit ends the event. No equality or encoding of alphabets, and
no independence between the two class-restricted blocks, is asserted.

Proof: for each reachable class l, keep its UNNORMALIZED contribution.
On g(x,v)=l the actual choices equal choose(x,l). Dropping that class
restriction increases the indicator, and `adaptive_guessing` bounds the
result under the ORIGINAL product law. `class_sum_bound` sums over exactly
the reachable image. Its cardinality is the sole source of P. The
class-specific mass estimates are proved inside the top theorem; they
are not hypotheses of either guessing theorem.

The brief's s/card(A) calculation is correct for B=1, a class of s values,
and W distinct guesses in that class (with min(s,W) if W>s). Its total
contribution is at most W/card(A). **Rare conditioning does change the
posterior**: `rare_class` has class mass 1/4 and conditional hit mass 1.
General class fibres of a multi-coordinate block need not be products;
the proof does not use the suggested W/s formula for them.

`ClassEvidence.factor_needed` is a compiled quantitative witness:
A=Fin 4, B=W=1, two classes {0,1} and {2,3}, guess 0 in the first and 2
in the second. Exact hit mass is 1/2 > 1/3, the formula without P, and
1/2 <= 2/3, the formula with P. The reachable count is exactly 2, so
declaring P=1 also fails the premise. Relative to the sharp no-view mass
1/4, the factor 2 is attained. The requested denominator retains the old
lemma's slack: its factor cannot generally be attained as an equality
at these parameters. With P distinct useful guesses on a large alphabet
and B=W=1, mass P/card(A) approaches P/(card(A)-1), so its leading factor
P cannot be uniformly reduced. This last asymptotic observation is
explanatory arithmetic, not an additional Lean theorem.

`ClassEvidence.joint_dependence` separately checks a guard v(0)=x. Its
class changes when either rest alone or block alone changes, and its
image has at most two values at every rest. This is not promoted to the
complete honest-program fixture (iii).

## (b) Path-local AddressOnly and the fresh bound

`pathShape` is successful ask count together with the ORIGINAL mode list
from round147.trace. `AddressOnlyWithin` requires, between equal-rest
samples in the same class and with no Alias on either:

- equal publication;
- equal pathShape, hence equal ask count and mode sequence;
- equal shared-classification list;
- equal logged answers outside that class's selected tape positions.

Physical coin sets and tape positions are functions of rest AND class.
The SameRest comparison is checked against the selected sets on that
class. The consumption clause is evaluated on the ACTUAL run and class:
each designated tape position must have trace flag `some true`. It is
never required that a position selected on a continuing run be consumed
on a different class's stopping run. There is no globally fixed position
set. A supplied classifier may refine pathShape; the shape observations
are required on the non-Alias runs to which the Hit proof applies.
Alias runs are already excluded from that Hit event.

`fresh_hit_bound` retains a normalized weighted rest and round141-style
placement functions ci(x,v), ti(x,v), H(x). SameRest is needed only
between blocks with equal class. The theorem takes the whole-Hidden
window map, the complete programmed suffix's window budget on each input,
the above AddressOnlyWithin predicate, the per-rest class count, and the
strict denominator range. Its conclusion bounds

`Pr_fresh[not Alias AND Hit-against-programmed]
   <= P * W*B/(card(A)-W)`.

`fresh_hit_two_kind_bound` is the corresponding two-alphabet theorem,
pointwise at arbitrary fixed rest, with the sum of guessing terms inside
the P factor. Averaging that pointwise statement over an independent
normalized rest is elementary; no new actual-game theorem is claimed.

For each class and rest choose a safe representative if one exists.
Publication equality proves equality of the ENTIRE programmed suffix
simulation to that representative's simulation. Empty safe fibres have
zero contribution. Apply the original window-list bound after dropping
the class restriction, then sum classes. Neither posterior uniformity nor
suffix blindness is assumed. Coverage and Valid are unnecessary for this
fresh programmed bound; the fixture proves them as well because the later
actual-game transfer needs them. No Alias or PreAny bound is changed.

`offAlias_within` embeds round148's predicate using a constant class and
constant selection. Thus its P=1 observations and consumption are genuine
special cases. The numerical guessing expression specializes by 1*d=d.
The old round149 Addressing/Bad theorems remain applicable unchanged; a
new general composed theorem using variable selection is still owed.

## (c) Product-law derivation and a necessary correction

AspisRR150Stable.lean works over a finite dependent product
`u : (j : J) -> A(j)`. Coordinate names can be coin positions, tape
positions, or their disjoint union. Alphabets may differ by coordinate.
Baseline/non-selected data can be included among never-selected
coordinates; arbitrary such data can also be fixed externally.

`Stable select` says exactly: updating ANY coordinate in select(u), to
ANY value of that coordinate's alphabet, preserves select(u).
`patch_stable` proves the same for a finite collection of selected
updates; `cylinder_stable` consequently proves it for every sample with
the same complementary values.

`Cell select u v` fixes both selection and all non-selected values.
`cell_equivalence` proves these cells form a partition.
`cell_iff` shows that under stability the selection-equality condition
is redundant. `cellEquiv` is an explicit equivalence from the FULL
dependent product over select(u) to that cell. `cell_sampling` transports
EVERY rational test through this equivalence. This proves joint
independent uniformity within the cell from the original product law,
not from a sampling hypothesis. `cell_card` gives the product of alphabet
cardinalities. `cell_weighted_sampling` gives its exact weight
card(cell)/card(full sample). All cells are inhabited by their defining u.

There is a real incompatibility with fixture (v) if its ACTUAL hidden
inventory is required to satisfy this global one-step condition. In
`SelectionEvidence`, coordinates are (t,s0,s1), each Fin 4. At t=0 stop
and select {t}; otherwise publish t, set q=0 at t=1 and q=1 otherwise,
and select {s(1-q)}. `switch_not_stable` changes the selected stopping
coordinate t from 0 to 1 and changes selection from {t} to {s1}.
This is a concrete violation, with one hidden coordinate on every run.
The stopping and continuing masses are respectively 1/4 and 3/4.

`stopping_cell_masses` is the product-law counterexample with numbers:
fix t's stopping selection and both salt values to zero. That cell has
mass 1/64; its selected t has conditional mass zero at t=1, whereas a
uniform Fin 4 coordinate would have mass 1/4 there. Thus changing the
definition to class-local stability and still claiming full product
uniformity would be false. This does NOT refute the proved global-Stable
sampling theorem: its Stable premise fails here.

Before/after correction, explicit and structural: provide a globally
stable selector EXTENSION for EACH named class. For the stopped class,
the extension selects {t} on the full sample space. For the continuing
class, the extension reads the revealed t and selects the opposite salt.
`stop_stable`, `continue_stable`, and `class_extensions` prove these
checks and agreement with the actual selection on its class, with size 1.
There is no unconditioned full-product claim for the actual switched
selector. `class_restricted_sampling` instead retains the class
indicator INSIDE the full selected product; `class_restricted_le` proves
that dropping it bounds its unnormalized contribution. These are the
proved two-tier sampling facts. They do not assume a Hit bound.

The remaining integration must sum the stable cells of each extension
with their exact weights, account for the reachable path classes once,
and apply the per-cell coordinate budget B (or B1,B2). It must prove that
the resulting B is the maximum ACTUAL hidden inventory, or state and
check an explicit extension-size budget if that correction is needed.
That integration is not proved here. In particular no global bijection
or fixed-position block is substituted for it.

## Acceptance and violator evidence

**Fixture (i), complete at the fresh-game level.**
`FragmentOne.joint_satisfier` and `sampling_law` concern one program:
ask a0(seed), get t; stop if t=0; otherwise ask frame(t,payload).
Payload is rest. The first source carries a seed so its literal Hidden
address is also covered; no public constant Hidden source is omitted.
The block is (seed,t), the rest is (payload,frame answer). The full
four-coordinate product is reindexed by an explicit equivalence. Neither
coordinate is resampled. The publication is the stopping/continuing bit.
The suffix, on continuing runs, guesses frame(1,payload) and retains its
complete evaluation. No Alias occurs. Both path shapes are exhibited.
The WHOLE premise conjunction is proved on this same program: Valid,
Bounded 2, Coverage, AddressOnlyWithin, class count <=2, SameRest,
whole-Hidden map, W=1 budget, and W<8. `FragmentOne.selection_stable`
and `selection_size` check the constant two-coordinate hidden inventory;
the trace consumes the selected tape slot 0 on both paths. Exact Hit
mass is 1/8. The new theorem gives 1/8 <= 2*(1*2/(8-1)) = 4/7.
This is the instantiation of the brief's schematic a0 using an upstream
hidden seed. A literal public constant a0 without an opening or carrier
would fail the whole-Hidden window premise, as the old public-source
violators already demonstrate.

**Fixture (iv), unchanged ORIGINAL.** AspisRR150Reuse imports the literal
Round147.Original program and the accepted Round148.Original joint
satisfier, not the round147 corrected/public-all-answers fixture.
`Original.address_only` checks the new predicate with constant class,
`Original.count` gives P=1, and its constant selection contains the seed
and physical tape positions 2 and 4. Selection size is 3 and is stable.
The old full premise conjunction is imported and its axioms audited;
no old fixture was modified or independently re-enumerated. Exact actual
mass 1/8 and exact Bad mass 11/32 are reused. The shown numbers remain
1/8 <= 3/7+11/32 = 173/224, 11/32 <= 3/8, and 1/8 <= 45/56.
This is special-case evidence, not the new variable-selection theorem.

**Other requested fixtures remain partial or open.** (ii) is not
implemented. (iii) has only the generic jointly dependent class witness,
not a whole-premise honest program. (v) has the compiled selection-law
counterexample and stable-extension correction above, not the full
ask/opening program with a Hit bound. They are not counted as completed
acceptance fixtures.

Violators: `ClassEvidence.factor_needed` has exact count 2 and mass 1/2,
so declaring P=1 fails both count and its numerical bound 1/3. This is a
guessing-model witness, not an additional whole fresh-program fixture.
`Publishing.rejected` refutes the new class-local publication condition
at one constant class; the unchanged leaf-answer publication witness has
Hit mass 1, Bad mass 0, and the old candidate term 1/7. Its other structural
premises and masses are reused from round148. `discarded_rejected` rejects
designating slot 2 in the branching fixture: its trace consumes at most
slots 0 and 1. `discarded_mass` gives discard mass exactly 1, including
the continuing class. Thus the consumption clause is not merely renamed.

## Hypotheses and statement inventory

RR-LEAN-ROUND150-STATEMENTS.md lists every new theorem's complete source
signature, ambient binders, repository-relative file:line, and module
hash. Definitions in the same source give the full expanded structural
premises. No emitted external or contract hypothesis occurs.

- Guessing top theorems retain precisely finite/nonempty uniform
  alphabets, nonnegative normalized independent rest, the named
  per-rest class-image bound, the guess functions, and strict W ranges.
- Fresh Hit top theorems add explicit placement, SameRest within class,
  the class-local structural observations/consumption, the whole-Hidden
  window map, and complete suffix window budgets. These are the brief's
  structural model premises. They do not posit any probability estimate.
- Stable sampling theorems take finite coordinate sets and alphabets,
  the explicit one-coordinate stability equation, a representative
  sample, and arbitrary tests. The weighted theorem also has nonempty
  coordinate alphabets. No information-theoretic sampling assumption is
  added. Its class-restricted upper estimate requires nonnegative tests.
- Concrete evidence has no external Prop assumptions; universal function
  parameters describe the indicated samples. Reuse takes the accepted
  exact original definitions, not a newly assumed fixture result.
- `class_sum_bound` is the elementary finite-union helper: its per-cell
  estimates are inputs to that arithmetic helper and are PROVED inside
  every new top guessing/Hit theorem. They are not retained game premises.

## Validation and receipts

RR-LEAN-ROUND150-RECEIPTS.json contains short public records for every
attempt: module path and source_sha256, revision, unique attempt, exit,
wall time, peak RSS, swap, cgroup cap, printed axioms, committed path-list
hash, and ordered relative LEAN_PATH. The path-list file is
RR-LEAN-ROUND150-LEAN-PATH.txt, sha256
42bbb249e1a89688914bf9005ad111edc47372fbec5079cfe820fb48b7160614.
The fresh objs-x20 overlay precedes the X20 roots, used by reference.
No retired overlay is on the path, and no object tree was copied.

Every launch checked HOLD and used one capped scope, one Lean worker,
MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. No missing dependency
or memory kill occurred. Failed proof/elaboration attempts are retained
as failed evidence and were corrected before retry. No successful
unchanged source was recompiled; the selection-evidence source changed
after its earlier successful version to add the exact stopping-cell
counterexample. No limits were raised. The final import/axioms manifest
is run once after the focused targets are green. Old round141/146–149
dependencies and fixture calculations are reused from their accepted
receipts. Final metrics and landing review are recorded below.

## Exact stopping point and next deliverable

Stop after the complete class-dependent guessing/fresh Hit results,
fixture (i), the stable-cell law, the compiled switch counterexample and
the corrected class-restricted sampling law. Still owed in (c): integrate
the stable class extensions/cell weights with the class-local program
theorem and varying coordinate counts, with B the actual maximum.
Still owed in (d): NEW actual-game and composed one-/two-alphabet theorems
with P multiplying ONLY Hit and exactly one unchanged Alias-or-PreAny
union term. Their intended expression is

`actual Hidden <= P*(W1*B1/(card(A)-W1)+W2*B2/(card(K)-W2))
  + PA/card(A)+QA/card(A)+PK/card(K)+QK/card(K)`.

This expression is a remaining target, not a theorem claimed here.
The complete program fixtures (ii), (iii), (v) and their exact new bounds
are also owed. The original fixture reuse and two explicit structural
violators above do not discharge those missing items.

Out of scope: the real program, its class count and carriers, concrete
attachment, Alias/PreAny estimates (already round149), obligations 11 and
13, joins, and the endpoint. Nothing uses the attachment pass's proposed
client class-count figure. Next deliverable: the variable-selection
integration and remaining whole-premise fixtures, then the actual-game
transfer/composition. Obligation 12 stays OPEN.
Status: target not yet established.

## Final focused validation

29 attempts were recorded; 19 failed proof/elaboration attempts are not counted as validation.
Every final source has an exact-hash clean X20 receipt. All successful
axiom outputs are subsets of propext, Classical.choice, Quot.sound; no
emitted external axiom is used. The final frozen import audit exits 0.

| Final module | Attempt | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | ---: | --- | ---: | ---: |
| AspisRR150Audit | rr-r150-audit-1 | 0 | 0:00.71 | 1923436 | 0 |
| AspisRR150ClassEvidence | rr-r150-class-evidence-3 | 0 | 0:00.95 | 1943412 | 0 |
| AspisRR150Fixture | rr-r150-fixture-4 | 0 | 0:01.58 | 1964808 | 0 |
| AspisRR150Guessing | rr-r150-guessing-3 | 0 | 0:01.24 | 1947524 | 0 |
| AspisRR150Path | rr-r150-path-2 | 0 | 0:00.89 | 1947972 | 0 |
| AspisRR150PathTwo | rr-r150-path-two-2 | 0 | 0:00.86 | 1943580 | 0 |
| AspisRR150Reuse | rr-r150-reuse-4 | 0 | 0:00.89 | 1949436 | 0 |
| AspisRR150SelectionEvidence | rr-r150-selection-evidence-7 | 0 | 0:00.92 | 1946192 | 0 |
| AspisRR150Stable | rr-r150-stable-3 | 0 | 0:01.03 | 1952096 | 0 |

The largest peak RSS over all attempts was 1989404 KiB.
The record contains no command lines, launcher/limits output, raw output
dumps, or collector scripts. Compilation stopped after the one final audit;
subsequent receipt/landing edits do not change Lean and require no replay.


## Landing review

The lead's review_landing.py review of HEAD `bbd7a94bf231f3a3b27b212e9a6701f04580b1d0` against
origin/future-version `7ca75add49756c66e624738ffb02ed456f7146f1` exits 0. Short result:
RR-LEAN-ROUND150-LANDING.json. All nine committed Lean hashes have clean
X20 exit-0 receipts; no successful disallowed axiom, forbidden identifier,
unsound construct, raised limit, outside path, or trial-merge conflict is
reported. The only existing-file change is the requested master-record
append. This landing-evidence update changes no Lean source and does not
warrant another compile. All claims remain MODEL and partial as stated
above. Obligation 12 stays OPEN. Status: target not yet established.
