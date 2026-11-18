# Round 148 — actual-game bound under address-only invariance off Alias

MODEL result for abstract programs in round146's actual memoised game.
The same one-alphabet right-hand side W*B/(|A|-W) plus ONE fresh
Alias-or-PreAny union mass is established with AddressOnlyOffAlias.
The two-alphabet right-hand side is
W1*B1/(|A|-W1) + W2*B2/(|K|-W2) plus that SAME union mass.
No Alias is charged separately. No additional program premise was added.
Obligation 12 stays OPEN. Status: target not yet established.

## Provenance and scope

Merged origin/future-version first, merge `b271390a9d37f3e3cb994cf35d7b1aea5a4977bb`. Read the full repository AGENTS rules, the round147 lead
review including THE LIMIT, round147's record and Lean files, round146's
definitions, and RR-FRESHTAPE-NOTES.txt and
RR-ATTACHMENT-NOTES-20261118.txt in the lead infra directory. Those notes
were read-only and are not committed. The latter's entropy alphabet,
carrier-selection and refusal/attachment caveats are not discharged here.
No Rust, emitted source, library, round139–147 file or existing definition
was changed. The only existing record change is the requested append to
RR-LEAN-20261116.md. All other files are new. No key or fund operation.
Disk checks immediately preceded every commit, including the merge; all
showed more than 5 GiB free.

## Before and after: structural condition

Before: Round147.AddressOnly compared every pair of equal-rest coin/tape
inputs, including Alias inputs. After: Round148.AddressOnlyOffAlias
requires the SAME five observations to agree only when BOTH fresh runs
have no round146 Alias: publication, successful ask count, shared-classification
sequence, non-carrier logged answers, and original-mode sequence. The
independent clause that every designated tape carrier is actually consumed
remains universal, including Alias tapes. Discarded CACHE/MEMO/shared slots
are not promoted to carriers. No suffix, Hit or probability appears in
the predicate. Alias is the existing structural non-shared renewal-collision
test, with no change to the interpreter, its modes, event or sampling law.

Why both: no-Alias on the first alone still compares a safe run with an
Alias run. Equal-rest comparison is symmetric, so swapping inputs forces
those observations to agree with every Alias input whenever the rest has
one safe input. The ORIGINAL fixture's safe/alias pair has different slot5
CACHE answers; that form would still reject it. Both-safe is enough for
the proof, without asserting any invariance across the discarded branch.
addressOnly_implies_offAlias proves the old condition implies the new one;
all other hypotheses and the final conclusion are unchanged. Thus round147's
actual-game theorem is a special case. Original.strict_weakening proves
this is a genuine strict weakening on the literal original program.

## Proof route and single charge

No idealised interpreter is needed. For each fixed rest choose one safe
carrier block if one exists, otherwise an arbitrary block. This choice is
internal to the proof and does not change the product-uniform sampling law.
The no-Alias branch has the representative's publication; hence its entire
programmed suffix evaluation, log and result, is the same. In a rest with
no safe block the safe-event indicator is identically zero. Apply round141's
unchanged window guessing theorem to the predicate
`no Alias AND Hidden` along this fixed representative suffix. The map follows
from the original whole-Hidden map, and the window budget is the original
budget at the representative. This bounds the UNCONDITIONAL safe-event
mass; no posterior uniformity or division by the probability of safety is
asserted. The same argument over the product of two carrier blocks gives
the two-alphabet form.

cached_hidden_le retains `no Alias AND Hit` on the safe branch of the
accepted round147 pointwise replacement, before the Bad union is paid.
On Bad its indicator pays at most 1; off Bad no Alias follows immediately.
actual_hidden_transfer averages this inequality using the accepted
retained-prefix sampling law. Then the explicit placement equivalence and
safe guessing bound give actual_hidden_bound and actual_hidden_two_kind_bound.
Alias appears only inside Bad = Alias OR PreAny. A second Alias indicator
is never introduced. This replaces the suggested idealised-run route with
a safe representative argument on exactly the original runs.

## ORIGINAL fixture acceptance test

All operations, publication, det, prefix, suffix, carrier positions and
window map are imported from AspisRR147FixtureObstruction, namespace
Round147.Original. No richer round147.Fixture publication is substituted.
The three carriers are the seed coin, hidden label u2, and hidden leaf
answer u4; slots are {2,4}. Rest retains the baseline and the seven other
slots of the nine-slot tape, including all discarded slots.

alias_formula proves Alias iff u1=u2 on EVERY tape. equal_labels_alias
therefore proves that the original equal-label obstruction tape is Alias.
Off Alias slot5's CACHE answer is u3; on Alias it may be u4. This is the
only previously offending logged answer; publication and mode selection
use rest coordinates. address_only_off_alias checks every conjunct and
carrier consumption for this original program.

packing is an actual equivalence
`(Rest × (Fin 3 → Fin 8)) ≃ (coins × (baseline × Fin9 tape))`.
Its inverse explicitly separates seed,u2,u4 and the other seven slots;
sampling_law holds for ALL rational tests, not just the failure event.
bound_instance applies the new FINAL theorem with Valid, Bounded9,
Coverage, baseline projection, SameRest, AddressOnlyOffAlias, whole-Hidden
map, budget and range all discharged. joint_satisfier gathers these
premise families and the computed masses on this SAME program. The packing
and baseline projection are explicit data/proofs in bound_instance.

Exact results: actual_hidden mass = 1/8; guessing term = 3/7 (B=3,W=1,
|A|=8); fresh Bad mass = 11/32; total = 173/224; 1/8 <= 173/224.
actual_score proves the actual event iff seed=0 for EVERY baseline.
bad_formula reduces the union to u1=u2 OR u1=prefixAnswer OR
u2=prefixAnswer. Only the resulting tiny scalar sums are evaluated; no
oracle-function space is enumerated. These are fixture masses, not release
constants and not general bounds on Alias or PreAny.

## Violators

- Publishing a label: the literal round147 publishing program is non-Alias
  on every tape (publishing_safe), yet fails AddressOnlyOffAlias by its
  publication. The accepted publishing_mass is reused: Hit mass1 > 1/3.
- Mode chosen from a carrier: the literal round147 program has no Alias
  (mode_safe); its original CACHE/MEMO sequences differ on equal-rest safe
  inputs (mode_offAlias). Accepted mode_mass is reused: Hit1 > 1/7.
- Public constant source: public_map is unchanged and still refutes the
  whole-Hidden carrier map. Accepted public_mass is reused: Hit1 > 1/7.
- det naming an unread address: unread_coverage is unchanged and still
  refutes Coverage; unread_mass is the accepted difference mass1.
  These two failed premises are independent of either address-only predicate.
- New leaf-answer publication: leafLeak reads a leaf ANSWER a, then reads
  a parent at the distinctly tagged address inr(a), and publishes a.
  leak_safe proves no Alias on EVERY tape; leaf_answer_offAlias uses two
  equal-rest safe tapes with different a. The determined leaf is a real
  read with the published value; the parent is Hidden. leaf_answer_other
  proves Valid, Bounded2, Coverage, the one-carrier window map and one-window
  budget. leaf_answer_mass gives programmed Hit1, Bad0 with an empty prefix,
  and 1 > 1/7+0. Thus weakening the Alias branch does not admit this
  non-aliasing carrier publication. Its independent carrier is tape0;
  the other slot remains in rest. This is not an unread-det or public-source
  obstruction in disguise.

The frozen audit rechecks the new rejection theorems and imported exact
violator mass/coverage/map results without recompiling unchanged sources.

## Every hypothesis and statement inventory

RR-LEAN-ROUND148-STATEMENTS.md gives every full declaration with its exact
repository-relative file:line and source hash. All new results are MODEL
lemmas, not emitted-source helpers, refinements or endpoint claims.

- AddressOnlyOffAlias: SameRest and both no-Alias tests restrict the pairs
  compared; consumed-carrier clause is unchanged. This is the requested
  structural program condition, not a probability or suffix assumption.
- representative_safe: existence of a safe input is the lemma's exact
  domain; choice proves a representative is safe, not the desired bound.
- fresh_hit_bound: finite rest V, normalized nonnegative rational weights;
  finite nonempty answer A with equality; carrier placement inputs and
  SameRest at fixed rest; AddressOnlyOffAlias; whole-Hidden window map;
  programmed suffix window budget; W<|A|. Baseline and suffix retained state
  depend on rest only. These are precisely the old guessing premises with
  the weaker address-only condition and a safe-event conclusion.
- two_kind_window_bound: two independent blocks in finite nonempty A and K;
  SameRest for the pair; AddressOnlyOffAlias; map to either carrier kind;
  separate W1/W2 budgets and ranges. No relation between alphabet sizes.
- cached_hidden_le: Coverage, exactly the accepted determined-read premise.
  Prefix, post, program, tape and baseline are arbitrary data. No no-Alias
  assumption is taken; that event remains in the statement's indicator.
- actual_hidden_transfer: finite addresses, finite nonempty answers,
  Bounded n, Valid emptySeen and Coverage for every baseline. These are the
  accepted law/replacement hypotheses, unchanged. The prefix is retained.
- placement_law: finite carriers and the explicit equivalence e, valid for
  all tests. No event-specific law or statistical bound is assumed.
- actual_hidden_bound / actual_hidden_two_kind_bound: finite addresses,
  finite nonempty answer and coin alphabets, finite nonempty rest, bounds
  and validity for every coin input, Coverage for every coin/baseline,
  product equivalence, baseline projection independent of block, SameRest,
  AddressOnlyOffAlias for every rest, whole-Hidden carrier map, suffix
  budget(s), range(s). EXACTLY the round147 families, with only AddressOnly
  replaced. No conclusion-bearing structure, axiom, trust contract or extra
  program precondition occurs.
- Fixture and violator results: concrete definitions and finite types;
  alias_formula, run/mass/whole-conjunction facts have no external Prop
  premise. equal_labels_alias takes precisely equality of the two labels.
  No assumption carries a mass or the inequality being proved.

## Validation and receipts

RR-LEAN-ROUND148-RECEIPTS.json is the SHORT per-attempt evidence: module
path/hash, exact git revision, unique attempt, exit, wall, peak RSS, swap,
cgroup cap, printed axioms, path-list hash and ordered relative LEAN_PATH.
RR-LEAN-ROUND148-LEAN-PATH.txt is the committed path-list, relative to the
lane workspace. Its `../../p0/...` entries deliberately keep the environment
root spelling visible while remaining relative. All attempts used X20 with
the fresh objs-x20 overlay, then the environment-of-record roots by reference.
No object tree was copied and no retired overlay was used.

Each launch checked HOLD and used one capped scope, 8 GiB maximum, 6 GiB
high, zero swap, one Lean worker and the required elaboration settings.
Only one lane scope ran at a time. No memory kill, missing read-only
dependency, large generated recurrence, Rust/Aeneas/SBF gate or uncapped
build occurred. All swaps are zero. All final successful axioms are subsets
of propext, Classical.choice, Quot.sound; no external axiom is involved.
The original round147 and earlier X20 dependency results are reused.

Retained failed attempts are local proof errors (dependent rewrite under a
decidable instance, existential simplification, undeclared type variable,
negation simplification, finite tag separation), plus an incorrect namespace
terminator. One premature bounds launch encountered the then-uncompiled
OWN transfer module; it was not a missing read-only dependency. The transfer
was corrected and compiled before the changed bounds source was retried.
The OffAlias second compile follows a comment correction only; no semantic
definition changed and no unchanged dependent proof was replayed. The
final audit imports the whole frozen closure once after focused targets
are green. No unchanged successful compile or regression was rerun.

Out of scope: bounds on Alias and PreAny; attachment to the concrete client,
Bytes domain and constants; obligations 11 and 13; joins; endpoint. No
16*S_h budget or full-width seed law is attached here. No epsilon12 or
release-security claim. Next: bound the fresh union on the same space and
prove the concrete program/window/carrier/budget attachment.
Status: target not yet established.

## Final exact-source validation

The final import audit rr-r148-audit-1 exits 0; every new module has an
exact-source exit-0 X20 receipt. Seventeen attempts are retained: nine
successes (including the earlier comment version of OffAlias), eight
failures. No successful attempt contains a disallowed axiom. The eight
final modules and all recorded git-source hashes were checked against
committed blobs. Final metrics:

| Module | Attempt | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | ---: | --- | ---: | ---: |
| AspisRR148Audit.lean | rr-r148-audit-1 | 0 | 0:02.32 | 1926876 | 0 |
| AspisRR148Bounds.lean | rr-r148-bounds-3 | 0 | 0:03.00 | 1938076 | 0 |
| AspisRR148Fixture.lean | rr-r148-fixture-1 | 0 | 0:03.65 | 1951964 | 0 |
| AspisRR148Hit.lean | rr-r148-hit-3 | 0 | 0:03.66 | 1941724 | 0 |
| AspisRR148Joint.lean | rr-r148-joint-1 | 0 | 0:27.60 | 2007864 | 0 |
| AspisRR148OffAlias.lean | rr-r148-offalias-2 | 0 | 0:02.36 | 1930240 | 0 |
| AspisRR148Transfer.lean | rr-r148-transfer-3 | 0 | 0:03.21 | 1936020 | 0 |
| AspisRR148Violators.lean | rr-r148-violators-3 | 0 | 0:03.22 | 1947792 | 0 |

A second pre-landing merge `c3eef4fa944458e1501728ef0cdf0e3f567f5e22` incorporated only unrelated
upstream work; no round139–148 dependency source changed. No unchanged
compile was repeated after that merge.
Status: target not yet established.

## Reused receipts and landing review

Unchanged dependency evidence is reused from
RR-LEAN-ROUND147-RECEIPTS.json: rr-r147-programmed-2, rr-r147-hit-2,
rr-r147-actual-5, rr-r147-bounds-6, rr-r147-obstruction-2 and
rr-r147-violators-3. The final round146 chain is recorded in
RR-LEAN-ROUND146-RECEIPTS.json. These imports were not recompiled.

Landing review of `2db6f780c5a058ace6f293cda11666cfdd73cb78` against
`d133814a055798c1c156064a0ac24a75a218f9ea` exits 0. The short result is
RR-LEAN-ROUND148-LANDING.json. It reports eight of eight clean X20 source
compiles, all source hashes matched, no successful disallowed axioms, no
unsound constructs, no raised limits, no personal identifiers and no
outside paths. The only non-additive change is the authorized master-record
append. The trial merge is conflict-free. No Pool/X21 credit is claimed.
This final evidence commit changes no Lean source and needs no new compile.
Status: target not yet established.
