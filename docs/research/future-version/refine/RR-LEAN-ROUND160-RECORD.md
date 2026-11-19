# Round 160 — DuplicateTarget and the missing fresh-salt attachment

Consumer: **RR_end_one_collision**. **DuplicateTarget is not implied by its
unchanged END premises.** A compiled counterexample retains every structural
premise and has duplicate mass 1. On exactly the END experiment we prove the
corrected conditional target and its average from the explicit structural
Prop `FreshSaltInventory`, with

```text
eps_duplicate(N) = C(N,2) / |State| = C(N,2) / 256^32.
```

The salt-law cost is zero under that sufficient attachment. No bound on a
failure to meet the attachment is supplied. N covers the entire campaign's
saved logical coordinates; it is not an asserted session/call/attempt cap.
The general target from END premises alone remains open, and the proposed
small formula without a salt attachment is false.

## Experiment and obstruction

Read in full: the lead reviews of rounds 154, 158 and 159; RR_end,
RR_end_one, the five fixed and averaged target Props; round 154 record
section 3; round 159 collision_log_law; Round67.DuplicateHonestLeaf;
ChronologicalProviderFixed, ConditionalTableLawFixed and JointLaw.
The root operating/security instructions were read completely.

The END experiment is unchanged:

```lean
VisitTrace.experiment D AspisR33.dV_aspisR33
  (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
```

Every mass uses Round154.mass, the lazyMean of Round104.materialize T
from emptyTable, retaining origins, completed invocations, every read and
the terminal verifier. DuplicateHonestLeaf compares distinct
(instance,tree,position) saves with equal unhashed leaf inputs. No event
is replaced and no acceptance conditioning is used.

The provider (AspisRR23Execution.lean:14) requires a positive tape,
chronological log equality, the resulting table and a read bound.
ConditionalTableLawFixed (:22) is JointLaw (AspisRR23Carriers.lean:29):
normalization/nonnegativity and equality of all joint-record tests between
the simulator and the supplied code averaged over its finite tape and lazy
oracle. It matches that code's law; it imposes no salt-generation rule.
Thus neither premise identifies saves with independently sampled salts.

AspisRR160Nonvacuity.lean:27, END_counterexample, proves jointly on the
unchanged Round156.campaign D: provider, conditional law, source opening
budget, universal honest classification, first-read budget, hash budget,
sampler total, the round-159 collision formula, duplicate mass exactly 1,
and failure of DuplicateTarget at C(524288,2)/256^32. No Prop hypotheses.
The older selected-owner bound also remains available in
Round156.joint_satisfier. :21 proves this birthday expression is < 1,
using the symbolic choose-two identity.

:48, salt_transport_counterexample, directly refutes domination of that
campaign mass by the candidate product-vector birthday mean. :66,
round156_fails_fresh_inventory, proves that EVERY choice of reserved
addresses and coordinate map of size 524288 fails the added structural
attachment for that campaign. The failing premise is identified, rather
than changing or weakening any earlier theorem.

## Explicit source attachment and derived law

AspisRR160Duplicate.lean:28 defines the sufficient requirement, in full:

```lean
FreshSaltInventory T N address coord :=
  Function.Injective address ∧
  ∀ H t l, Round67.HonestSave (run H T).2.2.2 t l → ∃ i,
    Round67.coordinate t l = coord i ∧ l.salt = H (address i) ∧
    (address i, H (address i)) ∈ (run H T).1
```

Here address : Fin N → Bytes and
coord : Fin N → CommitmentId × Tree × Nat are fixed before the oracle draw.
The requirement covers EVERY oracle and EVERY completed honest save. It
requires a genuine saved-coordinate census, a link to actual salt answers,
and actual reads. Distinct logical coordinates cannot map to the same
index; injectivity of coord is unnecessary. Multiple saves of one coordinate
are permitted. Unused inventory slots are permitted. EmptyTable makes the
distinct reserved cells initially fresh. Other campaign code may read them;
the proof retains those reads and their correlations without conditioning.

This is source behaviour, not a probability law or event bound assumed in
disguise. It is a sufficient fixed-reserved-input attachment, not a claim
that all correct implementations must have this syntax. Adaptive salt
allocation or a different real salt sampler still needs its own attachment
or proved transport. Nothing identifies the real source with this Prop.

:38, salt_log_law, proves the exact equality

```text
mass T DuplicateHonestLeaf
 = mean_salt lazyMean (materialize T) (install address salt emptyTable)
     (indicator DuplicateHonestLeaf).
```

Its only Prop hypothesis is address injectivity. Round102.presample_distinct
proves this for arbitrary adaptive programs, including cache hits, aborted
branches and arbitrary query order; the background oracle and full suffix
remain inside the same lazyMean. It is not an independent-session oracle.

:49, salt_vector_domination, derives

```text
mass T DuplicateHonestLeaf
 <= mean_(salt : Fin N → State) indicator(exists i<j, salt i = salt j).
```

Its only Prop hypothesis is FreshSaltInventory. Under a preinstalled salt
vector, complete_cached/install_at give H(address i)=salt i. The census
assigns a duplicate pair distinct indices; Round124.address_salt gives
equal salts. Round102.lazyMean_bound integrates this pointwise inclusion
against the remaining oracle. This proves the transport; neither the mass
inequality nor equality of laws is assumed.

:86, duplicate_target, then applies Round124.birthday_generic to prove
DuplicateTarget T (duplicateEps N). :19 proves its stated 256^32 formula.
This uses the same pair-counting kernel as round 124 without importing its
unattached 16*S_h inventory cap. Round124.duplicateHonestLeaf_bound is a
product-vector theorem under SaveInventory for every vector, not a campaign
law; the new structural census and pre-sampling are the missing bridge.
No wallet two-call limit or 16*S_h budget is presumed.

:98, average_duplicate_target, proves AverageDuplicateTarget under
FreshSaltInventory for every outer tape. Tape is finite and nonempty as
in the existing average; address and coord may depend on that tape.
Monotonicity gives the same formula, without a tape/session factor.

## Consumer and hypothesis audit

AspisRR160End.lean:17, RR_end_one_collision_duplicate, keeps the exact
experiment and all structural premises of RR_end_one_collision and proves

```text
weakMass(erase T) <= mass(FreshKS)
 + (Q_H+Q_S+1111)*C(264,22)/C(262144,22)
 + eps_missing + 6*Q^2/|State| + C(N,2)/|State|
 + eps_outside + eps_reuse.
```

Three epsilon parameters remain. Before: DuplicateTarget T eps_duplicate
was a target hypothesis. After: that target is DERIVED from the explicitly
ADDED FreshSaltInventory T N address coord, with the fixed birthday formula.
This is a corrected conditional corollary, not removal of the salt-law
attachment from the original END premises. No previous premise or theorem
is edited. The fresh-root term is retained and unbounded in general.

Every retained Prop hypothesis: ChronologicalProviderFixed,
ConditionalTableLawFixed for Round47.simulator runs, SourceOpeningBudget,
universal HonestRunsClassified, universal first-read budget Q, universal
hash budget Q_H, sampler total Q_S, and MissingTarget, OutsideTarget,
ReuseTarget. Each comes unchanged from RR_end_one_collision. The one added
Prop, FreshSaltInventory, is the explicit fresh-salt source attachment
allowed by this round's correction ruling; the counterexample proves it
cannot be inferred from those premises. No trust/platform hypothesis is
added. The averaged target has only its per-tape fresh-salt attachment;
all other new equality/counterexample/fixture theorems have no Prop premise
except salt_log_law's injectivity and salt_vector_domination/duplicate_target's
source requirement. Full statements of every definition and theorem, with
file:line, are in RR-LEAN-ROUND160-STATEMENTS.md.

## Required fixtures and scope

AspisRR160Nonvacuity.lean:76, round158_duplicate, proves the unchanged
Round158.T D has mass 0 and meets the new numerical target. :85 supplies
the constant-family averaged target. :95, round158_END, gives its END
numerical conclusion with the birthday term included. These have no Prop
hypotheses. They reuse the existing deterministic position-distinct salts
and Round159.END_nonvacuity; they do not assert or instantiate the uniform
fresh-salt attachment for this indexed fixture. The original accepting
campaign, selected cut, two calls and positive collision mass are unchanged.

Round156 remains the mass-one test on its own END campaign. It fails both
the proposed small bound and the added fresh-salt requirement, despite
meeting all earlier END structural premises. No universal small-bound
claim from those premises survives this test.

All new results are MODEL theorems, not source-helper refinements or
attachment to the real prover. The fixed-reserved-cell source requirement
is not exhibited by a new full END campaign here. The Round158 numerical
test demonstrates the target is compatible with the existing accepting
satisfier; it is not a witness for that additional uniform-salt premise.

Out of scope: MissingTarget, ReuseTarget, OutsideTarget; transports C and D
for obligation 12; the real program; any bit figure. The FreshKS estimate,
simulator-to-real step, real salt sampling/nonce/census and attempt budget
attachments remain open. The formula is not converted into bits.

## Validation and receipts

Fetched and merged origin/future-version before proof work; it was already
up to date at that point. The later round-159 landing merge f4493828a8b
was reconciled before this record; no Lean source changed in that merge.
Each new source was committed before its focused X20 compile. No earlier
round file was edited; the campaign log is appended below Round 159.

RR-LEAN-ROUND160-RECEIPTS.json records every attempt: module and source
sha256, revision, attempt, exit, wall time, peak RSS, swap, cgroup cap,
printed axioms, path-list hash and ordered relative LEAN_PATH.
RR-LEAN-ROUND160-LEAN-PATH.txt sha256:
42bbb249e1a89688914bf9005ad111edc47372fbec5079cfe820fb48b7160614.

| Attempt | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | --- | --- | --- |
| rr-r160-duplicate-1 | 1 | 0:14.07 | 4362012 | 0 |
| rr-r160-duplicate-2 | 1 | 0:13.78 | 4361768 | 0 |
| rr-r160-duplicate-3 | 1 | 0:13.66 | 4361744 | 0 |
| rr-r160-duplicate-4 | 1 | 0:01.59 | 4365288 | 0 |
| rr-r160-duplicate-5 | 0 | 0:01.61 | 4375068 | 0 |
| rr-r160-end-1 | 0 | 0:01.40 | 4361960 | 0 |
| rr-r160-nonvacuity-1 | 1 | 0:01.63 | 4441764 | 0 |
| rr-r160-nonvacuity-2 | 0 | 0:01.65 | 4451728 | 0 |

Final clean targets: AspisRR160Duplicate.lean (rr-r160-duplicate-5),
AspisRR160End.lean (rr-r160-end-1), AspisRR160Nonvacuity.lean
(rr-r160-nonvacuity-2). Every final #print axioms output contains only
propext, Classical.choice, Quot.sound. No emission external is used.
The failed source revisions are retained in the receipts. Early attempts
fixed oracle-alias simplification, indicator-decision elaboration and
explicit fixture identifications. The birthday step now compares indicator
functions extensionally, matching round 124's proof pattern. No limit was
raised and no memory kill occurred.

Each launch checked HOLD; one capped scope at a time, MemoryHigh=6GiB,
MemoryMax=8GiB, MemorySwapMax=0. The existing X20 overlay and read-only
dependency roots were reused by reference. No unchanged compile, full
manifest replay, package build, Rust, Aeneas or SBF replay ran. Mac disk
free space was checked before every commit, including the merge, above 5GiB.

Reused evidence: RR-LEAN-ROUND159-RECEIPTS.json, rr-r159-collision-1,
rr-r159-end-1 and rr-r159-nonvacuity-1; RR-LEAN-ROUND158-RECEIPTS.json,
rr-r158-structure-3 and rr-r158-end-4; RR-LEAN-ROUND156-RECEIPTS.json,
rr-r156-witness-1 and rr-r156-satisfier-1. Earlier Round102 pre-sampling
and Round124 birthday results retain their existing dependency evidence.

Next deliverable: attach a saved-coordinate census and the actual salt
sampler to the END source, or prove its correct law/transport and any loss.
Obligation 10 is not closed by the conditional theorem.

landing check exits 0

Status: target not yet established.
