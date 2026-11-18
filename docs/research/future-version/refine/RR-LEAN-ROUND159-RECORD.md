# Round 159 — CollisionTarget on the END experiment

Consumer: **RR_end_one**. **CollisionTarget is proved on exactly the END
experiment**, and so is AverageCollisionTarget. The explicit replacement is

```text
eps_collision(Q) = 6 * Q^2 / |State| = 6 * Q^2 / 256^32.
```

The new RR_end_one_collision has four epsilon parameters. No existing
premise, event, experiment, theorem or earlier round source was changed.
This is a model result; the overall security target remains open.

## 1. Exact event and experiment

AspisRR159Collision.lean:29, collision_log_law, proves the equality

```text
mass T (Round56.Collision iv Q)
  = lazyMean (erase T) emptyTable
      (fun r => if BinCombinedMerkleCollision.Coll iv Q r then 1 else 0).
```

There are no Prop hypotheses. T is any instrumented trace with the END
outcome type, so this includes the exact lazy byte-string oracle campaign
with its terminal dV_aspisR33 verifier, every honest call, sampler query,
adversary query, cache hit, early exit and adaptive continuation.
Round56.Collision is definitionally the existing Coll on the observation's
run projection (AspisRR56SemanticEvents.lean:147). Round56.collision_actual
(:152) identifies it pointwise with eval H (erase T).
Round154.materialized_score (AspisRR154Mass.lean:65) transports every score
of that projection under the same lazyMean; collision_log_law applies it.
Neither acceptance conditioning nor an event inclusion replaces this equality.

The candidate already has the required experiment: BinCombinedMerkleCollision.mass
is quantified over Program Bytes State O, uses lazyMean with emptyTable, and
requires exactly the universal first-read budget on eval H p. Its address
space is unrestricted byte strings. Only State is finite; no finite full-table
law, finite address support, independent session oracle, or new transport
hypothesis is used. The new transport is instrumentation erasure, not a
change of oracle law. The table's memoization and the terminal verifier's
reads are retained.

AspisRR159Collision.lean:17 defines collisionEps using |State|. Theorems
collisionEps_eq_kappa (:19) and collisionEps_formula (:24) prove equality
with the existing kappa and its 256^32 expression, using state_card.
They have no Prop hypotheses. The constant 6 comes from the existing five
parsed target maps together with the initial-state/previous-output charge.
No alternative collision notion or replacement query budget is introduced.

## 2. General target, average, and consumer corollary

AspisRR159Collision.lean:38, collision_target, has the full statement

```lean
theorem collision_target (T : Trace SRun (Outcome × Bool)) (iv : State) (Q : Nat)
    (budget : ∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) :
    CollisionTarget T iv Q (collisionEps Q)
```

Its ONLY Prop hypothesis is budget, already a premise of RR_end and
RR_end_one. Q counts first reads of the whole campaign, including the
terminal verifier. It is the very same Q in the consumer Collision event
and in the candidate mass theorem. No honest-provider, classification,
selected-owner or collision-exclusion premise is needed for this target.
The proof applies collision_log_law, collisionEps_eq_kappa and the existing
BinCombinedMerkleCollision.mass to erase T.

AspisRR159Collision.lean:45, average_collision_target, states

```lean
theorem average_collision_target {Tape : Type} [Fintype Tape] [Nonempty Tape]
    (T : Tape → Trace SRun (Outcome × Bool)) (iv : State) (Q : Nat)
    (budget : ∀ t H, firstReads emptyTable (eval H (erase (T t))).1 ≤ Q) :
    AverageCollisionTarget T iv Q (collisionEps Q)
```

The typeclass premises supply exactly the existing outer finite uniform
tape mean. The only Prop hypothesis is the existing per-tape universal Q
budget. Monotonicity and the mean of a constant give the same expression,
without a tape-count or session factor. Tape may steer the entire campaign.

AspisRR159End.lean:17, RR_end_one_collision, applies the unchanged
Round156.RR_end_one, deriving its CollisionTarget from budget. Its conclusion is

```text
weakMass(erase T) <= mass(FreshKS)
  + (Q_H + Q_S + 1111) * C(264,22)/C(262144,22)
  + eps_missing + 6*Q^2/|State| + eps_duplicate + eps_outside + eps_reuse.
```

T is exactly the experiment/game expression in RR_end_one, with the same
sample, code, tapes, adversary, decoder, empty table and terminal verifier.
Before: five epsilon data parameters and five event-target hypotheses.
After: four epsilon data parameters and four event-target hypotheses, with
the removed collision hypothesis proved from the unchanged Q budget.
All quantifiers, carriers, other failure events and oracle/tape laws are retained.

Every retained Prop hypothesis, and its justification:

| Hypothesis | Reason retained |
| --- | --- |
| ChronologicalProviderFixed n c code | Existing RR_end_one provider premise. |
| ConditionalTableLawFixed (Round47.simulator runs) n code | Existing simulator-family joint law. |
| Round71.SourceOpeningBudget code | Existing source-opening envelope. |
| For every H, HonestRunsClassified code (run H T).2.2.2 | Existing whole-run classification, including InstancePerCall. |
| For every H, firstReads emptyTable (eval H (erase T)).1 <= Q | Existing first-read budget; discharges CollisionTarget. |
| For every H, outcome.hashCalls <= Q_H | Existing adversary hash budget. |
| For every H, samplerReads H T = Q_S | Existing sampler total. |
| MissingTarget T D eps_missing | Unchanged remaining event target. |
| DuplicateTarget T eps_duplicate | Unchanged remaining event target. |
| OutsideTarget T D eps_outside | Unchanged remaining event target. |
| ReuseTarget T D eps_reuse | Unchanged remaining event target. |

No selected-owner bound is added: RR_end_one continues deriving k<=1 from
its existing classified, structured campaign premises. No trust-row or
platform-width hypothesis enters these new theorems.

Full statements of ALL eight new theorems, with source file:line, are in
RR-LEAN-ROUND159-STATEMENTS.md. Formula/equality theorems establish only
identification; target theorems establish the model collision estimate;
the corollary establishes the conditional model END bound. None is a
source-to-model refinement or a claim about the real program.

## 3. Positive-mass non-vacuity on the same Round 158 satisfier

AspisRR159Nonvacuity.lean:18, collision_nonvacuity, has no Prop hypotheses.
For every decoder D it proves, on Round158.T D itself, with iv=0 and
Q=1049838,

```text
0 < collision mass,
(1 / 256^32)^1049838 <= collision mass <= 6 * 1049838^2 / 256^32.
```

The lower bound and positivity reuse Round158.collision_mass_bounds and
delta_positive. The upper bound is a fresh application of collision_target
to Round158.budget, followed by the symbolic formula and numerical_Q.
The campaign is unchanged: indexed height-18 tree, position-distinct salts,
two distinct attempts, one adversary hash call, selected verifier owner
with k=1, and the fixed new-statement accepting submission. Its collision
mass is positive in the original initial-state arm; no zero-mass substitute
or freshly selected oracle law is used.

AspisRR159Nonvacuity.lean:32, END_nonvacuity, also has no Prop hypotheses.
It applies RR_end_one_collision with all structural premises proved by the
same earlier campaign, and eps_missing=1, eps_duplicate=0, eps_outside=1,
eps_reuse=1. Its result is

```text
weakMass(erase (Round158.T D))
  <= 1114*C(264,22)/C(262144,22) + 3 + 6*1049838^2/256^32.
```

The fresh-root mass remains exactly zero for this satisfier, as previously
proved; the general corollary retains it. Positive accepted-residual mass
is not claimed. The other four general targets are not proved here.

## 4. Evidence and scope

Merged origin/future-version first, fast-forward to e61f65350b6.
Every new source was committed at 84461213ad332ac8ad3aec197d4485d3b845b90a
before its compile. RR-LEAN-ROUND159-RECEIPTS.json records the exact source
sha256 and revision, target, attempt, exit, wall time, peak RSS, swap,
cgroup cap, complete printed axiom output and ordered relative LEAN_PATH.
The committed RR-LEAN-ROUND159-LEAN-PATH.txt has sha256
42bbb249e1a89688914bf9005ad111edc47372fbec5079cfe820fb48b7160614.

| Module | Attempt | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | --- | --- | --- | --- |
| AspisRR159Collision.lean | rr-r159-collision-1 | 0 | 0:01.45 | 4362432 | 0 |
| AspisRR159End.lean | rr-r159-end-1 | 0 | 0:01.42 | 4357976 | 0 |
| AspisRR159Nonvacuity.lean | rr-r159-nonvacuity-1 | 0 | 0:01.53 | 4446700 | 0 |

All eight #print axioms outputs are exactly
[propext, Classical.choice, Quot.sound]. No emission external is used.
Each first attempt succeeded. Smallest new module, then consumer bridge,
then non-vacuity were compiled sequentially, one capped scope at a time.
Every launch checked HOLD. MemoryHigh=6GiB, MemoryMax=8GiB,
MemorySwapMax=0. No resource kill, cap increase or missing object occurred.
X20 read-only dependencies and the lane's existing X20 overlay were reused
by reference. No unchanged compile, full manifest, package, Rust, Aeneas,
or SBF replay ran. Mac free space was checked before each commit and merge,
always above 5GiB.

Reused evidence: RR-LEAN-ROUND154-RECEIPTS.json, rr-r154-mass-2
(materialized_score), and RR-LEAN-ROUND158-RECEIPTS.json,
rr-r158-budgets-2, rr-r158-masses-2 and rr-r158-end-4, for the unchanged
satisfier, budget, positivity and formula instance. Earlier definitions and
BinCombinedMerkleCollision.mass retain their existing dependency evidence;
this round claims no new replay of those modules.

Established: the first of the five general END event-mass targets, fixed
and averaged, with its explicit formula; the four-epsilon consumer
corollary; positive-mass evaluation on the existing real-shaped satisfier.
Added assumptions: none. Discharged: CollisionTarget and its averaged
form from the existing Q budget. All remaining premises are unchanged.

Out of scope: the other four targets; transports C and D for obligation 12;
the real program; any bit figure. Still open: their structural/source
attachments, MissingLabelSHA2 routing, FreshKS estimate and simulator-to-real
step. Next deliverable: a remaining event target on this same END experiment.

Status: target not yet established.

landing check exits 0
