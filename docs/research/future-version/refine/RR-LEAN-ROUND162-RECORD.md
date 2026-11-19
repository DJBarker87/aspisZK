# Round 162 — accepted reuse through Merkle binding

Consumer: **Round159.RR_end_one_collision**. **On the END experiment, the
accepted-reuse target and a two-epsilon END bound are proved under
FreshSaltInventory alone, beyond the unchanged END premises.** The original
Round154.ReuseTarget, which also counts rejected submissions, is **not**
claimed proved. Round56.Reuse does not require a verified opening. The explicit
correction permitted by this round's brief is `AcceptedReuse := accepted ∧
Reuse`; its inclusion in the unchanged residual decomposition is rechecked.
No restriction on submitted bytes is assumed.

The standalone corrected target is

```text
mass(AcceptedReuse) <= C(N,2)/256^32 + 6*Q^2/256^32.
```

The END consumer charges the collision term **once**, and the duplicate term
**once**:

```text
weakMass(erase T) <= mass(FreshKS)
 + (Q_H+Q_S+1111)*C(264,22)/C(262144,22)
 + eps_missing + 6*Q^2/256^32 + C(N,2)/256^32 + eps_outside.
```

Both results have finite outer-tape averaged forms. These are conditional
MODEL results. No real-program refinement or security figure is established.

## Event audit and exact experiment

Read in full: the operating rules and security sections 1–8 of the repository
AGENTS; the lead reviews of rounds 154 and 158–161; RR_end, RR_end_one and
RR_end_one_collision; the five fixed and averaged target Props; round 154
record section 3, including its reuse candidate row; Round56.Reuse;
Round120.reuseAt_owner_duplicate; Round123.ledger_salt_inputs_distinct,
actual_bad_eq_ideal_bad and ledger_seedGuess_bound; and round 160's
FreshSaltInventory and salt_log_law.

All new consumer theorems use exactly

```lean
let T := VisitTrace.experiment D AspisR33.dV_aspisR33
  (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
```

Mass is Round154.mass, the original lazyMean of Round104.materialize T at
emptyTable. The full chronological oracle log, sampler/simulator/adversary
reads, rejected suffixes, terminal verifier, origins and completed calls are
retained. AcceptedReuse is an event intersected with acceptance in this same
probability space; it is not a conditional probability or a new experiment.

The missing checks are visible in Round56.Semantic/Reuse/Candidate/Instance:
Candidate has parseSummed, decoded queries, a kind bound, call lookup and a
reported-root match; Instance adds a completion marker; Reuse adds a parsed
address and a cross-instance first LeafRead. None requires verification of
the supplied Merkle path. AspisRR162Binding.lean:23,
**reuse_ignores_decision**, compiles the exact identity

```lean
Reuse D (log,(o,a),origins,calls) ↔ Reuse D (log,(o,b),origins,calls)
```

for arbitrary Bool values a and b. This is an observation identity, not a
claim that changing an observation produces another END run. It identifies
the absent acceptance check precisely. Round161's compiled END example still
supplies a genuine raw Reuse witness with no duplicate saves; this round
retains that witness in round161_teeth. That example is not asserted to be
off Collision, and it does not refute every positive raw ReuseTarget bound.
No new impossibility claim for the raw birthday-plus-collision bound is made.
The Merkle proof below establishes the explicit accepted alternative, not a
silent renaming of Round154.ReuseTarget or AverageReuseTarget.

## Specific-candidate binding, without a submitted-byte premise

AspisRR162Binding.lean:32, **accepted_candidate_linkage**, is on END and
quantifies over **every** Candidate and Instance, hence the exact candidate
bound by a Reuse witness. With the existing honest classification/provider/
joint-law premises, the first-read budget, acceptance and no Collision, its
conclusion is

```lean
∀ pos, pos < 22 → ∃ l,
  Round67.HonestSave (run H T).2.2.2 t l ∧
  l.instanceId = id ∧ l.address = leaf p kind pos
```

The tree t and instance id are those of the supplied candidate's completion
marker. The proof does not switch to another instance with an equal root.

The existing honest-code well-formedness clause supplies the actual valid
TreeBuild for that marker. Round50.operational_shared_log, using the existing
provider and simulator joint law, embeds that build's reads into the END log.
Round51.accepted_paths derives checked paths and their exact recorded leaf
inputs from the actual terminal verifier. The terminal parse equals the
candidate parse by preservation of the campaign outcome and uniqueness of
parseSummed. AspisOneTx.leaf_fields_summed identifies the parsed address with
the hashed leaf input, including tag, payload and salt.

Round55.build_alignment then authenticates that input against the chosen
build. Its root-to-leaf argument compares only recorded oracle inputs:
distinct inputs with equal answers yield the existing Collision event;
leaf/node domain separation also handles unequal heights. Round55's route
and Round50.covered_leaf_receipt yield the actual same-instance honest save.
No large concrete tree is reduced. No parsed-leaf inventory is a hypothesis.

AspisRR162Binding.lean:94, **accepted_reuse_included_duplicate**, combines this
save with the other-instance LeafRead in ReuseAt. Round120.leafRead_save gives
the second honest save; unequal instance ids imply unequal logical
coordinates, while the addresses are equal. Thus

```text
AcceptedReuse and not Collision imply DuplicateHonestLeaf.
```

The binding proof itself needs no salt law. FreshSaltInventory is used only
when bounding the resulting duplicate event.

## Targets, residual inclusion and collision accounting

AspisRR162Mass.lean:19 defines **AcceptedReuseTarget** expressly as a new
corrected target, without editing the original target definition. :24,
**accepted_reuse_mass_le**, integrates the pointwise inclusion on the original
materialized END observation:

```text
mass(AcceptedReuse) <= mass(DuplicateHonestLeaf) + mass(Collision).
```

:50, **accepted_reuse_target**, composes it with Round160.duplicate_target and
Round159.collision_target, giving C(N,2)/256^32 + 6*Q^2/256^32 under the single
additional structural requirement FreshSaltInventory. :106,
**average_accepted_reuse_target**, gives the same formula under the original
finite nonempty outer mean, with the requirements for every tape.

The salt law is derived, not assumed: Round160.duplicate_target depends on
salt_vector_domination and salt_log_law, which pre-sample the same oracle at
the injective derivation addresses and preserve the adaptive remainder.
N is a census of saved logical coordinates over the whole campaign. There
is no conversion to sessions, attempts, nonces or 16*S_h. The older Round123
seed-guess hop is not instantiated; it does not supply the missing checked
path and is unnecessary for this explicit fixed-address census.

AspisRR162Mass.lean:72, **reused_mass_composition**, rechecks the consumer:

```text
mass(ReusedAccept) <= mass(acceptedResidual) + mass(MissingLabelSHA2)
                   + mass(Collision) + mass(DuplicateHonestLeaf) + mass(Outside2).
```

ReusedAccept supplies acceptance. Off Collision and Duplicate, any raw Reuse
witness would contradict accepted_reuse_included_duplicate. Consequently the
observation is in the **unchanged** Round117.acceptedResidual whenever the
other charged events are absent. In particular the residual's existing
`not Reuse` conjunct is proved, not removed or assumed.

This integration uses neither an additional reuse charge nor a second
collision charge. Although the standalone corrected target has two summands,
it is not added wholesale to the old five-target union. Both accepted reuse
and the original duplicate event are covered by the same existing union of
Duplicate and Collision.

AspisRR162End.lean:19, **residual_bound_one**, specializes the unchanged
Round119 residual estimate at K=1, using exactly Round156.k_le_one and its
existing structured-save/InstancePerCall argument. :56,
**RR_end_one_collision_charged**, combines that estimate, the rechecked union
and the same KSDomain.rr_failure_root_mass endpoint, with only MissingTarget,
DuplicateTarget and OutsideTarget still supplied as targets. :92,
**RR_end_one_collision_duplicate_reuse**, derives DuplicateTarget from
FreshSaltInventory and leaves only eps_missing and eps_outside. Its formula
is the one at the start of this record.

This is a stronger companion corollary at RR_end_one_collision's endpoint,
proved by re-integrating its unchanged residual estimate. It is not a claim
to instantiate the old theorem's raw ReuseTarget premise. No premise or
earlier theorem was edited. AspisRR162Average.lean:18,
**RR_end_average_collision_duplicate_reuse**, proves the corresponding
averaged END formula. Missing/Outside are averaged targets; the structural
requirements and budgets are pointwise for every outer tape.

## Hypotheses and scope of every result

RR-LEAN-ROUND162-STATEMENTS.md gives every new definition and theorem's **full
statement**, source hash and file:line. The final compiled #check statements
and #print axioms are retained in RR-LEAN-ROUND162-RECEIPTS.json, attempt
rr-r162-audit-1. All new results are model theorems or model identities;
none is an emitted source-helper refinement or a real-program theorem.

| Results | Every Prop requirement and justification | What is not established |
| --- | --- | --- |
| reuse_ignores_decision | None; D/log/outcome/origins/calls/Bools are data. | No second END execution is constructed by flipping a Bool. |
| accepted_candidate_linkage | Existing ChronologicalProviderFixed and ConditionalTableLawFixed for Round47.simulator runs; HonestRunsClassified on this execution; its first-read bound Q; acceptance and no Collision; Candidate, Instance and pos<22 are the event constituents being analyzed. All are named in the brief or inherited END requirements. | Raw rejected-path linkage and source attachment. |
| accepted_reuse_included_duplicate | Same existing provider/law/classification/Q requirements; AcceptedReuse and no Collision are pointwise event arguments. | No probabilistic claim without a salt inventory. |
| accepted_reuse_mass_le; reused_mass_composition | Existing provider/law and universal honest classification/Q budget. coins is unchanged data in the latter. | Raw ReuseTarget or a real-client law. |
| accepted_reuse_target | Previous requirements plus exactly Round160.FreshSaltInventory, named by this brief. | Original ReuseTarget on rejected submissions. |
| residual_bound_one; RR_end_one_collision_charged | Original provider, simulator joint law, SourceOpeningBudget, universal HonestRunsClassified, first-read bound Q, hash bound Q_H, exact sampler total Q_S. The charged corollary also takes unchanged MissingTarget, DuplicateTarget and OutsideTarget. | Any attachment of those original premises or remaining targets. |
| RR_end_one_collision_duplicate_reuse | Same original structural premises and budgets; unchanged MissingTarget and OutsideTarget; FreshSaltInventory replaces the duplicate target. There is no global acceptance premise or submitted-byte condition. | FreshKS estimate, salt/source attachment and real-program claim. |
| averaged results | The corresponding requirements for each tape, Fintype Tape and Nonempty Tape; averaged Missing/Outside targets for the END corollary. | No independence between tapes/calls or changed oracle law. |
| indexed_campaign_fails_fresh_inventory; round161_teeth; round158_accepted_reuse; round158_END | No Prop hypotheses. input, D, N, address, coord and coins are data. Existing proved fixture facts are reused. | No fresh-salt structural satisfier is claimed for the deterministic fixture. |

FreshSaltInventory itself is unchanged: addresses are injective; every saved
leaf has a coordinate in coord, salt H(address i), and a read at that input
in the run. It constrains honest saving/sampling, not the adversary's
submission. No additional structure, class, probability law, platform-width
hypothesis, trust axiom or emitted-external contract is introduced.

## Teeth and the round158 satisfier correction

AspisRR162Teeth.lean:47, **round161_teeth**, retains round161's actual END Reuse
witness and no-duplicate fact and proves that its campaign violates the new
FreshSaltInventory premise, for **every** N, address and coord. The original
END premises remain proved by the reused round158 campaign lemmas. Nothing
about that witness's acceptance is inferred from raw Reuse.

The stronger result :25, **indexed_campaign_fails_fresh_inventory**, proves
this failure for **any submitted input** on Round158.campaign. At the
constant-zero oracle, the second call still honestly saves its position-zero
leaf with salt byte 3 equal to one. FreshSaltInventory would identify its
salt with some answer of that same constant-zero oracle, whose byte 3 is
zero. This is a symbolic first-leaf argument, not normalization of the
height-18 tree. Thus the unchanged round158 fixture cannot be a structural
satisfier of FreshSaltInventory. This corrects any reading of earlier
"meets it" statements as asserting that attachment; the earlier records
only established numerical bounds for deterministic indexed salts.

The brief's literal request that the unchanged round158 satisfier meet that
structural premise is therefore false. The compiled counterexample is kept,
and the numerical and consumer tests continue, as the ruling requires:

- :59, **round158_accepted_reuse**, proves the unchanged accepting campaign
  meets the corrected target formula. Its duplicate mass is zero; the
  binding inclusion and collision estimate give the bound on that same
  campaign. No freshness premise is supplied for the fixture.
- :70, **round158_END**, proves the corrected END numerical conclusion,
  using the fixture's already proved duplicate target through
  RR_end_one_collision_charged, with eps_missing=eps_outside=1 and one
  birthday term. It retains the existing strictly positive acceptance,
  reused-accept mass and selected cut; their earlier proofs are unchanged.

A real-shaped campaign jointly satisfying FreshSaltInventory and all END
premises is not exhibited here. The requirement remains an explicit honest
source attachment. Neither fixture is presented as evidence of that joint
satisfiability.

## Validation and evidence

Work started at 37db1fcb5fc. origin/future-version at 243f8dfca09 was merged
before the final audit (merge 2800a44e8c0); it only lands the already present
round161 tree. The merge changes no source or environment used by the focused
compiles. All source was committed before each focused compile. The final
audit at 7f0cb80769c checks the exact resulting dependency closure.

Every compile checked HOLD before launch and used one capped scope at a time:

```text
FV_CAP_G=8 bash ../../fv_slot.sh ATTEMPT 180 bash rr149-lean.sh MODULE
lean -j1 -M7000 -DElab.async=false -o objs-x20/MODULE.olean.new src/MODULE.lean
```

The existing lane X20 overlay was reused, followed by the read-only rebuild
roots; no old overlay or copied object tree was used. The complete ordered
path is RR-LEAN-ROUND162-LEAN-PATH.txt, sha256
`d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0`.
The lane footprint was 162 MiB, below 3 GB. MemoryHigh=6 GiB,
MemoryMax=8 GiB, MemorySwapMax=0; every receipt retains the admission snapshot
and cgroup limits. No memory failure, raised cap, heavyweight generation,
package replay or unchanged regression occurred.

RR-LEAN-ROUND162-RECEIPTS.json records all ten attempts with exact target,
command, source revision/hash, exit status, wall time, peak RSS, swap, compiler
output and axiom result. Four initial failures were namespace, parse-projection,
local-definition simplification or missing qualification errors; they were
fixed in source before retrying. Their failed diagnostic axiom prints are
not final evidence. The final focused targets and one final audit are:

| Target | Attempt | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | --- | --- | --- | --- |
| AspisRR162Binding.lean | rr-r162-binding-3 | 0 | 0:01.64 | 4366008 | 0 |
| AspisRR162Mass.lean | rr-r162-mass-2 | 0 | 0:02.28 | 4376108 | 0 |
| AspisRR162End.lean | rr-r162-end-2 | 0 | 0:01.62 | 4377016 | 0 |
| AspisRR162Average.lean | rr-r162-average-1 | 0 | 0:01.48 | 4377180 | 0 |
| AspisRR162Teeth.lean | rr-r162-teeth-1 | 0 | 0:01.52 | 4451940 | 0 |
| AspisRR162Audit.lean | rr-r162-audit-1 | 0 | 0:01.47 | 4433744 | 0 |

Every final theorem's #print axioms contains only propext, Classical.choice
and Quot.sound. The audit prints all fifteen full statements and axiom sets.
No emitted external appears. Previous compiler artifacts and round158/161
fixture evidence are reused; no runtime, adversarial or reproducible-build
suite is rerun for this model-only change. Rust and pinned emitted Lean are
unchanged and were not used for a new refinement claim.

Out of scope: MissingTarget, OutsideTarget; transports C and D for obligation
12; the real program; any bit figure. The formulas are stated without a bit
conversion. FreshKS, the original honest-source/wallet attachments,
FreshSaltInventory's client salt/census attachment and the simulator-to-real
step remain open. Original raw ReuseTarget is not established by this round;
its accepted consumer now needs no separate raw reuse estimate. Next concrete
deliverable: attach the honest salt derivation and saved-coordinate census,
and supply the two remaining END target producers on this same experiment.

Status: target not yet established.

Landing review: `python3 review_landing.py HEAD origin/future-version` at
8c53477e658 **exited 0**. RR-LEAN-ROUND162-LANDING.json retains the exact
output and reviewed revision: six of six clean exact-source X20 compiles,
no forbidden source constructs, no raised limits, no identifiers and no
trial-merge conflicts. X21/Pool-dependent credit is not claimed.
