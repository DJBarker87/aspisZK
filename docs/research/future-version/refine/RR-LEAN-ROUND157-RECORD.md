Consumer: **RR_end_one**, through RR_end to KSDomain.rr_failure_root_mass.
Answer: **not decided** for the requested real-shaped satisfier: the indexed extension has distinct salts and an actual selected saving-owner verifier cut, but its unchanged submission forces reused-accept and accepted-residual masses to zero. A new-statement, accepting submission on this campaign has not been constructed.

# Round 157 — indexed salts and an actual selected cut

The named narrower shape **indexed tree, reused two-call schedule, unchanged
submission** is proved satisfiable with every END premise. The named shape
**that same submission with positive reused-accept or accepted-residual
mass** is proved impossible by unchanged_submission_obstruction. This is
not an unsatisfiability result for the broader requested shape. Distinct
salts and selection do not themselves imply positive acceptance-event mass.
The remaining nonzero-event requirement is not marked complete.

All results are MODEL mathematics. No earlier theorem or premise changed.
Only new Lean files are introduced; the running lane record receives the
requested Round157 append.

## Construction and exact joins

Read in full: the round155 and156 lead reviews, both round records and their
premise tables, their Lean files, Round95.InstancePerCall/saved_carries,
Round71.k, Round42.savingCalls, Round72.cuts, Round105.Selection/Eligible,
Round110.selector and Round96.selectOwner; the repository security and
formal-proof rules were also read.

The initial lead merge was already current. The final merge includes
origin/future-version at 8b50fba6b6ad928016393774f16ad1cc85ef5682.
Its additional deposit modules change none of the reused round155/156 source dependencies.

The extension retains round156's two-call schedule, Fin1 tapes, sampler,
completed-reply allocator, fixed public input, publication, one adversary
hash, and terminal verifier. It replaces the uniform tree program by an
indexed recursive program. Tree height stays18. Each leaf salt has three
position bytes in coordinates0,1,2 and retains the call byte at coordinate3.
The salts, tree, state space and output law are defined terms, never
enumerated. salt_position proves injectivity for positions below16777216;
actual_saved_meta proves every actual saved position is below262144.
salt_call separates the two actual allocated calls.

The execution join is explicit: indexed_eval identifies the actual asks,
log and root; indexed_valid proves received labels and all child links;
indexed_lookup gives event receipts; indexed_run_wellformed proves the
complete indexed tree; joint_eval reconstructs the same returned run from
the issued log. joint_satisfier in Classified proves the FULL unchanged
universal classifier, including every-read uniqueness, source widths,
height18, structured saves, completed roots and transcript chaining.
published_law derives the complete call distribution from that same
program and current table using round155's finite output law. It includes
private runs, cached/fresh branches, tables, logs, replies and conflicts.
No independent oracle or reply-only law is substituted.

The actual campaign has two classified C1 builds, attempts0/1, real carries
and saves, two opening occurrences per call, two sampler reads and exactly
one adversary hash at the first call's indexed leaf0 address. C2 and folded
builds remain absent. The source-opening predicate requires at most66
occurrences; no claim of22 per tree is made.

distinct_saved_salts proves unequal salt words for every two actual saved
leaves with unequal authorized coordinates, including different positions
inside one tree. no_duplicate proves DuplicateHonestLeaf FALSE for every H.
duplicate_mass gives EXACTLY0 on the consumer's own materialized lazy
experiment; duplicate_target proves DuplicateTarget0 on that same campaign.
These are not annotation-only salt statements.

## Actual selected cut and its limitation

selected_cut proves, for every decoder D and iv, the following existential
with NO Prop hypothesis (full statement in the inventory):

```lean
∃ H j f s,
  (Round72.cuts H (campaign D) [] [])[j]? = some f ∧
  f.origin = .verifier ∧ f.address = queryAddress H ∧
  Round110.selector (Round105.prefixOfCut f) = some s ∧
  Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 = 1 ∧
  (∀ v, (f.address,v) ∉ f.beforeLog)
```

The witness is the first fresh terminal occurrence of Q22 block0, phase64.
query_read proves that this exact input is issued by the actual verifier,
without assuming acceptance. terminal_cut embeds it in the campaign and
identifies its completed inventory and strict prefix. prefix_fresh excludes
both samplers, both full honest logs, the adversary probe and the honest
phase71 squeezes. The latter exclusion uses the existing chain-uniqueness
result off the unchanged collision event. A clean oracle EXISTS by the
existing collision mass bound, the proved global budget and kappa<1; it is
not assumed as a campaign premise.

eligible_cut proves decodeRootAt from the actual recorded chain,
selectOwner from the actual drawn root and literal completion marker, and
PrefixChain from logged non-advance/advance receipts. The selector then
returns some selection. It is not supplied with the current answer or a
future suffix. selected_k_one works for whichever owner the selector
chooses: OwnerAt gives a carried structured id, actual_carries_saves finds
its genuine completion-trace save, and the existing k≤1 theorem makes the
nonempty saving-call set have cardinality1. Thus the old selected-owner
implication is now nonvacuous on this SAME campaign.

This still does not exercise positive acceptance-event mass. The submitted
statement equals the queried public statement, so NewStatement is false
for every H. The submitted stored bytes are[], so the terminal verifier
also rejects for every H, independently. reused_residual_masses proves

```text
mass(ReusedAccept) = 0
mass(acceptedResidual) = 0
```

These are exact consumer masses for every D, iv and coins.
unchanged_submission_obstruction compiles the impossibility of either
being positive for this named submission shape. The corrected
statement established here is indexed_selected_rejecting_satisfier: distinct
salts, zero duplicate mass and a selected saving owner coexist on the
rejecting campaign. It adds no premise. A positive-event satisfier must
supply a new public statement and an accepting stored proof, with the
retained event exclusions for the residual branch. This round does not
construct or prove those additional execution facts. No contradiction
for all possible submissions or all real-shaped campaigns is claimed.

## Every RR_end_one premise on ONE campaign

campaign_satisfier, AspisRR157Satisfier.lean, states the complete conjunction.
The full statement and file:line for EVERY theorem are in
RR-LEAN-ROUND157-STATEMENTS.md (120 theorems).

| Premise | Actual witness, nontrivial scope and limit |
| --- | --- |
| Positive finite tape and ChronologicalProviderFixed | Fin1 and call_provider; indexed actual asks and exact replay log/table on every public/history/oracle. Invalid source-public inputs retain the empty branch. |
| ConditionalTableLawFixed of Round47.simulator callRuns | call_law; normalized complete law of the same program on the same table. No separate chosen simulator law. |
| SourceOpeningBudget | call_sourceBudget; exactly two erased opening occurrences per returned source run, hence2≤66. Both actual calls have openings. |
| Universal HonestRunsClassified | call_classified; complete indexed C1 validity, received labels/links, corrected completed-root clause, structured-save syntax, chain and source-height/read grammar. No C2/folded witness. |
| InstancePerCall on the actual inventory | honest, call_ids, ledger_lengths; both actual calls carry structured identities with attempts0/1. Nonvacuous across calls. No real wallet allocator attachment. |
| firstReads≤Q | budget covers both samplers, both indexed honest calls, the adversary hash and actual terminal verifier. Conservative issued-read upper bound. |
| hashCalls≤Q_H | hash_calls/hashBudget give EXACTLY1, including a cached occurrence. |
| samplerReads=Q_S | samplerTotal gives EXACTLY2. |
| Selected-owner bound of original RR_end | ownerBound retained; selected_cut and selected_k_one now witness equality1 at an actual verifier cut. RR_end_one derives the upper bound from the original classification. |
| MissingTarget, both arms | Indicator mass≤1 on this campaign. Stored[] has no accepted parse; no positive semantic candidate or general missing-label estimate. |
| CollisionTarget, same iv and Q | Indicator mass≤1. The clean oracle used for the cut existential is proved to exist; universal collision exclusion is not claimed. |
| DuplicateTarget | EXACT0 by actual salt/position/attempt joins; FALSE pointwise for DuplicateHonestLeaf. |
| OutsideTarget, including sampler first definitions | Indicator mass≤1; real sampler reads remain in the shared log. No general entropy estimate. |
| ReuseTarget | Indicator mass≤1; actual cross-call identity separation is proved, no general alias/hop estimate. |

Numerical parameters remain n=1, c=524362,
Q=1049838, Q_H=1, Q_S=2, K=1. eps_duplicate=0; the other four eps values=1.
END_instantiated applies the UNCHANGED RR_end_one and proves

```text
weakMass ≤ fresh-root mass + 1114*C(264,22)/C(262144,22) + 4.
```

The residual expression is positive symbolically; its actual residual
EVENT mass is zero. No binomial is evaluated. The distinction is retained.

## Hypotheses and validation

campaign_satisfier, END_instantiated, selected_cut and the joined result
retain NO Prop hypotheses. D, iv and coins are data. No external contract
or trust axiom is introduced. Generic helper hypotheses are exactly the
structural preconditions transcribed in the inventory: table agreement,
source-public grammar, event/list/lookup membership, offsets, recorded
answer consistency, build-log inclusion, index bounds, and carried/saved
membership. Salt injectivity has explicit finite position/call bounds;
actual_saved_meta discharges them. Cut helpers take a clean containing log,
a terminal membership/address and freshness; program_off_coll,
query_read, fresh_cut and terminal_cut discharge all of them in selected_cut.
No selector result, ownership, salt separation or requested count is taken
as a hypothesis of the final existential or satisfier.

RR-LEAN-ROUND157-RECEIPTS.json records41 distinct
(module,source_sha256) attempts:24 final exit0 compiles, one superseded clean formatting version,
and16 changed-source elaboration attempts. Each of the120 new theorems has printed axioms;
all final audits use only propext, Classical.choice and Quot.sound, or
subsets. No emission external axiom appears. Failed-attempt audits remain
associated with their failed hashes and exit1.

| Final module | Attempt | Exit | Wall | Peak RSS KiB |
| --- | --- | --- | --- | --- |
| AspisRR157Budgets.lean | rr-r157-budgets-1 | 0 | 0:02.64 | 4363488 |
| AspisRR157Calls.lean | rr-r157-calls-1 | 0 | 0:02.47 | 4539380 |
| AspisRR157Campaign.lean | rr-r157-campaign-2 | 0 | 0:01.64 | 4369836 |
| AspisRR157Chain.lean | rr-r157-chain-2 | 0 | 0:01.71 | 4371104 |
| AspisRR157Classified.lean | rr-r157-classified-2 | 0 | 0:01.53 | 4365428 |
| AspisRR157Completed.lean | rr-r157-completed-1 | 0 | 0:01.59 | 4367936 |
| AspisRR157Coverage.lean | rr-r157-coverage-1 | 0 | 0:01.61 | 4372080 |
| AspisRR157CutCore.lean | rr-r157-cutcore-2 | 0 | 0:01.50 | 4366444 |
| AspisRR157CutPrefix.lean | rr-r157-cutprefix-3 | 0 | 0:01.71 | 4383644 |
| AspisRR157CutShape.lean | rr-r157-cutshape-4 | 0 | 0:01.55 | 4374388 |
| AspisRR157Duplicate.lean | rr-r157-duplicate-2 | 0 | 0:01.72 | 4378176 |
| AspisRR157Joint.lean | rr-r157-joint-1 | 0 | 0:01.47 | 4362608 |
| AspisRR157Law.lean | rr-r157-law-1 | 0 | 0:01.63 | 4363576 |
| AspisRR157Openings.lean | rr-r157-openings-1 | 0 | 0:02.04 | 4370148 |
| AspisRR157Published.lean | rr-r157-published-1 | 0 | 0:01.62 | 4369136 |
| AspisRR157Reads.lean | rr-r157-reads-4 | 0 | 0:01.64 | 4365540 |
| AspisRR157Result.lean | rr-r157-result-1 | 0 | 0:01.55 | 4363820 |
| AspisRR157Salts.lean | rr-r157-salts-2 | 0 | 0:01.71 | 4373972 |
| AspisRR157Satisfier.lean | rr-r157-satisfier-2 | 0 | 0:01.49 | 4375084 |
| AspisRR157Selected.lean | rr-r157-selected-2 | 0 | 0:01.67 | 4372944 |
| AspisRR157Shape.lean | rr-r157-shape-1 | 0 | 0:01.51 | 4363852 |
| AspisRR157Submission.lean | rr-r157-submission-2 | 0 | 0:01.49 | 4365052 |
| AspisRR157Tree.lean | rr-r157-tree-1 | 0 | 0:01.59 | 4369692 |
| AspisRR157Validity.lean | rr-r157-validity-1 | 0 | 0:01.55 | 4362964 |

All compiles ran one capped X20 slot at a time after checking HOLD.
MemoryHigh=6442450944, MemoryMax=8589934592, MemorySwapMax=0; measured swap0.
The committed path-list hash is
42bbb249e1a89688914bf9005ad111edc47372fbec5079cfe820fb48b7160614;
receipts record its ordered relative LEAN_PATH. No limit was raised.
The concrete tracked-source join initially reached the default heartbeat
limit; its replacement keeps the recurrence symbols irreducible and uses
source_eval, rather than reducing the height18 tree. A frame simplification
that reached recursion depth was replaced by a named symbolic frame
application. Other replacements repair elaboration, namespaces, projections
and list association. No memory-pressure kill occurred.

Reused without replay: the unchanged X20 dependency objects and their
recorded evidence, round155's generic finite law/replay/publication helpers,
round156's allocator and k theorem/RR_end_one, and the consumer/mass/decoder
chain. No unchanged compile or full regression was rerun. No package-wide,
Aeneas, SBF, Rust or generated-certificate job ran. Mac free space was
checked before every commit, including the final merge; every reading
exceeded150GiB.

Out of scope: proving any of the five targets beyond what the satisfier
needs; transports C and D; the real program; any bit figure.

Next deliverable: preserve this indexed code, law, two-call trace and
selected-cut join while constructing a new-statement accepting submission
and proving a nonzero reused-accept/residual witness or mass. Source
attachment and the real security target remain open.

Status: target not yet established.

landing check exits 0
