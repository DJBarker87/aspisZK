Consumer: **Round162.RR_end_one_collision_duplicate_reuse**.
Answer: **real-shaped satisfier exists**.

The ONE campaign is `Round163.T D`. It extends round158's indexed campaign:
all 524288 saved leaf coordinates obtain their salts from actual shared-oracle
derivation reads, with an explicit injective address map. It retains two
complete height18 C1 calls with attempts0/1, two openings per call, the
adversary hash, an actual selected verifier cut with k=1, and the unchanged
round158 new-statement submission with strictly positive acceptance and
ReusedAccept mass. Every premise of the named consumer is proved on this
same campaign. No earlier premise, event or theorem changes.

All claims here are MODEL mathematics. Status: target not yet established.

The complete statements of every new theorem, all binders and source
file:line references are in RR-LEAN-ROUND163-STATEMENTS.md. Source references
below are relative to `lean/refine/`.

## Oracle salts and the same campaign

`AspisRR163Derivation.lean` defines L=262144 and N=524288. `derive a i`
is the existing private leaf-salt tag6, followed by a 32-byte encoding of
the per-call seed and leaf position and fixed padding to the source frame's
138-byte width. The seed is round156's explicit per-call seed; the first
three encoding bytes hold i and the remaining seed bytes distinguish the
two calls. `derive_frame` proves the exact existing tagged grammar.
`derive_injective` proves injectivity on a<=1 and i<L by recovering the
encoded seed and position; `address_injective` lifts it to Fin524288:

```text
address j = derive (j / 262144) (j % 262144)
coord j = ((base (j / 262144)).instanceId, C1, j % 262144).
```

The sampler for call a executes all L derivation asks, then its retained
empty-address ask, and returns the same fixedPublic. The shared history
tracker records every answer and updates the same table. `callCode` reads
each leaf's salt from that table. It neither fixes the oracle answers nor
rejects any salt vector. The read occurs before the leaf is committed.

The new Round163Core modules generalize round157's indexed tree over salt
DATA. The binary recurrence, complete build receipts, replay interpreter,
source classification, transcript chain and opening accounting are retained.
The chosen salt data are `salts h`; no salt-law hypothesis enters the code.
`sampled_salt` proves that this table lookup equals H(derive a i).
`actual_saved_meta` derives the coordinate census from the actual commits.
`fresh_inventory`, AspisRR163Inventory.lean:93, proves, for every submitted
input and decoder, the unchanged Round160.FreshSaltInventory proposition:
address injectivity, the coordinate equality, salt=H(address j), and the
actual pair (address j,H(address j)) in the same full run log. This covers
EVERY oracle and EVERY honest save, including executions rejected later.

The derivation reads have sampler origin; the retained honest-code grammar
classifies its own reads as before. All origins, cache hits, histories,
visits, suffixes and the terminal verifier remain in the END experiment.
The adversary retains exactly one query at the unchanged Round157.probe.
The two prove_h indices now select samplers0/1. InstancePerCall still uses
the completed-reply ledger to allocate attempt components0/1.

`two_source_calls`, AspisRR163Satisfier.lean:35, proves on every oracle that
both actual visits have saved leaves, complete height18 markers, distinct
attempt components and exactly two opening occurrences. C2 and folded honest
trees are absent, as in round158. `selected_cut`, AspisRR163Selected.lean:103,
proves an actual verifier-origin cut whose unchanged Round110.selector
chooses a saving owner, with k=1. It uses an oracle off the original collision
event, preserves the strict pre-answer log and includes the derivation reads.
Those tagged reads cannot be challenge inputs. No selector existence or
saving count is assumed.

## The original accepting submission survives

The submitted input is exactly `Round158.acceptedInput D`, fixed before the
oracle draw. Its statement differs from fixedPublic. The original constructive
accepting oracle is still `HonestCausalSchedule.H`. `core_zero` proves at
symbolic height that every zero-payload C1 leaf and internal node returns
zero under this oracle, for ARBITRARY salt data. Thus the oracle-answer salts
do not obstruct the original accepting submission.

`accepts_witness` and `reused_witness` in AspisRR163Witness.lean prove actual
terminal acceptance and ReusedAccept. The completed honest root0 is in the
same drawn observer and the submitted parsed commitment root1 is0. The old
fixed probe also answers0. The positive mass follows from the actual finite
execution atom, not conditioning the oracle or assuming acceptance.

`real_shaped_satisfier`, AspisRR163Satisfier.lean:59, composes fresh inventory,
two saved calls, the actual selected cut and positive acceptance/ReusedAccept.
It has NO Prop hypotheses. D and coins are data. `campaign_satisfier`,
AspisRR163End.lean:88, separately states the entire consumer premise
conjunction on precisely that T D.

## Premise table

| Consumer requirement | Discharge and scope on the SAME T D |
| --- | --- |
| Positive finite tape; ChronologicalProviderFixed | Fin1; call_provider proves exact chronological replay log/table and c=524362 honest issued-read bound, universally in public input, history and oracle. Nonempty full trees occur on both actual calls. |
| ConditionalTableLawFixed of Round47.simulator callRuns | call_law derives the complete joint law from the same code's finite output law on its current table. Fresh and cached answers, private runs and replies are retained. |
| SourceOpeningBudget | call_sourceBudget; two actual opening occurrences per call, universally bounded by66. The invalid-public branch is the existing empty branch. |
| HonestRunsClassified, every H | honest retains full tree validity, received labels, completed roots, structured saves, transcript chaining, source heights and EveryReadExactlyOne. |
| InstancePerCall within that classification | Both calls actually save and carry their structured identities, with attempts0/1. The requirement is nonvacuous. No wallet allocator refinement is claimed. |
| Universal firstReads<=Q | budget covers both complete samplers, both honest calls, the adversary query and the full accepting or rejecting terminal verifier; Q=1574126. |
| Universal hashCalls<=Q_H | hash_calls proves EXACTLY1; Q_H=1. Cached occurrences still count. |
| Exact samplerReads=Q_S | samplerTotal proves EXACTLY524290, including both retained empty-address asks. |
| FreshSaltInventory | fresh_inventory discharges it with the fixed address/coord maps and N=524288. No parsed-submission restriction or probability law is supplied as a hypothesis. |
| MissingTarget | Same-experiment indicator bound1. Both unchanged arms are retained; no sharper producer estimate or positive event mass is claimed. |
| OutsideTarget | Same-experiment indicator bound1, including sampler origins. No sharper estimate is claimed. |
| Selected-owner bound, derived in END | ownerBound retains k<=1 from the existing classified structured calls and InstancePerCall; selected_cut separately attains1. |
| Collision, duplicate and accepted reuse | Their targets are derived by the unchanged rounds159/160/162 theorems; they are not extra target hypotheses. |

## Numerical evaluation

```text
n=1; c=524362; N=524288; Q=1574126; Q_H=1; Q_S=524290; K=1.
delta = (1/256^32)^1574126 > 0.
C = 6*1574126^2/256^32.
B = choose(524288,2)/256^32.
R = 525402*choose(264,22)/choose(262144,22).
eps_missing=eps_outside=1.
```

`numerical_masses`, AspisRR163Masses.lean:69, proves:

| Event on T D | Certified mass interval | Term comparison |
| --- | --- | --- |
| Terminal acceptance | [delta,C] | Strictly positive. |
| RootSplit.ReusedAccept | [delta,C] | Strictly positive on the same new-statement submission. |
| Round162.AcceptedReuse | [0,B+C] | At most the corrected accepted-reuse term. No positive-mass assertion for this different event. |
| DuplicateHonestLeaf | [0,B] | At most its consumer birthday term; no deterministic zero-mass claim survives the salt change. |
| Collision, iv0 and Q1574126 | [delta,C] | Strictly positive and at most its consumer collision term. |
| acceptedResidual, same D/iv/Q/T/coins | Exactly0 | Every acceptance has probe answer0 and hence is in the original initial-state collision arm. |

Ordinary rational arithmetic gives the following approximate displays; the
compiled bounds are the exact formulas above:

```text
C   ~= 1.2839595589976410424804910e-64
B   ~= 1.1869437043002051367560634e-66
B+C ~= 1.2958289960406430938480516e-64
R   ~= 2.4975689683297251524944068e-61.
```

`END_instantiated`, AspisRR163End.lean:102, evaluates the requested unchanged
Round162.RR_end_one_collision_duplicate_reuse itself, with every premise
proved, to give

```text
weakMass(erase(T D)) <= mass(FreshKS) + R + 1 + C + B + 1.
```

The original FreshKS coin-score term is retained and unestimated. The
collision and duplicate terms each occur once. This is a satisfier
instantiation with the two remaining epsilon targets set to1, not a useful
security estimate. The residual branch still has mass0.

## Hypotheses, evidence and remaining scope

Every new theorem's full statement and file:line is in the statement inventory.
Final satisfier, END instance, numerical bounds, inventory and selected-cut
results have no Prop hypotheses. Helpers take explicit data-shape, list lookup,
consistent-table, existing classification, source-height, event membership,
strict-prefix freshness or collision-exclusion preconditions; their complete
binders are transcribed there. These establish model identities, tree/program
validity, or joins of the existing events. The closed campaign discharges all
such premises. No new axiom, trust contract, platform-width fact, submitted-byte
condition or source-conformance hypothesis is introduced. None of these results
is an emitted source-helper refinement or a real-program theorem.

The initial integration merge was already up to date. Before final evidence,
origin/future-version e012833804bf485ac042047a0bfa4fadbb4f2278 was merged as
edf56f337c9657389c7732ff4f368cb93e22f8fd. That merge changes no source in this
model dependency closure or its environment. All source was committed before
its compile. No earlier round source or record was edited; the running round
log only receives its requested append.

RR-LEAN-ROUND163-RECEIPTS.json contains58 distinct attempts:30 final exact-source
clean module compiles, one earlier clean version of the generic owner helper,
and27 changed-source unsuccessful elaboration/conversion attempts. Each entry
contains the module path/hash, revision, attempt, exit, wall, peak RSS, swap,
cgroup cap, printed axiom output, path-list hash and ordered relative LEAN_PATH.
The path-list sha256 is
`d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0`.
The fresh X20 overlay and read-only dependency roots are reused by reference.

Every launch checked HOLD and used one capped scope at a time:
MemoryHigh=6GiB, MemoryMax=8GiB, MemorySwapMax=0. All measured swaps are0.
The largest final peak RSS is6171280KiB. Failed concrete conversion attempts
reached Lean's own memory limit, at most7170564KiB; none was rerun unchanged
or given a larger limit. Their replacements isolate counter/event/prefix
projections and publication-result updates over abstract traces, and use named
symbolic tree and byte-slicing lemmas. The final largest source-shaped targets
remain below the local8GiB policy. The lane footprint remains below3GB.

The final new audit, rr-r163-audit-1 at9b1c66bc7a8, exits0 in1.44s with
4436660KiB peak RSS and swap0. It imports the final closure and prints all156
new theorem axiom sets: only propext, Classical.choice and Quot.sound, or
subsets. No emitted external appears. No unchanged compile, package-wide,
Aeneas, Rust, SBF or unrelated runtime regression was repeated. Mac free space
was checked before every commit and merge and remained above5GiB.

Reused evidence: rounds155/156 finite-law, replay, allocator and source-shaped
helpers; RR-LEAN-ROUND157-RECEIPTS.json for the original indexed campaign and
prefix/selector kernels; RR-LEAN-ROUND158-RECEIPTS.json for the unchanged
accepting input, zero-payload oracle facts and execution-atom theorem;
RR-LEAN-ROUND159-RECEIPTS.json for the collision target;
RR-LEAN-ROUND160-RECEIPTS.json for the pre-sampling/birthday target; and
RR-LEAN-ROUND162-RECEIPTS.json for the unchanged accepted-reuse and END
consumer. Round162's indexed_campaign_fails_fresh_inventory remains intact;
this construction changes the campaign rather than claiming that the old
indexed salts satisfy it.

Out of scope: proving any of the five targets beyond what this satisfier
needs; transports C and D; the real program; any bit figure. FreshKS, real
client/wallet/salt/census attachments and the simulator-to-real step remain
open. The fixed seed/address census here is a concrete model choice, not an
attachment of real client seed generation. The next deliverable is a remaining
END attachment or target producer on this same experiment.

landing check exits 0

Status: target not yet established.
