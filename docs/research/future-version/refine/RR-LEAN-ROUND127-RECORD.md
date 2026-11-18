# Round 127 — freshness-only generic transport is false

The requested generic HiddenHistoryTransport is NOT established. The stated
freshness precondition alone is insufficient for an arbitrary Program: honest
control flow can depend on the hidden value and publish a value-dependent
number of fresh parent answers. This round invokes the binding false-obligation
STOP for that generic implication, without changing its statement or silently
adding a control-flow precondition. This is NOT a counterexample to the pinned
fixed-tree client, the missing-label mass target, or the endpoint.

Initial fetch and merge origin/future-version exited 0 (already up to date).
HEAD before work was 1c573c5599c5ce4c37c390fcf3d70cc23f8803e4;
origin/future-version was 41c8f2015b83f7f3f663235abe7ec389d3fd6837.
Read /Users/dominic/ZK/AGENTS.md completely, security sections 1–8,
Round55's own thirteen obligations and Round126's lead review.
Client pin remains aee17fea8c4c1a015fe04de70cef1a283be2519e.
New files only except the requested Round127 master-record append.

## Exact diagnostic, coverage and baseline

New source: lean/refine/AspisRR127HistoryObstruction.lean, namespace
AspisV8R19.HiddenHistoryObstruction. It imports the existing
AspisV8R19.MemoizedProgramLaw directly and has no RR-specific types.
Full statements and proofs, with line numbers, are in
RR-LEAN-ROUND127-STATEMENTS.md.

Addresses are Bool ⊕ (Bool × Bool). The adversary first reads baseline=inl true.
The honest program reads leaf=inl false, obtaining v, then parent(v,false).
When v=false it also reads parent(v,true). All addresses in every execution
are distinct, and every parent address contains v literally. The public view
contains the baseline answer and the ordered list of parent answers; it omits
the hidden leaf answer and all honest input addresses. v is retained only in
the private outcome projection used to state the joint law. The observable
list length is one exactly when v=true. No conditioning on a good event is
used. All parent answers are fresh on EVERY table, even against honest reads;
no adversary ever queries a parent. Every classified address is actually read.

The rectangle {public parent-answer list has length 1} × {v=true} has joint
mass 1/2. Its product-law mass is 1/4. Thus a measure-preserving oracle-table
bijection that resamples v and preserves this public view cannot exist. This
is failure of the claimed conclusion under its freshness-only formulation,
not a failure to discover a proof. The omitted requirement concerns permitted
observable dependence/control flow, not an additional entropy hypothesis.
The term 'hidden' cannot mean independent of the public view as a premise:
that would assume the requested conclusion. Here it means the leaf value and
honest addresses are absent from the public projection; indirect leakage is
precisely what the proposed theorem would have to rule out.

| Theorem / line | Exact scope | All Prop hypotheses |
| --- | --- | --- |
| exact_coverage / 37 | Actual read-address list equals baseline, leaf, and exactly D, in order; both coverage directions. | None. H is data. |
| all_reads_fresh / 43 | The entire actual address list is Nodup, hence every parent is a first read. | None. |
| no_adversarial_parent / 49 | Every member of D differs from the sole adversarial address. | a ∈ dependent H, the explicit set-membership antecedent. |
| baseline_retained / 59 | Updating leaf and the first parent leaves the baseline answer unchanged. | None. |
| count_reveals_hidden / 64 | Public count-one iff hidden value=true, on every oracle table. | None. |
| joint_mass / 68 | The joint rectangle mass in lazyMean is 1/2. | None. |
| view_mass / 74 | The public rectangle marginal is 1/2. | None. |
| product_mass / 80 | Marginal times uniform(true) is 1/4. | None. |
| fresh_parent_transport_false / 86 | Joint and product laws disagree on that rectangle. | None. |
| complete_oracle_obstruction / 96 | Same disagreement for uniform oracle tables with eval/complete. | None; uses exact_oracle_law. |
| fixed_transport / 115 | Satisfier: remove the value-dependent second query; for EVERY rational test f, joint expectation equals view expectation followed by uniform v. | None. f is arbitrary data. This is one fixed program, not the requested generic theorem. |
| no_freshness_counterexample / 128 | Fixed schedule, adversary prequeries parent(false,false), honest program reads parent(v,false): answer-equality/v=false rectangle has joint mass 1/2 versus product 3/8. | None. Earlier adversary answer is retained exactly. |

All are mathematical/oracle-interpreter results, not source refinements.
The Bool/short finite evaluations expand at most four reads (at most sixteen
answer choices), not large generated recurrences. No source/library/model
semantics, event definition, adversary, or security metric is edited.

## Privacy-lead comparison and leaf-label instance

Read PrivacyGame5.lean at b7fd97c3a04: B1.coverage is an iff and marked_read
requires actual reads. hop01 retains the prefix cache, hop12_point and
hop23_point are good-event comparisons, and hop34 consumes T1, an existing
publication-law premise. Those are not an assumption-free derivation of this
hidden-label/public-view independence from parent freshness. No equivalent
lemma is cited as proving the requested implication. Also inspected the newer
remote branch 24861b0d583 and PrivacyGame3.ChainObstruction.exact_hop_34_false;
its baseline-repair warning is respected. Neither counterexample here changes
an adversarial baseline answer. The freshness-only obstruction has no unread
programmed coordinates; exact_coverage lists precisely every executed read.

The requested honest-leaf instance is NOT instantiated after the generic
freshness-only claim fails. Its fixed-tree control/publication behavior needs
an explicit syntactic interface and proof; the diagnostic does not assert
that the client exhibits its varying answer count. Remaining facts, named
rather than assumed:

- PublicScheduleStableUnderLabelChange: changing a hidden leaf and transporting
  its dependent inputs preserves observable publication/retry/abort behavior.
- ExactDependentReadCoverage: every transported input is an actual honest read,
  every honest input affected by the value is covered, including any equal
  operands elsewhere, and no such input is adversarially exposed.
- NodeInputTransportFresh: transported parent inputs have the necessary
  first-definition/cache and separation properties across both coupled runs,
  with earlier adversary answers kept on the original baseline.

These names describe missing proof obligations; no corresponding hypothesis,
structure field, axiom, or weakened generic theorem is installed.
Round123.salt_inputs_distinct (AspisRR123SaltInputs.lean:165) proves injectivity
and other-read separation for saltFrame(binding,nonce,tag,index,seed), under
CoordinateInventory, injective nonce, and OtherHonestFrames. It does NOT prove
node-input freshness. Round50's use of nodeInput_injective in
AspisRR50Authentication.lean:81 recovers equal child tuples from equal node
inputs; it does not make node occurrences unique or forbid repeated child
tuples. Distinct salts do not by themselves establish distinct child labels.
Thus neither result discharges the above node transport obligations.
No fresh-parent or independence premise is added to the client instance.

## Validation and receipts

Smallest changed module only; existing X20 objects reused by reference.
All attempts: RR-LEAN-ROUND127-RECEIPTS.json, including exact argv, LEAN_PATH,
source revision/hash, exit, time log, admission/reservations, cgroup limits,
peak and events, swap and every #print axioms output.

| Attempt | Revision | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | ---: | ---: | ---: | ---: |
| rr-r127-obstruction-1 | 2516843d883 | 1 | 0:01.32 | 1877212 | 0 |
| rr-r127-obstruction-2 | 59ab723353a | 1 | 0:01.39 | 1878040 | 0 |
| rr-r127-obstruction-3 | cee50dcaf87 | 0 | 0:01.55 | 1888984 | 0 |

Final source SHA256:
0ab91f050a4491e4f0d6c97dc8b5e7d07c5b179cc0b2b0312b821ee6ac66a3b0.
The twelve final axiom audits use subsets of [propext, Classical.choice,
Quot.sound]; no external axiom occurs. Failed attempts are retained as failed
elaboration evidence only; their temporary sorryAx diagnostics are not claimed
as validation. Attempt1 had definitional-rewrite/decidability issues; attempt2
needed explicit score arguments for exact_oracle_law. No resource failure or
limit increase occurred. Final compile has one unused-simp-argument warning.

Before each launch HOLD was absent and rechecked by the runner. Each used
FV_CAP_G=8 bash W/fv_slot.sh ATTEMPT 180 bash W/p0/rr/rr50-compile.sh MODULE REV,
lean -j1 -M7000 -DElab.async=false, MemoryHigh=6GiB, MemoryMax=8GiB,
MemorySwapMax=0. One lane scope at a time; overlay rr/objs-x20 first, followed
by the unchanged rebuild-x20 path of record. No retired objects, copied object
trees, package-wide/frozen replay, emission, Rust or runtime regression.
The final source was not recompiled unchanged. Landing review is recorded
separately in RR-LEAN-ROUND127-LANDING.json.

Obligation4 remains DONE at its accepted Round90 conditional authored-model
scope. No new partition or mass obligation closes. Obligations11–13, joins,
the endpoint and Rust conformance are out of scope. The next deliverable must
specify the missing observable-control/read-transport interface and prove it
for honest fixed-tree code before claiming generic hiding from freshness.
Status: target not yet established.
