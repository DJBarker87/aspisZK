# Round 128 — control-oblivious hidden-history coupling

Generic coupling, fixed-height tree control, and a CONDITIONAL sampled honest-leaf/root instance are proved. The concrete honest-call history instance is NOT established: its two-run full-cache FreshCoverage premise is retained, not discharged. This is not a full-call transcript law or a source refinement. No false-obligation STOP or full-game counterexample is claimed.

Initial `git fetch origin` and `git merge origin/future-version` exited 0; merge reported already up to date. Initial HEAD was the accepted Round127 branch; origin/future-version was 41c8f2015b83f7f3f663235abe7ec389d3fd6837. Read the complete /Users/dominic/ZK/AGENTS.md (security 1–8), Round55's thirteen obligations, and the Round127 lead review in RR-LEAN-ROUND21.md. Client pin remains aee17fea8c4c1a015fe04de70cef1a283be2519e. Only new files, except the expressly authorized master-record append.

## Statement audit and hypotheses

RR-LEAN-ROUND128-STATEMENTS.md reproduces every definition and full theorem statement/proof with exact source line numbers and hashes. In particular, inspect ControlOblivious and FreshCoverage rather than inferring a law from their names. Neither contains an expectation, independence assertion, probability bound, or oracle-law conclusion. They are inductive relations over actual Program constructors and tables.

`AspisV8R19.MemoizedProgramLaw.HiddenHistoryTransport` (AspisRR128HiddenHistoryTransport.lean:61) is generic in input I, answer A, public outcome O and hidden value V. It states, for every rational f, mean_v lazyMean(p v,t v,f(outcome,v)) = mean_v mean_w lazyMean(p v,t v,f(outcome,w)). It has no RR types or imports.

The explicit control hypothesis relates equal done publications and corresponding ask constructors, with an input substitution and an answer equivalence at each actual read. Continuations match after that answer equivalence. It rules out hidden-value-dependent read counts/publication branches. Public transcript data must be encoded in O; the honest internal query log is erased, not asserted public. The generic interface also allows branches on common coupled answers; the fixed tree instance has no answer-dependent control branch.

The explicit freshness/coverage hypothesis is a recursively checked TWO-RUN full-cache relation: each executed read is either the same cached address with the same retained answer, or a pair of cells absent from BOTH current full tables, updated with bijectively coupled answers; every continuation on every fresh answer is covered. There is no constructor for an unread programmed coordinate, one-sided freshness, a changed cached address, or a repaired adversarial answer. Repeated retained reads are permitted. This is stronger than a fact about one realized trace, or absence of adversarial reads. The initial public adversarial baseline must be the same in the two histories and represented in O if observed; the theorem does not synthesize that baseline from unrelated history tables. The satisfier fixes EACH baseline answer b separately.

`fresh_coupling` (:41) proves the law by induction on these local read/cache conditions and `mean_equiv` on each fresh-answer bijection. HiddenHistoryTransport averages the resulting equality. Its control argument is intentionally explicit although FreshCoverage already contains a compatible executed-control spine. This redundancy is not a discharge of concrete coverage. There is no assumption of the desired probability equality.

`HiddenHistoryExamples.control`, `coverage`, `satisfier`, and `baseline_unchanged` (AspisRR128TransportExamples.lean) give a NONEMPTY Bool example with a genuine label-dependent parent address, the honest leaf already cached, and a separately retained adversarial baseline b. `violator` shows Round127's post-leaf continuation cannot satisfy ControlOblivious under ANY input relation or answer bijections: an ask cannot match a done. The original exact mass obstruction is reused unchanged.

`tree_control`, `read_count`, `source_frame`, `source_height_control` (AspisRR128TreeControl.lean) prove control for a node-building phase from supplied historical labels, symbolic fixed read count, Round84 node framing, and Round89 height18 for all three tree kinds. The root is always returned after the last parent read. No concrete height18 recurrence/tree is normalized. `control_bind` is a generic syntactic helper; `historical_labels_transport` is a conditional specialization, not a proof of its coverage hypothesis.

`exact_tree_control` (AspisRR128ExactLeafSubstitution.lean:21) sharpens the substitution: identity outside a changed bottom-parent input; a moved input is exactly nodeAddress(l(2p),l(2p+1)) -> nodeAddress(m(2p),m(2p+1)), with identity answer bijection. All higher inputs use matched received child answers. `unaffected_parent` (:43) proves that changing one selected historical label leaves every parent not containing that occurrence unchanged. This is literal label substitution inside parent inputs, not arbitrary node-address renaming. Coverage still has to handle coincidences with other actual inputs.

`sampled_hidden_transport` (AspisRR128HonestLeafInstance.lean:31) attaches the value to an actual fresh first read, retaining put(t,leaf,v) in the full continuation table. `lazyMean_mean` proves finite averaging commutes with the memoised interpreter, including cache hits. `honest_leaf_transport` is the coarser node-frame specialization. `owning_frame` proves the Round84 honest owning-read frame from SourceLeaf.

`exact_honest_leaf_transport` (AspisRR128ExactLeafSubstitution.lean:55) specializes that sampled law to a selected owning leaf occurrence and height18. Every Prop premise is: (1) SourceLeaf kind own, the named source-width/leaf frame domain; (2) t own.address = none, the named actual owning-read freshness; (3) FreshCoverage for the exact LeafSubstitution between the two full continuation caches, the named two-run freshness/coverage/baseline condition. These premises are RETAINED. Tree control is PROVED, not assumed. The other parameters are arbitrary execution data/observers. Fintype/Nonempty/DecidableEq are carrier/interpreter requirements. `unaffected_parent` has only its two explicit non-selected-index inequalities. The generic helper and example theorems have exactly the local constructor/membership premises displayed in the statement inventory; no named trust axiom is used.

## What remains open

The node-building phase here starts with supplied historical labels. The first selected owning read is sampled by the memoised interpreter, but the source/classified full honest-call prefix, other leaf reads, later publications and their actual historical law are not attached to this new node program. In particular, this does not prove that the concrete Round89 honest program satisfies FreshCoverage. Equal parent operands can repeat node inputs; source heights and Round84 frame separation do not establish freshness or two-run cache consistency. No global independence premise, source contract, good-event conditioning rule, or fresh-input fact is silently added. The conditional theorem cannot be cited as an unconditional hidden-history law or as a good-event mass bound. A nonempty concrete height18 coverage instance is not supplied. Thus the whole requested honest-history instance remains incomplete despite the conditional model instance.

Next concrete deliverable: attach the chronological owning-history/node-build program and prove its exact two-run cache coverage (or a justified bad-event transport with its loss). Obligations11–13, joins(2)/(3), the endpoint and Rust conformance are out of scope. Obligation4 remains DONE at the Round90 lead-accepted conditional authored operational-model scope; no remaining mass obligation is closed.

## Validation

All attempts, including failures: RR-LEAN-ROUND128-RECEIPTS.json. Exact source revisions are recovered by matching each host stdout SHA256 against committed source blobs; original argv/stdout revision labels are preserved. Some argv used source-by-sha256; transport-2 supplied a host-workspace revision label rather than the local source revision. The source hash, not that label, identifies the tested local commit. This is explicit evidence correction, not an unchanged compile rerun.

| Final attempt | Target | Source revision | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| rr-r128-exact-2 | AspisRR128ExactLeafSubstitution.lean | 4f1a64dacaa | 0 | 0:02.17 | 4426016 | 0 |
| rr-r128-examples-1 | AspisRR128TransportExamples.lean | b2c0153fd5d | 0 | 0:00.88 | 1872396 | 0 |
| rr-r128-leaf-4 | AspisRR128HonestLeafInstance.lean | cb8a3d3662f | 0 | 0:02.29 | 4429292 | 0 |
| rr-r128-transport-2 | AspisRR128HiddenHistoryTransport.lean | 2fdb979d25f | 0 | 0:01.10 | 1873472 | 0 |
| rr-r128-tree-2 | AspisRR128TreeControl.lean | 75ce15dd9ba | 0 | 0:02.25 | 4425824 | 0 |

Every launch checked HOLD before compilation; the runner checked it again. One lane 8GiB/no-swap scope at a time, MemoryHigh=6GiB, MemoryMax=8GiB, MemorySwapMax=0, lean -j1 -M7000 -DElab.async=false through fv_slot.sh. X20 overlay rr/objs-x20 first, followed by the unchanged rebuild-x20 path of record; dependencies reused by reference. No retired overlay, object tree copy, package/frozen-manifest replay, Rust/SBF/emission or arithmetic gate. Final exact source compiled once successfully per module; no unchanged successful compile was repeated.

The five final modules print twenty axiom audits, all subsets of [propext, Classical.choice, Quot.sound]. No emitted external occurs. Five failed elaboration attempts are retained (transport1; tree1; leaf1–3); they receive no validation credit. Failures concerned a missing explicit mean test, unopened namespaces, and pointwise equality of the first-read observation. No resource failure or cap increase. The exact1 SSH launch exited255 before starting a scope; receipt directory absent; waited more than60s during compile-free work before exact2. Exact2 is the sole actual exact-module compile.

Full commands, source hashes, stdout with #print axioms, time/RSS/swap, cgroup events, limits and admission/reservations are in the receipt JSON. review_landing.py is recorded separately after committing these records.

Status: target not yet established.

Round128 landing review: review_landing.py HEAD origin/future-version exit0,
wall1.254s; reviewed954e066e4b9 against41c8f2015b8. Receipt:
RR-LEAN-ROUND128-LANDING.json. It reports6/6 exact-source clean X20 compiles
(the five new Round128 modules plus inherited Round127). No unsound constructs,
raised limits, missing source hashes, successful-source sorryAx, co-author
lines or out-of-lane paths. Its two non-additive paths are the authorized
master append and the INHERITED Round127 lead-review change in
RR-LEAN-ROUND21.md; Round128 did not edit the latter. Final fetch/merge exit0,
already up to date. Subsequent changes records only; no unchanged compile
replay. No X21/Pool credit. Obligation4 DONE; concrete honest-history coverage
and the complete requested honest-call leaf instance remain open.
Status: target not yet established.
