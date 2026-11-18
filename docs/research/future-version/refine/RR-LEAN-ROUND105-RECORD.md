# Round 105 — strict-prefix branch attachment; ONE deliverable incomplete

Status: target not yet established.

Merged origin/future-version first: 5c9db84b9a2 → aa57400ecd1, fetch/merge exit0. Read the entire /Users/dominic/ZK/AGENTS.md, Round55's original thirteen obligations, and the Round103/104 lead reviews in RR-LEAN-ROUND21.md. Client pin remains aee17fea8c4c1a015fe04de70cef1a283be2519e. No Rust, emitted Lean, library, existing model/event definition or key was changed. Two new Lean modules; the authorized Round105 master append is the only existing-file change.

## Exact claims and limits

RR-LEAN-ROUND105-STATEMENTS.md contains the complete line-numbered statements and proofs, including every binder, definition and hypothesis. These are authored interpreter/model theorems, not source refinements or a composed security result.

AspisRR105PrefixSelector.lean:17 `Prefix` contains only origin, current input, strict prior log and completed-call data. `prefixOfCut` (:24) removes both the current answer and Invocation.after. `prefixProgram` (:29) is an actual Program: it executes the asks before deterministic index i, counts cache-hit occurrences too, appends completed visits without evaluating their suffix, and stops before answering i. Termination before i returns none. It does not pass a residual program or a terminal proof to the selector.

Theorems in that file:

- :40 `prefixProgram_eval`: for all O/H/T/i/log/calls, the stopped program's result equals the original chronological cut at i mapped through prefixOfCut. No hypothesis premises. This is exact prefix-data transport; it does not transfer a probability bound.
- :72 `selector_spec`: selector f = some s implies Eligible f s. This is a definitional selector specification, not a protocol coverage theorem.
- :82 `selector_exists`: existence of an Eligible datum implies a successful output with that predicate. The existence premise is a local definitional interface. It is discharged, not assumed, in earliest_prefix_attachment below.
- :97 `selectorFor_of_eligible`: for an Eligible datum, the branch with its explicit block and kind returns exactly its root and owner. This is a local branch specification, with Eligible as its explicit local premise; no acceptance or probability conclusion.
- :112 `selectProgram_eval`: the actual deterministic-index selection program equals selection on the projected chronological cut. No hypothesis premises.

`Selection` (:56) has data fields only: block, kind, root, owner. `Eligible` (:64) checks current-input freshness, Round103.decodeRootAt at the explicit block/kind, and Round96.selectOwner on completed-call data. `selector` chooses among eligible data; `selectorFor` keeps the block/kind branch explicit. Neither has a current answer, future invocation suffix, terminal parsed proof or oracle argument. **This is a prefix root/owner preselector, not the full selector required by item (b): Eligible does not yet check absence of every other coordinate of the same Q22 chain or establish uniqueness of that chain/branch.** The source states this limitation explicitly.

AspisRR105EarliestPrefix.lean:20 `earliest_prefix_attachment` retains Round103's SAME accepted candidate p/q/kind/k/v. It produces d/i/j/f/s and a chosen preselector datum, with:

- the exact chronological cut at j, its address and strict-prefix length, and absence of all eight actual candidate block inputs before j;
- actual prefixProgram j result = some (prefixOfCut f);
- the explicit d/kind branch returns exactly (committedRoot p kind,s);
- the unparameterized preselector and selectProgram j return some chosen, with Eligible for chosen;
- the existing paid-family membership/count and paid-occurrence OR final-verifier-slot branch;
- the original candidate's selected owner, exact prior/terminal inventory equality, Available' for every one of 22 openings, raw-choice legality/subset and 264*k cap.

**The theorem does not equate chosen to the candidate's branch, does not prove coverage for chosen, and does not assert E_i or epsilonCoverage.** Its explicit d/kind branch is exact; its successful unparameterized output is only an eligible prefix datum. It would be incorrect to sum the per-branch inequalities without proving the branch agreement/selection and the paid/final-slot charge. No factor24 replacement bound is claimed.

## Hypotheses

The five PrefixSelector theorems have only universally quantified execution/data arguments and the local definitional premises listed above. They introduce no protocol or law assumption. No field carries a desired coverage, inclusion or probability fact.

`earliest_prefix_attachment` uses exactly Round103.earliest_attachment's existing hypotheses, unchanged:

1. ChronologicalProviderFixed n c code: existing chronological operational-provider attachment.
2. ConditionalTableLawFixed (Round47.simulator runs) n code: the brief's existing conditional shared-table law.
3. SourceOpeningBudget code: existing source-opening budget used for the historical 264*k envelope.
4. Round95.HonestRunsClassified code on these actual calls: retained honest-code and instance-per-call operational clauses, including the accepted wallet requirement; client conformance remains separate.
5. Universal total-first-read bound Q for this experiment: existing collision accounting, including all work, not just paid queries.
6. RootSplit.ReusedAccept for the same experiment and coins: the accepted reused event being analyzed.
7. Absence of MissingLabelSHA2, Collision iv Q, DuplicateHonestLeaf, Outside2 and Reuse: exactly the already charged events, with none removed or renamed.
8. hashCalls ≤ Q_H and samplerReads = Q_S: the explicit existing query accounting.
9. Candidate D z p q kind k v: the same parsed proof, actual decoded q and reused-root witness; universally quantified over such candidates as in Round103.

H/x0/iv/n/c/Q/Q_H/Q_S/sample/runs/code/nc/pc/adv/D/coins and the candidate arguments are quantified data. There is no successful-selection, prefix-law, independence, chosen-branch-coverage, inclusion or campaign-bound hypothesis. No new law independent of ConditionalTableLawFixed is asserted necessary. This is not a false-obligation STOP or a counterexample finding.

## Validation and receipts

RR-LEAN-ROUND105-RECEIPTS.json retains all five capped attempts, exact source hashes/revisions, X20 paths, argv, stdout/stderr, exit, wall, peak RSS, swaps, cgroup limits and admission. The collector verifies each source hash against its committed revision. Final sources:

| Target | Receipt under W/receipts | Revision | Exit | Wall | Peak RSS KiB | Swaps |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| AspisRR105PrefixSelector | rr-r105-prefix-4 | ae8a2b73da0 | 0 | 2.36 s | 4442704 | 0 |
| AspisRR105EarliestPrefix | rr-r105-earliest-1 | ae8a2b73da0 | 0 | 2.32 s | 4438332 | 0 |

Prefix attempts1/3 failed on local elaboration/reduction proofs; prefix2 succeeded on an intermediate source. Its wrapper revision argument was mistakenly f10d9; the collection index explicitly corrects it to 3b382172562 after verifying the exact source SHA256 against that commit. The raw receipt is retained unchanged, and it is not final-source evidence. Final receipts have valid exact revisions. Failed-attempt sorryAx diagnostics are failures, not successful audits. No memory failure or raised limit occurred.

All six final theorem audits report exactly [propext, Classical.choice, Quot.sound]. No emitted external axiom occurs. Every launch checked W/p0/HOLD and used FV_CAP_G=8 bash W/fv_slot.sh with a fresh attempt name and 180-second timeout, one lane scope at a time. MemoryHigh=6GiB, MemoryMax=8GiB, MemorySwapMax=0. The wrapper is W/p0/rr/rr50-compile.sh; it runs lean -j1 -M7000 -DElab.async=false. LEAN_PATH is W/p0/rr/objs-x20 followed by the exact rebuild-x20/final/lean_path_verifier_bind.txt roots. Existing X20 objects were reused by reference, with no retired overlay or copied object tree.

The smallest new prefix module compiled first; the dependent earliest attachment compiled after it passed. Round98/102/103/104 evidence and objects were reused. No full manifest/package, Rust, Aeneas, SBF, runtime or unrelated regression replay ran. No dense arithmetic or large concrete normalization occurred. review_landing.py is recorded separately in RR-LEAN-ROUND105-LANDING.json; that review is landing hygiene, not obligation9 closure.

## Remaining deliverable

Obligation9 remains OPEN. Still required: full prefix-only same-chain eligibility and chosen-branch agreement; the fixed-prefix scanner-event specialization using Round104's disintegration; accepted-event inclusion in those E_i; the selector sum with Q_H+Q_S paid occurrences and ONE final verifier slot. No bound epsilonCoverage ≤ (Q_H+Q_S+1)*C(264*k,22)/C(262144,22) has been established here. Obligation4 remains DONE at its accepted conditional operational-model scope.

Out of scope: obligations10–13, joins(2)/(3), the endpoint and Rust conformance. Next deliverable remains the user's same selector/inclusion/sum theorem, with no new law premise and no larger charge.

Status: target not yet established.
