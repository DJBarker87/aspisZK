# Round 107 — chosen-chain coverage remains incomplete

Status: target not yet established.

The ONE requested deliverable is NOT established. No unconditional chosen-chain
agreement or coverage theorem is claimed. Obligation 9 remains OPEN and
obligation 4 remains DONE at the Round90 lead-accepted conditional authored
operational-model scope. E_i inclusion and the campaign sum are later rounds.

## Scope and source control

Read the complete /Users/dominic/ZK/AGENTS.md, the thirteen obligations at the
end of Round55 in RR-LEAN-20261116.md, and the complete Round106 lead review
in RR-LEAN-ROUND21.md:7537. Initial HEAD b70f916fb67d; fetched and merged
origin/future-version FIRST, both exit0, Already up to date against ae41a7ceb91.
During work the lead landed Round106 as 2e80d0655ee; final fetch/merge exit0,
merge bd539210918, with no source-tree change relative to its lane parent.
Client pin stays aee17fea8c4c1a015fe04de70cef1a283be2519e. X20 only.
New Lean and record files only, except the expressly requested Round107 master
append. No existing Lean, Rust, emission, library, protocol event, selector or
key changed. No source-to-client or emitted-code refinement is claimed.

## Exact statements and classification

RR-LEAN-ROUND107-STATEMENTS.md contains the full line-numbered source,
statements, proofs and hashes. Both theorems are conditional authored
operational-model results, not source refinements or security bounds.

1. AspisRR107CutRoots.lean:19, Round107.candidate_cut_all_roots:
   for the same accepted parsed candidate p/q and an actual cut whose address
   is coordinate d of that candidate, EVERY t : Fin3 decodes at d to
   committedRoot p t.val from the strict pre-answer log. It reuses
   Round103.accepted_decoder_at (and thus the Round98 accepted decoder/parser)
   with replay/projection transport. It does not infer that chosen.block = d.
2. AspisRR107ChosenResidual.lean:20,
   Round107.earliest_chosen_coverage_residual:
   under EXACTLY the Round105 accepted-run premises it obtains the actual
   earliest coordinate/cut d/j/f, actual unparameterized selector output
   chosen, stopped selectProgram result, family membership/cardinality and
   paid-slot OR ONE final-verifier-slot alternative. Its final conclusion is
   an explicit DISJUNCTION:

   chosen.block != d OR
   (chosen.root = committedRoot p chosen.kind.val AND exact prior/terminal
   chosen-instance inventory equality AND all22 Available' positions for
   chosen.kind AND rawChoice q is a valid choice AND rawChoice q is contained
   in Round73.opened f (chosen.owner.2.1,chosen.kind.val) AND that S equals the
   chosen-kind pullback of the terminal inventory AND card(S) <= 264*k).

   The wrong-block alternative is UNDISCHARGED. This theorem is deliberately
   named a residual; it does not replace the requested theorem. It does not
   prove equality of the original candidate's tree kind and chosen.kind,
   equality of chain absorb state/frame kind, or equality of scanner outputs.
   The chosen tree kind and the Round84 frame kind are distinct carriers.

The second proof splits internally on block equality; NO block-equality
hypothesis is exported. In that branch the all-kinds decoder identifies the
chosen root. The actual chosen owner's completed prefix call is embedded into
the terminal call list and supplies Candidate p q chosen.kind at that owner.
Round96.selected_prior then gives the inventory and raw-q containment for
THAT owner/kind. This uses the same inventory machinery as Round106; the
unchanged Round106 result is imported and its successful evidence reused,
not re-proved as a new unconditional theorem. The cap is Round73.opened_cap.
No new probability law, independence, receipt or agreement premise is added.

## Every hypothesis and justification

For candidate_cut_all_roots:

- accepted verifier result of this same experiment: the named accepted branch;
- Round56.Candidate D z p q kind k v: the named parsed reused candidate;
- total firstReads <= Q and absence of the existing Collision iv Q event:
  the unchanged decoder/collision-accounting preconditions;
- atCut : cuts[j]? = some f, d : Fin8 and actual address equality:
  local deterministic cut interfaces. ALL are produced inside the residual
  theorem by Round105.earliest_prefix_attachment; none is an additional
  accepted-run premise there. No selected-root or block-agreement premise.

For earliest_chosen_coverage_residual, the premises are unchanged from Round105:

- ChronologicalProviderFixed n c code: existing operational provider;
- ConditionalTableLawFixed (Round47.simulator runs) n code: existing joint law;
- SourceOpeningBudget code: existing 264*k source envelope;
- Round95.HonestRunsClassified code on the same actual calls: existing code,
  structured-event, and wallet instance requirements;
- universal total-first-read budget for erase T: existing Coll accounting;
- RootSplit.ReusedAccept with Round47.own T and the same coins: named event;
- absence of MissingLabelSHA2, Collision iv Q, DuplicateHonestLeaf, Outside2,
  Reuse: unchanged off-charged-event branch;
- hashCalls <= Q_H, samplerReads = Q_S: unchanged paid accounting;
- Round56.Candidate D z p q kind k v: the same quantified accepted candidate.

All remaining binders are data (H/x0/iv/budgets/programs/controllers/decoder/
coins and candidate/cut/kind indices), not proof-carrying packages. No
conclusion-shaped structure/class or new trust contract is used.

## Remaining blocker, not a counterexample ruling

Round105.Eligible contains current-address freshness, decodeRootAt at the
chosen guessed block/kind, and selectOwner on completed prefix data. The
accepted decoder identifies all kinds at the ACTUAL coordinate d, as the
new first theorem makes explicit. It does not identify the guessed block.
Round103.chain_overlap requires two framed non-advance chain receipts and
logged advances. The selector's eligibility does not directly supply the
second framed-chain receipt. traceBack traverses producer/predecessor byte
projections (including its phase55 special case); its definition alone is
not such a typed receipt. No proof extracting the required receipt or
ruling out wrong blocks has been established here.

This is a precise unresolved proof/interface gap, NOT a proved false
obligation and NOT a counterexample on the full accepted-run domain. The
absence of frame checks alone does not prove the full claim false. No
singleton/cyclic or unaccepted-prefix example is promoted to a counterexample
to the accepted-run theorem. No STOP/false-obligation ruling is asserted.

Next concrete deliverable remains Round107's SAME chosen-chain agreement and
unconditional raw-q coverage. Eliminate the wrong-block alternative from
existing premises (or exhibit a genuine accepted-domain counterexample),
connect the chosen branch to the actual framed Q22 absorb chain, and identify
its actual scanner output. Only then proceed to Round108 E_i inclusion and
Round109 campaign sum. No factor24 branch sum or substitute event is offered.

## Validation and exact receipts

RR-LEAN-ROUND107-RECEIPTS.json contains complete argv, expanded X20 LEAN_PATH,
source revision/hash, admission/reservation, limits, time/RSS/swap and output.
The collector checked each source against its committed revision and each
host-reported hash against that exact source.

| Target | W/receipts/ | Source revision | Exit | Wall | Peak RSS KiB | Swaps |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| AspisRR107CutRoots | rr-r107-cut-roots-1 | 4e40a04988f | 0 | 2.21s | 4435556 | 0 |
| AspisRR107ChosenResidual | rr-r107-chosen-residual-1 | 88726e685a2 | 0 | 2.27s | 4438996 | 0 |

SHA256 respectively:
15cbc28dfc106fe4686b0547fa3bb43252816a59fa3ee5166c5fc5360a6e5edc;
836b7ea7b784595d8da374aeba90e0e95548d77750c44f288e6799e681fc5b9a.
Both #print axioms outputs are exactly [propext, Classical.choice, Quot.sound].
No emitted external occurs. One nonsemantic unnecessarySimpa linter warning
in the first file is retained in its successful receipt.

Every compile was launched only after HOLD was checked absent, checked again
by rr50-compile.sh. The smallest helper compiled first, then its dependent
residual. One scope at a time; no failed compile or unchanged rerun.
Commands:

```text
FV_CAP_G=8 bash W/fv_slot.sh ATTEMPT 180 bash W/p0/rr/rr50-compile.sh MODULE REV
lean -j1 -M7000 -DElab.async=false -o W/p0/rr/objs-x20/MODULE.olean.new W/p0/rr/src/MODULE.lean
LEAN_PATH=W/p0/rr/objs-x20:$(cat W/p0/rebuild-x20/final/lean_path_verifier_bind.txt)
```

W=/home/dombarker/project-offloads/future-version-20261111. MemoryHigh=6GiB,
MemoryMax=8GiB, MemorySwapMax=0. X20 overlay and read-only rebuild roots reused
by reference. No old overlay, copied object tree, package/manifest replay,
Rust/SBF/emission build or arithmetic gate. Round98/103/105/106 and their
unchanged dependency evidence reused. Final merge changed no source tree;
there is no basis for an unchanged regression rerun. Landing review recorded
separately; it validates hygiene, not the unproved agreement.

Out of scope: obligations 10–13; joins (2)/(3); the endpoint; Rust conformance.
Status: target not yet established.

Landing review: RR-LEAN-ROUND107-LANDING.json, review_landing.py HEAD
origin/future-version exit0, exec-tool wall0.159s, reviewed bcb28c2e881,
trial merged tree4a06c7ca3863. Both committed Lean files have exact-source
clean X20 receipts; no unsound constructs, raised limits, missing hashes,
co-author lines or out-of-lane changes. The master append is the sole
non-additive change. X21 informational; no Pool-dependent credit. Subsequent
changes are records only. This does not discharge the wrong-block alternative
or complete the Round107 deliverable. Status: target not yet established.
