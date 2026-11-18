# Round 106 — chosen-owner inventory; ONE deliverable incomplete

Status: target not yet established.

The requested three-part deliverable is incomplete. Obligation 9 remains OPEN.
No chosen-chain coverage theorem, accepted-event E_i inclusion, or campaign
sum is claimed. Obligation 4 remains DONE at the Round90 lead-accepted scope.

## Inputs and scope

Read the complete /Users/dominic/ZK/AGENTS.md, the thirteen-item list at the end
of Round55, and the Round105 lead review in RR-LEAN-ROUND21.md. Fetched and
merged origin/future-version before source work; both exit0, merge reported
Already up to date at initial HEAD 28b4ae72042. The final fetch/merge
integrated origin/future-version ae41a7ceb91d9d4d6fc64a26e459ffa6b91477ef
in b6fa3a3c9a4, with no tree change relative to its lane parent. This
explicitly distinguishes the initial merge report from the final target;
ae41a7ceb91 is a descendant of the initial HEAD, not its ancestor. Client pin
remains aee17fea8c4c1a015fe04de70cef1a283be2519e. X20 is used as requested.
No Pool-dependent, emitted-code or client-refinement credit is claimed.
No Rust, emission, Aeneas library, existing Lean module, model/event definition,
or key changed. New Lean and record files only, apart from the explicitly
requested append to RR-LEAN-20261116.md.

## Exact claim

The full line-numbered statement and proof, including every hypothesis, are
in RR-LEAN-ROUND106-STATEMENTS.md. AspisRR106ChosenInventory.lean:22,
AspisRR.Round106.earliest_chosen_inventory, is a conditional authored
operational-model theorem, not a source refinement or composed security bound.

For every same accepted candidate p/q/kind/k/v under the unchanged
Round105.earliest_prefix_attachment premises, it produces an actual earliest
cut f at chronological index j, a paid/final family index i, and the actual
unparameterized selector output chosen. It retains the actual stopped
selectProgram result, family membership and cardinality bound, and the paid
occurrence OR final-verifier-slot alternative. It proves:

- selectOwner on the strict completed-call data returns chosen.owner for
  chosen.root;
- that owner has an actual completed invocation at its selected occurrence
  and a Round56.Instance for chosen.root;
- openedPositions of THAT chosen instance at f equals its terminal inventory;
- the exact raw S = Round73.opened f (chosen.owner.2.1,chosen.kind.val) equals
  Round70.pullback chosen.kind.val of THAT terminal inventory;
- this S has cardinality at most 264 * Round71.k at f for the chosen instance.

The proof obtains the actual selector output through Round105, applies
Round96.selectOwner_spec and ownerAt_calls to that output, and reuses
Round96.inventory_eq. The accepted candidate's decoder and inventory theorems
are not re-derived. The source-opening cap is reused from Round73.opened_cap.
No successful-selection or inventory-equality hypothesis is added.

This establishes stability and the cap of the selected S, but **does not prove
that its root/chain is the accepted candidate's**, or that q is inside S.
It does not equate chosen.kind to the originally quantified kind. No original
Round105 output or event is weakened or replaced by this theorem.

## Every hypothesis and its justification

All are retained verbatim from the already authorized Round105 attachment:

1. ChronologicalProviderFixed n c code: existing operational provider premise.
2. ConditionalTableLawFixed (Round47.simulator runs) n code: the existing
   conditional joint-table law; no further independence/law contract is added.
3. SourceOpeningBudget code: the existing source envelope for the 264*k cap.
4. Round95.HonestRunsClassified code on these actual completed calls: existing
   honest code, structured events and instance-per-call wallet requirements.
5. For every K, total firstReads of erase T is at most Q: existing collision
   accounting on the whole experiment, not a paid-query replacement.
6. RootSplit.ReusedAccept for Round47.own T and the same experiment/coins:
   the accepted reused event being analyzed.
7. Absence of MissingLabelSHA2, Collision iv Q, DuplicateHonestLeaf, Outside2,
   and Reuse: the unchanged charged events in the brief's off-event branch.
8. hashCalls at most Q_H and samplerReads equal Q_S: existing paid accounting.
9. Round56.Candidate D z p q kind k v: the same accepted parsed candidate;
   universally quantified as in Round105, not a chosen-branch agreement premise.

H/x0/iv/n/c/Q/Q_H/Q_S/sample/runs/code/nc/pc/adv/D/coins and p/q/kind/k/v
are quantified data. There is no coverage, chosen-chain agreement, inclusion,
probability, disintegration or union-bound hypothesis or proof-carrying field.

## Exact remaining gap

Round105.Eligible gives freshness only of the current input, decodeRootAt at
chosen.block/chosen.kind, and a selected completed owner. Round103's accepted
candidate decoder (reusing Round98) proves its equation at the actual block d.
It cannot be applied at chosen.block merely because both decodes succeed.
The new theorem therefore does not assert chosen.block = d or
chosen.root = committedRoot p chosen.kind.val. Round103.chain_overlap requires
a framed chain receipt for both sides; Eligible does not itself provide that
receipt. No such receipt, block agreement or all-coordinate freshness is
introduced as a hypothesis here.

This is an unresolved proof/interface step, not a proved false obligation or
an accepted-domain counterexample. No STOP/counterexample ruling is claimed.
The requested ONE deliverable remains: establish chosen-chain/root agreement
from actual prefix data, derive coverage using the existing decoder and
Round96 selected_prior, prove the off-charged-event inclusion in the actual
E_i, and use Round104's proved disintegration to sum over selecting paid
indices plus ONE final verifier slot. Neither an existential branch sum nor
a sum over all verifier query positions supplies the requested count.
No E_i definition or epsilonCoverage campaign theorem is claimed this round;
no factor24 substitute or new law assumption is offered.

## Validation and receipts

RR-LEAN-ROUND106-RECEIPTS.json retains both attempts, complete argv,
source revision and SHA256, expanded LEAN_PATH, admission/reservation,
8GiB/no-swap limits, timing, peak RSS, swaps, stdout/stderr and axioms output.
The collector verifies every source hash against its committed revision.

| Target | Receipt W/receipts/ | Source revision | Exit | Wall | Peak RSS KiB | Swaps |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| AspisRR106ChosenInventory (intermediate) | rr-r106-inventory-1 | 8d3e6a607c0 | 0 | 2.41 s | 4436140 | 0 |
| AspisRR106ChosenInventory (final) | rr-r106-inventory-2 | dc3c394c63f | 0 | 2.36 s | 4436048 | 0 |

Final SHA256: 1d393640c145c25debdc4d65f1ca651b06beccb185693a4d92094f6cc4442b21.
The second source explicitly adds the raw-carrier equality; this was not an
unchanged regression rerun. Both audits print exactly
[propext, Classical.choice, Quot.sound]; no emitted external occurs.

Each launch checked W/p0/HOLD, also checked by the compile wrapper; it was
absent. Each used a fresh attempt and one capped scope at a time:

```text
FV_CAP_G=8 bash W/fv_slot.sh ATTEMPT 180 bash W/p0/rr/rr50-compile.sh AspisRR106ChosenInventory REV
lean -j1 -M7000 -DElab.async=false -o W/p0/rr/objs-x20/AspisRR106ChosenInventory.olean.new W/p0/rr/src/AspisRR106ChosenInventory.lean
LEAN_PATH=W/p0/rr/objs-x20:$(cat W/p0/rebuild-x20/final/lean_path_verifier_bind.txt)
```

W=/home/dombarker/project-offloads/future-version-20261111. MemoryHigh=6GiB,
MemoryMax=8GiB, MemorySwapMax=0. Overlay and read-only X20 roots were reused
by reference. No retired overlay, copied object tree, package/full-manifest
replay, emission/Rust/SBF build or arithmetic gate ran. Round96/98/103/104/105
proofs and clean cached evidence are reused. The new smallest module was
compiled directly; no independent new bridge was claimed to be proved.
The landing hygiene review is recorded separately; it cannot close obligation9.

Out of scope: obligations 10–13; joins (2)/(3); the endpoint; Rust conformance.
Next deliverable remains all three parts requested in round106.
Status: target not yet established.

Landing review: RR-LEAN-ROUND106-LANDING.json, review_landing.py HEAD origin/future-version, exit0, wall0.274s, reviewed b6fa3a3c9a4, trial merged tree1358ebecd32c. One of one new Lean sources has exact-source clean X20 evidence; no unsound constructs, raised limits, missing source hashes, co-author lines or out-of-lane changes. Only the authorized master append is non-additive. X21 is informational; no Pool-dependent credit. Subsequent changes are records only.
