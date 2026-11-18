# RR-LEAN round 111 — E_i inclusion

The ONE deliverable is established in the conditional authored operational model.
No campaign mass bound or instantiated-client security claim is made.

Merged origin/future-version first, fast-forward **6d6be1a7711 → 2ad56fdcd1b**,
fetch and merge exit0. Final fetch/merge exit0, already up to date at the same
target. Read the complete /Users/dominic/ZK/AGENTS.md, worktree AGENTS.md,
Round55's thirteen obligations (RR-LEAN-20261116.md:3914 onward), and the entire
Round110 lead review (RR-LEAN-ROUND21.md:7580). Client pin remains
**aee17fea8c4c1a015fe04de70cef1a283be2519e**, verified to be an existing commit.
Six new Lean modules; no existing model, event, selector, library, emitted Lean,
Rust or key changed. The specifically requested master-record append is the
only existing-file modification.

## Exact claim and indexing

`AspisRR.Round111.earliest_E_i_inclusion`,
`lean/refine/AspisRR111Inclusion.lean:20`, has precisely Round110's data and
operational premises, and quantifies EVERY `Round56.Candidate D z p q kind k v`.
It returns the same earliest Q22 cut f at chronological index j, its block d,
its paid-family or ONE-final-slot index i, the actual unparameterized chosen
selection, and `E_i D H T i`. It retains earliest freshness across all eight
block addresses, `chosen.block = d`, `slotCut D H T i = some f`, family membership,
the existing `Q_H + Q_S + 1` count, and the selected S's `264*k` cap.
All complete statements, definitions and proofs, with file:line, are in
**RR-LEAN-ROUND111-STATEMENTS.md**; nothing is abbreviated there.

`E_i` is defined at `AspisRR111SelectedScanner.lean:79`. At the uniquely determined
slot cut, the existing Round110 prefix-only selector returns s, `Eligible'`
holds, and the selected chain's actual bounded scanner output lies in
`S = Round73.opened f (s.owner.2.1,s.kind.val)`. Its witnesses f and s are fixed
by Option equalities, not arbitrary post-selection choices. It has no p, q,
candidate kind or accepted-proof parameter.

`selectedStart` (same file:23) chooses a chain start from strict-prefix producer
data ONLY. `chainStart_unique` proves off the existing Collision that every
such prefix certificate at the selected block/address has the same absorb and
starting answer. Thus using a certificate from the accepted candidate to prove
coverage also covers the deterministic prefix-selected start. Neither selectedStart
nor Eligible' takes the oracle, current answer, scanner result or S as input.

`scanner` (`AspisRR111Scanner.lean:16`) is the existing bounded Q22
`QueryFirstRead.result` on the actual eight squeeze blocks and advances,
with the selected start. Failure remains failure. `row31_output` and
`accepted_scanner` prove that this scanner returns exactly the list of the
actual candidate's decoded q coordinates. `scanner_inside` transports that
list to S without changing the kind2 pullback, duplicates, carrier or decoding.
The event evaluates the scanner with `Round56.oracle z`, the existing log-replay
oracle. The candidate bridge uses the existing replay-run equality; this is
the same oracle used to decode q in `Round56.Candidate`, not a new sampler law.

`slotCut` (`AspisRR111IndexedEvent.lean:21`) is deterministic: paid index i uses
paid[i]; index paid.length is ONE final slot and uses the earliest of the final
proof's eight actual Q22 addresses; the final cut must have verifier origin and final completed-call inventory; other indices give none. `slotCut_eq` proves
that Round110's earliest cut is exactly this cut, using cuts_log and the existing
all-eight-address freshness. The final slot is not an existential union over
verifier cuts. `finalIndex` uses the complete final proof/observation to identify
that index; no stopping-time or independence assertion about this selector is
made here. Chronological j and family i are distinct and are both retained.

## Every theorem and every hypothesis

All ten theorems are model mathematics/operational transport. None is an emitted
source-helper refinement, source-to-model refinement, composed security theorem
or artifact-attached endpoint. Names below are in `AspisRR.Round111`.

| Theorem; file:line | Every Prop premise and justification | Establishes |
| --- | --- | --- |
| row31_output; AspisRR111Scanner.lean:26 | `erase (pf 31) = payload b`: message-shape interface, derived by the accepted parser in consumers. | Exact sampler/scanner equality, including failure. |
| accepted_scanner; AspisRR111Scanner.lean:39 | Actual reached-transcript `queries = some q`; the same row31 payload shape. Both come from accepted_detailsSR33 and accepted_prefix in the candidate consumer. | Actual bounded scanner returns List.ofFn q.val. Acceptance is not otherwise required by this helper. |
| scanner_inside; AspisRR111Scanner.lean:70 | Scanner returns that coordinate list; rawChoice q subset S. These are derived by accepted_scanner and Round110 chosen-chain coverage. | Every actual scanner coordinate lies in S. |
| accepted_prefix_scanner; AspisRR111PrefixScanner.lean:24 | Actual run40 accepted; parseReachedS gives p; actual queries gives q; total-first-read bound Q; no actual-log Coll iv Q; d<8; exact split at actualQueryInput d; rawChoice q subset S. These are local interfaces already derived from accepted details, the actual earliest cut, budget/collision exclusion and chosen-chain coverage. | ChainInside: actual strict-prefix producer certificate and actual scanner-inside S. No caller chain receipt is required. |
| candidate_cut_scanner; AspisRR111CandidateScanner.lean:19 | Actual erased experiment accepted; Candidate D z p q kind k v; actual total-first-read bound Q; no Collision; cuts[j]=some f; actual Q22 address at d; rawChoice q subset S. These are all outputs/premises of the accepted earliest-cut consumer. | The same ChainInside for the candidate's replay oracle. |
| slotCut_eq; AspisRR111IndexedEvent.lean:30 | Actual cuts[j]=some f; Q22 address at d; every block address absent before j; paid-slot equality OR i=paid.length with verifier origin and final inventory. All are outputs of Round110 earliest_chosen_coverage. | Deterministic slotCut equals that f. |
| selectedStart_spec; AspisRR111SelectedScanner.lean:27 | Eligible' f s, from the actual prefix selector. | Its selectedStart has a strict-prefix ChainStart certificate. |
| chainStart_unique; AspisRR111SelectedScanner.lean:37 | Prefix sublog containment; containing-log consistency with H; total-first-read bound Q; no containing-log Coll; two prefix ChainStart certificates at the same address and finite block d. Generic shape interfaces, discharged by actual cut_prefix, replay consistency and existing budget/collision premises. | Both starts equal, by Round110's prefix-restricted overlap (also deriving equal absorbs internally). |
| selected_scanner_inside; AspisRR111SelectedScanner.lean:59 | Same sublog, consistency, total budget and noColl; actual Eligible'; derived ChainInside. All discharged in the final theorem. | The deterministic selectedStart's scanner output is inside the ACTUAL selected owner/kind S. |
| earliest_E_i_inclusion; AspisRR111Inclusion.lean:20 | See exhaustive unchanged list below. | Every candidate lies in E_i at the exact earliest cut's family index; retains count and cap. |

The final theorem's complete Prop-premise list, unchanged from Round110:

- `ChronologicalProviderFixed n c code`: named chronological-provider precondition.
- `ConditionalTableLawFixed (Round47.simulator runs) n code`: named joint-law precondition.
- `Round71.SourceOpeningBudget code`: named source-opening-budget precondition.
- `Round95.HonestRunsClassified code z.2.2.2`: named accepted operational-model honest-run classification.
- Universal total-first-read bound: for every K, `firstReads emptyTable (eval K (erase T)).1 ≤ Q`.
- `RootSplit.ReusedAccept (Round47.own T) (eval H (erase T)) coins`: requested accepted-reused event antecedent.
- `¬Round64.MissingLabelSHA2 D z`, `¬Round56.Collision iv Q z`,
  `¬Round67.DuplicateHonestLeaf z`, `¬Round80.Outside2 D z`, `¬Round56.Reuse D z`:
  the SAME five event exclusions as Round110. Outside2 packages candidate-scoped
  OutsideAt2 and Reuse packages ReuseAt; no pointwise event is renamed/weakened.
- Actual `hashCalls ≤ Q_H` and `Round75.samplerReads H T = Q_S`: unchanged named work-accounting premises.
- `Round56.Candidate D z p q kind k v`: the requested universally quantified candidate antecedent.

H, x0, iv, n, c, Q, Q_H, Q_S, sample, runs, code, nc, pc, adv, D, coins,
p, q, kind, k and v are data arguments. No field, callback, structure or new
contract carries E_i inclusion, chain agreement or coverage as an assumption.
The local coverage-interface premises are discharged by Round110 in the final
theorem, not exported as new accepted-game premises. No independence hypothesis,
PlatformWord64 or emission external contract is introduced. Before/after:
Round110 returned Eligible', chosen.block=d and rawChoice q subset chosen S;
Round111 derives actual scanner equality, deterministic slot/start selection and
E_i under exactly that same accepted-game premise list.

## Validation and receipts

**RR-LEAN-ROUND111-RECEIPTS.json** retains ALL ten attempts: exact target,
command, committed revision and verified source SHA256, expanded X20 LEAN_PATH,
exit/wall/peak RSS/swaps, raw stdout with every #print axioms, and raw cgroup
limits, memory events and admission/reservation receipts.
**RR-LEAN-ROUND111-COLLECT.py** only reads existing receipts and reproduces this
index plus complete line-numbered source statements; it never launches a build.

| W/receipts/ attempt | Target | Exit | Wall | Peak RSS KiB | Swaps |
| --- | --- | ---: | --- | ---: | ---: |
| rr-r111-scanner-1 | AspisRR111Scanner | 1 | 0:04.64 | 4431896 | 0 |
| rr-r111-scanner-2 | AspisRR111Scanner | 0 | 0:02.31 | 4439340 | 0 |
| rr-r111-prefix-1 | AspisRR111PrefixScanner | 0 | 0:02.41 | 4442044 | 0 |
| rr-r111-candidate-1 | AspisRR111CandidateScanner | 0 | 0:02.23 | 4438476 | 0 |
| rr-r111-index-1 | AspisRR111IndexedEvent | 0 | 0:02.23 | 4438308 | 0 |
| rr-r111-selected-1 | AspisRR111SelectedScanner | 0 | 0:02.36 | 4436356 | 0 |
| rr-r111-inclusion-1 | AspisRR111Inclusion | 0 | 0:02.31 | 4438104 | 0 |
| rr-r111-index-2 | AspisRR111IndexedEvent | 0 | 0:02.30 | 4438212 | 0 |
| rr-r111-selected-2 | AspisRR111SelectedScanner | 0 | 0:02.18 | 4437404 | 0 |
| rr-r111-inclusion-2 | AspisRR111Inclusion | 0 | 0:02.38 | 4437620 | 0 |

W=/home/dombarker/project-offloads/future-version-20261111. Every launch checked
p0/HOLD and the wrapper checked it again. Each ran alone through
`FV_CAP_G=8 bash W/fv_slot.sh ATTEMPT 180 bash W/p0/rr/rr50-compile.sh MODULE REV`:
`lean -j1 -M7000 -DElab.async=false -o W/p0/rr/objs-x20/MODULE.olean.new W/p0/rr/src/MODULE.lean`,
then atomic rename on success. MemoryHigh=6GiB, MemoryMax=8GiB,
MemorySwapMax=0; no OOM, raised cap or HOLD bypass. Only committed sources were
staged to the lane directory. New source files were staged as .new then renamed;
no object tree was copied and no retired overlay was used.

Final indexing/selected/inclusion evidence is index-2/selected-2/inclusion-2.
After the first inclusion compile, a statement audit restricted the final slot
to verifier origin and final inventory, using premises already provided by
Round110. The changed index module and its two dependents were recompiled;
there was no unchanged full regression. Raw index-2 argv/stdout has a mistyped
revision label `a0`; the collector explicitly corrects the actual source revision
to **a137c5dc38c**, verifying the receipt's SHA256 against `git show` at that
commit. Raw evidence is preserved. This correction changes no proof evidence.

Final #print axioms for ALL TEN theorems are exactly
`[propext, Classical.choice, Quot.sound]`. No emission external occurs.
The failed first scanner elaboration (missing absorb-byte rewrite and match
reduction) is retained, including its diagnostic sorryAx; it has exit1 and is
not validation evidence. Its source was changed before retry. No exit0 final
source contains sorryAx. A few non-failing unused-simp/deprecation warnings
are retained in raw receipts.

Compiled smallest generic scanner first, then dependent prefix/candidate,
indexing/selected-start, and final inclusion. Reused unchanged Round110
eligibility/coverage/overlap and prior X20 dependencies by reference. No package,
manifest, Rust, emitted-Lean, SBF, runtime, adversarial or arithmetic regression
was replayed. No generated certificate was built. No pinned emitted source was
read or used as a new refinement premise; pinned-emission checks are not claimed.
The X20 environment is the required environment; no Pool-dependent X21 credit is
claimed. review_landing.py is recorded separately in RR-LEAN-ROUND111-LANDING.json.

Obligation4 remains DONE at the Round90 lead-accepted conditional authored-model
scope; its premise/conclusion is unchanged. Obligation9 remains OPEN overall:
this round closes E_i inclusion only. The indexed-law specialization, campaign
sum and epsilonCoverage attachment remain. In particular finalIndex has not
been assigned a fresh conditional distribution by this deterministic proof.
No factor24 replacement, post-selection independence or alternative count is
claimed. Obligations10–13; joins(2)/(3); the endpoint; Rust conformance are
explicitly out of scope. Next deliverable: the campaign sum for these SAME E_i
with the paid-family plus ONE final-slot count. Status: target not yet established.

## Landing review

`RR-LEAN-ROUND111-LANDING.json`: review_landing.py HEAD origin/future-version,
exit0, wall0.427s, reviewed9704bce0c7d against2ad56fdcd1b, trial merged tree
c76a13b17fee. Six of six committed Lean sources have clean exact-source X20
compile entries. No missing source hash, successful committed-source sorryAx,
unsound construct, raised limit, co-author line or out-of-lane change. Only the
authorized master append is non-additive. Four `decide` lines merely package
propositional predicates as Bool; no bare decide proof or large normalization.
X21 notices are informational; no Pool-dependent credit. This review does not
prove a probability law. Changes after review are record-only.
