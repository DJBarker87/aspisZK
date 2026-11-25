Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`; terminal-arm target not proved. FORMAT CHECK: `Round325.RR_end_NK` has a previous-format-free statement and definitional closure; the five requested terminal-consumer ports are absent. Standalone terminal residual estimates remain unproved.

Round 324 (`1acd8fc5b0c`) was read first; no round-325 record existed. Its accepted indexed freshness equivalence, exact summed identity and node-event inclusion are retained without replay. The fetched `origin/future-version` was already an ancestor, so no merge commit was needed. Earlier Lean files and shared modules are unchanged.

Contract text, owner decision 34, 25 November 2026: “each honest spend the attacker observes counts as one unit of attacker work, alongside each hash query and each submitted proof.” The count remains t = Q_H + k + n. No earlier definition, theorem or premise is changed. The real program and any bit figure are out of scope.

X1 delivered at the model level. `AspisRR325Observable.lean` defines executable `recordedWords node`, extraction, KSFailure, WinRR, weakMass and terminalMass with the node supplied. The original executable transcript-frame replay is retained; recorded Merkle-node recovery is parameterised. `recordedWords_old`, `extract_old`, `KSFailure_old`, `WinRR_old`, `weakMass_old` and `terminalMass_old` prove exact previous-node instances, including dV_aspisR33 for the old terminal experiment. `reused` uses `Round321.own node`; its old instance is proved separately. `failure_root_split` is the corresponding pointwise fresh-failure/reused-accept split.

`AspisRR325Semantics.lean` defines the candidate, availability, owned, raw reuse, outside, missing-label and terminal-preimage classification at the selected node. In particular, owning reads use the node's event widths and received answers, availability uses the node's completion observer, and terminal replay uses the explicit decision. `events_old` proves all five displayed old event instances. `AspisRR325Residuals.lean` defines the parameterised terminal-only acceptedResidual and TerminalMissingTarget and proves their old instances. The duplicate-save event is reused unchanged: its defining data are structured saves, distinct coordinates and equal leaf addresses, without a node interpreter or old observer.

`AspisRR325Frames.lean` proves the missing extractor bridge at the SAME node function. `accepted_canonical_valid` derives the required proof-row validity from actual acceptance under decision verifyNode. The raw replay and protocol frames are invariant under erased-proof equality, so `recordedWords_accepted` identifies executable replay recovery with RoundKS79.wordsFromRun at the same supplied node on each actual accepted prefix. No equality between different formats, old/new observers or old/new extractors is assumed or claimed. Generic local `recordedWords_eq` has the explicit ValidPrefix domain; the accepted endpoint discharges it through canonicalisation, rather than restricting adversary submissions.

X2 delivered for the indexed terminal-failure observable, with a stronger direct event inclusion. `terminalFailureK` observes each submission at its own verifier boundary and preceding actual-call cut; it keeps the original new-statement conjunct and executable extraction failure. `terminal_entry_event` identifies each such event with the node-parametric WinRR; `terminal_entry_old` identifies its previous-node instance with the original WinRR. This is an indexed extension because the old single-terminal weakMass has no OutcomeK carrier.

`AspisRR325Replay.lean:16`, `blocksAt_congr`, proves that replay needs only addresses actually issued by the blocks. `blocks_replay` then reconstructs the exact actual blocks from the observed genNK log. No final cut-log equality is used. `campaign_recordedFails` identifies executable and protocol extraction failure for every actual campaign member by selecting its prefix prover. `terminalFailureK_campaign` includes the entire indexed terminal-failure event in the node-extractor campaign union, including failures whose roots are reused. Therefore this particular failure endpoint needs no additional residual loss. This is not a proof that standalone semantic residual events have probability zero.

`item29_terminal_campaign_mass` integrates that inclusion under the ACTUAL erased genNK law, using finite-support oracle-observation comparison, one lazy shared table and one shared extractor coin vector. It does not substitute the campaign's probability law for genNK's law. `terminal_seed_averaged` composes it with round 321's seed-averaged campaign theorem. The campaign, decoder and fallback are fixed outside the seed mean.

The requested freshness count is also preserved. `AspisRR325Fresh.lean:17`, `recordedFreshScore_campaign`, specialises round 324's exact identity to the new executable node extractor and node observer, retaining duplicates and the cut. `recordedFresh_campaign` proves positive-count event inclusion; `item29_fresh_campaign_mass` integrates it under actual genNK. `positive_indicator_le_count` in `AspisRR325End.lean:18` explicitly bounds the positive-event indicator by the count. Neither the count nor its expectation is identified with the campaign union indicator.

X3 delivered for that indexed terminal-failure endpoint; the requested standalone terminal-residual expansion remains partial. `AspisRR325End.lean:39`, `RR_end_NK`, has ONLY the structural ask-read budget as a security premise. It bounds the actual seed-averaged terminalKMass, rather than merely renaming a campaign-only theorem. Write

    Q = Q_H + 786507*n + 1111*(k+1),
    B = Q + 1111*(k+1).

The bound lists

    (0.028321875*Q_H + 0.152*k + 0.16365*n)/2^100
      + 6*B^2/2^256 + BinCombinedMerkleCollision.kappa B
      + choose(n,2)/2^256.

The second collision term is exactly another 6*B^2/2^256. The total read count includes honest calls and every verifier pass; Q_H counts only the permitted structural adversary reads. There is no injectivity premise at this averaged endpoint. No term limits adversary query contents or submitted bytes.

The direct inclusion covers every terminal extraction failure, so the bound adds no separate accepted-residual, terminal-preimage, duplicate-save, outside, raw-reuse or extra full-log-collision loss. This fact does NOT establish the standalone numerical targets for those events and does not complete the separately requested five-consumer proof route. For that route, `reused_inclusion_with_reuse` and `reused_mass_with_reuse` expose every named residual under arbitrary node and decision, including the still-retained raw reuse alternative. No named residual is silently dropped. Removing that alternative and proving the scalar residual bound remain open; no negligibility claim is made for the unbounded standalone residuals.

The exact size table for the delivered failure bound is compiled, including the seed correction:

| (Q_H,k,n) | Bound |
|---|---|
| (0,1,0) | 0.152/2^100 + 12*4444^2/2^256 |
| (0,1,1) | 0.31565/2^100 + 12*790951^2/2^256 |
| (2^40,2^20,2^20) | (19462851166208/625)/2^100 + 12*1926553929902^2/2^256 + 549755289600/2^256 |

`RR_end_NK_work` proves the corresponding bound t/2^100 + choose(n,2)/2^256 for all counts, using the unchanged t = Q_H+k+n. All three affine coefficients allow that corollary; the seed correction remains explicit. This is a model failure probability statement, not a real-program security figure.

X4 not delivered. None of the five requested item-29 terminal-consumer declarations is claimed: reused_inclusion, reused_mass_composition, residual_bound_one, RR_end_one_collision_charged, RR_end_one_collision_duplicate_reuse. The new helpers whose names end in with_reuse explicitly retain that additional mass and are not advertised as ports of the stronger old statements. The concrete next work is to discharge raw reuse into duplicate/collision with the accepted indexed authentication, port the scalar terminal-only residual bound, then compose the five consumers with their node-parametric targets. The stronger extractor-failure RR_end_NK above does not by itself discharge those separate obligations.

Hypotheses. The averaged RR_end_NK and work endpoint retain only AdvBudgetNK at item29Node and decision separatedNode. The generic execution, event and mass joins require no budget, provider, root-injectivity, adversary-content or seed-injectivity premise. campaign_recordedFails selects an actual campaign member; accepted_canonical_valid and recordedWords_accepted analyse the actual accepting branch. blocksAt_congr takes pointwise agreement on issued addresses, discharged by oracleOf the actual consistent log. recordedWords_eq takes proof-row validity only as a local domain lemma; the accepted bridge derives its instance. failure_root_split takes the win event being split. Positive-count lemmas take positivity only as the antecedent of an event inclusion. Generic root/observer/decision arguments specify the computed experiment rather than assuming any transport or probability conclusion. The residual union helpers have no event-mass hypothesis. Full statements and source lines for every theorem are in `RR-LEAN-ROUND325-STATEMENTS.md`.

Validation. Fifteen focused capped X20 attempts are recorded in `RR-LEAN-ROUND276-RECEIPTS.json`; all eight current-source modules have exit-0 receipts. Current axiom outputs use only propext, Classical.choice and Quot.sound, or subsets. Maximum RSS was 4715180 KiB; every attempt reports zero swap. Scopes used MemoryHigh 6 GiB, MemoryMax 8 GiB and MemorySwapMax 0. Every receipt has module/source sha256, committed source revision, unique attempt, exit, wall time, peak RSS, swap, cap, axiom output, ordered relative LEAN_PATH and the sha256 of `RR-LEAN-ROUND325-LEAN-PATH.txt`. Each source was committed before compilation. Six failures were local elaboration/simplification errors; each replacement changed source. The final Observable attempt added the previously missing childrenNode_old axioms audit. No limits were raised, memory-killed attempt occurred or unchanged-source compile was repeated. No package-wide replay, full regression, arithmetic release gate or source/runtime suite was started. Accepted predecessor evidence was reused. All started jobs completed; no background job remains. The lane workspace footprint was 291668 KiB.

X5 performed last, compile-free, in `RR-LEAN-ROUND325-SCOPE.md`. RR_end_NK's statement closure selects only the new node/decision/extractor path. The full imported source inventory explicitly retains older definitions and old-instance lemmas; it is not mislabelled as a previous-format-free import cone. The delivered terminal-failure theorem has the same actual-node execution and extractor closure. The requested five-consumer terminal theorem is absent, so its cone cannot be certified.

Stopped before the five terminal-consumer ports and their standalone residual estimates. The indexed node failure event, its actual-law integration, seed-averaged budget-only bound, size table and work corollary are delivered. The real program and any bit figure are out of scope.

landing check exits 0.

Status: target not yet established.
