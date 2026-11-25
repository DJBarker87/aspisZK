Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`; terminal-arm target not proved.

Round 320 (`6121dfbe481`) is accepted as partial. Its record and scope were read first; no round-321 record existed. The fetched `origin/future-version` was already an ancestor, so no merge commit was needed. Earlier Lean sources and all shared layout modules are unchanged.

Lead audit of round 320: `campaign_bound_NK` and `campaign_work_bound_all` quantify over a FIXED injective honest seed tape `t : Fin n → State`, after the campaign C is fixed. Their probability is over the oracle only. They hold for every distinct tape, but distinctness is a condition on honest randomness, not a restriction on the adversary. The ask-read budget is `AdvBudgetNK item29Node C D (decision separatedNode) Q_H`; its definition quantifies over injective tapes. The old endpoint statements are pointwise by design. This round leaves them intact and supplies averaged corollaries beside them.

V1 delivered. `seedCollision n = choose(n,2)/2^256` uses this lane's n independently uniform State seeds, including zero. It does not use the salt lane's 8n nonzero seeds or denominator `2^256-1`. `seed_collision_bound` reuses the already proved uniform-State birthday bound `Round196.seeds_not_injective`. No previous collision proof is replayed. `average_of_injective` splits tapes into the injective case, using the pointwise bound, and its complement, using the probability cap.

`campaign_bound_seed_averaged` (`AspisRR321Seeds.lean:53`) proves, for every fixed C, D and fallback satisfying the existing ask-read budget,

    mean (fun t : Fin n → State =>
      nodeCampaignWin D (prodNK item29Node (Round196.extTape t) C D
        (decision separatedNode) fallback) k)
      <= campaignBound Q_H k n + choose(n,2)/2^256.

`campaign_work_seed_averaged` (`:66`) proves the same left side at most

    (Q_H + k + n)/2^100 + choose(n,2)/2^256.

There is no tape or injectivity premise in either corollary. C is outside the seed mean and cannot be chosen as a function of t. Oracle probability remains inside `nodeCampaignWin`; the outer finite mean is exactly the model's uniform product seed law. The budget need not hold on colliding tapes because their entire probability is charged. This is a model campaign bound, not a terminal-arm or source-refinement theorem. The unchanged work count is t = Q_H + k + n.

The correction's size in units of `2^-100` is compiled in `seed_units_one` (`:77`) and `seed_units_large` (`:80`):

| n | Seed-collision correction | Units of 2^-100 |
|---|---|---|
| 1 | 0 | 0 |
| 2^20 | 549755289600 / 2^256 | 549755289600 / 2^156, approximately 6.0185253365e-36 |

V2 partial, with actual honest-visit read classification delivered. `AspisRR321Observers.lean` parameterises received roots, all structured observers, the source footprint, simulator and ownership observer. `execute_eq_raw` joins structured execution to the erased-event fold at the same node function. `observers_at` (`:109`) proves the source fields agree with their observers. `source_replay_log` (`:120`) identifies observed answers with the actual replay log. All previous observer and simulator instances are proved equal to `Round47`'s definitions.

`AspisRR321Receipts.lean` parameterises `receivedAt`, shared logs, node receipt addresses and tree validity. It proves the old instances, covered leaf receipts, leaf/node logging including cached answers, and the received-query witness. `accepted_reuse_query` (`:170`) attaches the new ownership observer's accepted reused root to the exact query event and preceding replay table; it does not identify that query with a completed saving instance. `node_receipt_logged` (`:193`) attaches an actual node event to its shared log.

`AspisRR321ReplayFacts.lean` proves the generic exact replay-table/log facts. `AspisRR321TreeValid.lean` proves indexed build validity and complete tree coverage at arbitrary node functions; `item29_indexed_valid` discharges the history-table agreement from completion. `AspisRR321Honest.lean` extends validity through the whole transcript/opening suffix, proves `joint_wellformed`, and joins the honest observer's answers to the program's issued log, including the item-29 height-18 instance. `joint_replay_log` is at line 126.

`AspisRR321Classification.lean` parameterises the source Frame and ReadOfKind predicates and proves their old instances. `honestReadsClassified_old` (`:153`) is an equivalence with the existing `Round89.HonestReadsClassified`; no old classifier is assumed for new code. The new node kind has length 66 and leading byte 18. All non-node source signatures are retained. `AspisRR321ReadFacts.lean` supplies actual leaf/node receipts and height witnesses. `AspisRR321Classified.lean` proves every issued read has exactly one kind, through publication and `callCodeN`; `item29_call_reads_classified` is at line 175.

`genNK_visit_reads_classified` (`AspisRR321Visits.lean:140`) is generic in node and decision. It proves the visit's call is an evaluation of the actual code, its history table agrees with the oracle, its returned log equals its issued log, and every entry of that log has exactly one source kind. Its item-29 instance (`:156`) uses `item29Node` and `decision separatedNode`, for arbitrary campaign, tape and oracle, without injectivity or an adversary-content condition.

V2 remains partial: the full `HonestRunsClassified` conjunction, completed-root/provider and conditional-law transport, cross-call instance ownership and the downstream authentication/terminal joins are not claimed. A unique read kind and a valid honest tree do not alone establish those consumers. V3's per-submission freshness equivalence and summed comparison with selectedFreshScore are not proved. V4's `RR_end_NK`, its work-count endpoint and all five terminal-consumer declarations are not proved. No substitute terminal observable is introduced.

Hypotheses: the two averaged endpoints retain only the existing structural ask-read budget; none is added. Generic averaging uses a nonnegative bound, probability cap and pointwise injective-case theorem, all discharged for the endpoint. Generic read uniqueness uses only node length and leading-byte shape, both discharged for item29Node. Honest height 18 is the existing model configuration, not an adversary condition. Oracle/table agreement is discharged at the actual visits. Local event membership, log lookup, tree validity and prefix splits are the stated inputs of receipt and induction helpers, proved for the concrete honest executions. CodeVisits and VAgree are proved structural invariants, never endpoint premises. No provider, classification, freshness, query-content or submission-content conclusion is assumed. Every full theorem statement and source line is in `RR-LEAN-ROUND321-STATEMENTS.md`.

Validation: 19 focused capped X20 attempts; all ten current-source modules have exit-0 receipts and accepted axioms propext, Classical.choice, Quot.sound or subsets. Receipts, including failed attempts, are in `RR-LEAN-ROUND276-RECEIPTS.json`, with target, source sha256, source revision, attempt, exit, wall time, peak RSS, swap, cap, axiom output and ordered relative LEAN_PATH. The path list is `RR-LEAN-ROUND321-LEAN-PATH.txt`. Maximum RSS was 4541004 KiB; swap was zero. Each scope used MemoryHigh 6 GiB, MemoryMax 8 GiB and MemorySwapMax 0. Two classification attempts exhausted the default heartbeat limit; the replacement factors the signature proof and replaces broad contextual simplification with explicit node/non-node cases. One intermediate simplification reached the default recursion limit and was replaced with targeted signature simplification. No limits were raised. Other failures were local elaboration errors. No memory-killed job, unchanged-source retry, package replay or full regression occurred. Unchanged predecessor evidence was reused. All started jobs completed; no background job remains.

V5 performed last, compile-free; `RR-LEAN-ROUND321-SCOPE.md` audits the proved campaign and visit-classification frontiers. The requested final theorem does not exist, so its cone cannot be certified. No shared-module switch is assumed.

Stopped within V2 after the concrete genNK honest-visit read classifier. Next: complete the retained honest/provider/authentication joins, then V3's freshness equivalence and sum, then V4. The real program and any bit figure are out of scope.

landing check exits 0.

Status: target not yet established.
