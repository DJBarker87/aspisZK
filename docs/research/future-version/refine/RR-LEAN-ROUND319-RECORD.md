Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`; terminal-arm target not proved. The proved fallback is **7424.544928125 per honest call**, above one unit of 2^-100. FORMAT CHECK: the final campaign bound retains the previous-format honest tree through `Fixed.nodeAddress`; the verifier uses `decision separatedNode`.

Round 319 continued from accepted partial round 318, `08f402b21a8`; no round-319 record existed. The round-318 record and scope were read first. `origin/future-version` was merged before proof work, producing `445caec95a2`. No earlier Lean source was changed. This round is partial: the exact-once route accounting and an unconditional fallback campaign bound are proved; the requested sharper honest-route bound, `RR_end_NK`, and the terminal-arm target are not proved.

Lane contract text, owner decision 34, **25 November 2026**: “each honest spend the attacker observes counts as one unit of attacker work, alongside each hash query and each submitted proof.” Thus the lane's work count is **t = Q_H + k + n**, with adversary-only hash reads Q_H, submissions k, and observed honest calls n. It is an accounting rule, not a credit. `attackerWork` is defined beside the existing accounting statements in `AspisRR319Bound.lean:25`; no existing Lean definition of t is changed. `attackerWork_zero` proves that the old count Q_H + k is its n = 0 case. It does not transport an old-decision probability theorem to a new execution.

T1 partial, exact-once accounting delivered. `campaign_route_exact` (`AspisRR319Once.lean:74`) proves, for k = m + 1, that the actual origin-marked campaign's complete segment route sum equals the chronological route weight of its marked prefix m. The decision is a shared parameter, so this applies at `decision separatedNode`. `campaign_tail_route_exact` is the boundary induction. Each new segment starts at the table produced by the earlier marked reads and their verifier pass. The replayed earlier occurrence is removed by `originSegmentAt_replay_next`; verifier tags update the table but contribute zero honest route weight. `route_repeated_zero` (`AspisRR319Replay.lean:58`) separately proves that any repeated tagged trace has zero route weight at the table already populated by that trace. No consistency, coverage, inertness, or query-content premise is needed for this cache statement.

The local honest program executes one joint program, with one 72-frame chain per call. The published wrapper adds no hash reads. This is a per-call analysis, not eight copies of the envelope. Round 318's chain envelope at most 0.16365 is reused unchanged. The previous-format tree has 262143 node reads that are not unconditionally decoder-dead. `joint_route_raw` and `call_route_raw` (`AspisRR319Honest.lean:28`, `:67`) prove the fallback

    rawCallCharge = perCall + 262143 * capMax.

`prefix_route_le` is a structural helper with opaque sample/code programs. The concrete instantiation `prefix_route_raw` discharges its local sample and call bounds with `sampler_route_zero` and `call_route_raw`. `campaign_route_raw` and `routeMass_raw` (`AspisRR319Campaign.lean:74`, `:90`) give, with no additional campaign premise,

    routeMassDec NodeDec D
      (originProdNKAt tape C D (decision separatedNode) fallback) k
      <= n * rawCallCharge.

`rawCallCharge_units` proves rawCallCharge <= (2375854377/320000)/2^100 = 7424.544928125/2^100. This is an upper-bound coefficient, not a lower bound on actual route mass. The sampler contribution is zero. The requested campaign-wide discharge of tree inertness and coverage needed for the smaller 0.16365 coefficient is **not delivered**. The raw bound does not assume those facts. No counterexample to that sharper campaign bound is claimed. In particular, the existing decoder-table witness for an old node is not promoted to a campaign counterexample.

T2 partial. `campaign_bound_NK_raw` (`AspisRR319Bound.lean:60`) combines `campaign_split_NK_separated`, Z <= Q_H from round 318, and the proved routeMass_raw. Its statement is about `nodeCampaignWin` of the concrete separated `prodNKAt`, not yet the selected-freshness score or terminal arm of genNKAt. For the injective-tape case already quantified by AdvBudgetNKAt, and only the two count budgets, it proves

    nodeCampaignWin <=
      (0.028321875 * Q_H + 0.152 * k + 7424.544928125 * n + 0)/2^100
      + 6 * (Q + (k+1)*1111)^2/2^256
      + kappa (Q + (k+1)*1111).

All four affine constants are in units of 2^-100. Q bounds total reads of the campaign prover, including honest reads; it is not Q_H. The k*2^-126 term is included in the 0.152 submission coefficient. The collision terms remain explicit without a parameter-range restriction. `raw_affine_exceeds_work` (`:80`) proves that the affine bound already exceeds (Q_H+k+n)/2^100 at (0,1,1). The obstructing coefficient is chRaw > 1. This only blocks a universal D4 comparison from this fallback; it establishes neither an actual violation nor impossibility of a sharper proof.

Size table: the middle column is the affine part multiplied by 2^100. To every row add the explicit collision contribution U(Q,k) = 2^100 * (6*(Q+(k+1)*1111)^2/2^256 + kappa(Q+(k+1)*1111)). Since a concrete bound for Q in terms of these three counts has not been ported here, U remains parameterized by the total-read budget; these are not full numerical probabilities.

| (Q_H, k, n) | Affine units | Work units | Collision units |
|---|---:|---:|---|
| (0, 1, 0) | 0.152 | 1 | U(Q,1) |
| (0, 1, 1) | 7424.696928125 | 2 | U(Q,1) |
| (2^40, 2^20, 2^20) | 38925589889.024 | 1099513724928 | U(Q,2^20) |

T3 not delivered. The per-submission and summed freshness comparisons for genNKAt, the selectedFreshScore cut connection at the separated decision, and all five previous-decision declarations in `AspisRR165TerminalEnd.lean` remain to be ported. No old-execution theorem is substituted. There is no new `RR_end_NK` declaration.

T4 delivered last, compile-free: `RR-LEAN-ROUND319-SCOPE.md` identifies actual previous-format dependencies of the proved campaign frontier, lists the conservative import-cone definitions naming old decisions or node inputs, and names all five terminal-consumer declarations fixing dV_aspisR33. The new campaign theorem still substantively depends on the old honest-tree grammar; no previous-format-free closure is claimed.

All 24 full theorem statements and the new definitions, with file/line references, are in `RR-LEAN-ROUND319-STATEMENTS.md`. They are model/accounting results, not source refinements. Ordinary parameters are universally quantified. The exact-once tail lemma's hv, hi, hk identify a real prior boundary and remaining submissions. Generic helper hB, hs, hc are nonnegative charge, zero sampler weight and local call bound, all discharged for the concrete endpoint. Cache-helper h and hq express table presence or membership; the repeated-trace endpoint discharges them. The final campaign theorem retains only AdvBudgetNKAt (ask reads), ht (the injective-tape budget case), and readBudget (total prover reads). No hypothesis restricts adversary submissions or query contents. No new trust assumption, execution-equivalence assumption, or terminal-event premise is added.

Validation: 15 focused capped X20 attempts, six clean exit-0 current-source module compiles. Every attempt is in `RR-LEAN-ROUND276-RECEIPTS.json`, with module, source_sha256, source revision, attempt, exit, wall, peak RSS, swap, cgroup cap, axiom output and the committed ordered relative path list's sha256. The list is `RR-LEAN-ROUND319-LEAN-PATH.txt`. All current-source audits use only propext, Classical.choice and Quot.sound, or a subset. Swap was zero; every scope used MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. `rr319-campaign-2` failed with kernel excessive memory consumption at 7168780 KiB RSS, wall 0:24.53. It was replaced by an induction over opaque generic sample/code programs, instantiated afterward; `rr319-campaign-3` exits 0 at 4458584 KiB, wall 0:05.55. No cap or Lean limit was raised. The other unsuccessful attempts were local elaboration errors; source changed before each retry. Imported unchanged results and their prior evidence were reused. No unchanged compile or full manifest replay was repeated. All started jobs completed; no background job remains.

Stopped after T1's exact-once accounting and unconditional fallback, T2's fallback campaign composition, and the T4 inventory. Next: discharge the honest-tree route with a valid campaign-wide inertness/exception argument or port the honest tree to the separated grammar with its required execution proofs; obtain a <=1 per-call coefficient, then complete the decision-parametric freshness comparisons and terminal consumer. The real program and any bit figure are out of scope.

landing check exits 0.

Status: target not yet established.
