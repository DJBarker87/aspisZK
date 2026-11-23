Proved: items 1 and 2 of the brief in black-box form, items 3 stated with its premises. The campaign experiment `AspisRR.RoundKS2.camp` (one adaptive adversary, one shared lazily sampled oracle, `k` submissions, each verifier pass counted in the log) is defined over the model's single-pass per-proof experiment, and `campaign_le_sum_ksEps` bounds its win probability by the SUM over the submissions of the per-proof endpoint `ksEps (Q_i)` at the prefix prover's own read budget `Q_i`; `campaign_le_total` gives `k * (Q_tot + 1) / 2^100` for `Q_tot <= 2^150`. Open: the additive form `(Q_tot + k) / 2^100` of the owner's campaign target does NOT follow from this composition (`sum_exceeds_target`); it needs the per-proof proof to be reopened. The real program, any bit figure and redirect resistance of observed proofs are out of scope.
Obligation note: advances the D4 campaign theorem (OWNER-DECISIONS-20261117 item 4, "Still owed"). Black-box composition over `k` submissions is proved; the additive `(Q_tot + k)/2^100` form is not established.

# RR-KS round 2

One new module in `lean/refine/`: `AspisRRKS2Campaign`. No earlier file is edited, no earlier theorem or premise is changed, and nothing constrains what the adversary submits or reads; a read budget is the only premise. Status: target not yet established.

## Item 1: the per-proof experiment and the campaign experiment

`AspisNumeric.rhs Q` (`lean/AspisNumeric.lean:24`) is the right-hand side of `AspisFailureBound.Joined.failure_bound40P_of_final`; `rhs_per_query` (:207) gives `rhs Q <= (Q+1)/2^100` for `Q <= 2^150`. The experiment it bounds is: one prover `P : Prover` (a program over one oracle `Bytes -> State`), one submitted input, one verifier pass, the failure observable `failureMass` (run accepted and the model extractor returns no witness, averaged over the extractor's coins), averaged over the lazily sampled oracle, with `Q` bounding the PROVER's own log: the verifier's reads are not in `Q`, they are charged inside `rhs` (`kappa (Q+1111)`, `verifierCharge40`). At the model's knowledge-soundness endpoint this is `Round190.single_pass_KS D P Q hq`: `lazyMean (HitMass.original D dV_aspisR33 P) emptyTable (failureMass . view) + queryScan(2^18) <= ksEps Q`, and `ksEps Q = AspisNumeric.rhs Q` by `rfl` (`ksEps_eq_rhs`, :261). The recorded two-pass experiment `exp` of `AspisFailureBoundModel` is bounded by the same expression; the single-pass form is used because a submission there is exactly "adversary reads, then one verifier pass".

Campaign experiment (`AspisRRKS2Campaign.lean`):
- `Adv` (:41): a function from the log so far and the verdicts so far to the program (a `Prover`) producing the next submission. Adaptive in everything the adversary has observed; deterministic as every `Prover` of the model is.
- `camp D d A n L h` (:54): `n` submissions in sequence; each is `record (HitMass.original D d (A L h))` (the adversary's reads, then one verifier pass), the log and the verdict list are updated, and the outcome lists, per submission, the cumulative log through its verification, the input and the verdict. One oracle, one log.
- `campMass` (:64): over one extractor coin vector, some accepted run has no extracted witness. `campaignWin D d A k` (:70) is its `lazyMean` over `camp D d A k [] []` from the empty table.
- `pre D d A i L h` (:45): the prefix prover: replays `i` submissions (adversary reads and verifier reads of the earlier passes, all counted in its own log) and outputs the `i`-th submission.
- `camp_get` (:89): for `i < n`, the `i`-th run of the campaign is exactly `eval H (HitMass.original D d (pre D d A i L h))` after the log `L`. `camp_prefix` (:115): the campaign's log begins with the log of every prefix prover. `camp_length` (:139): the outcome has `n` runs.

## Item 2: the campaign bound

- `campMass_le_sum` (:174): `campMass runs <= sum_{i<k} term i runs` for `runs.length = k` (pointwise union bound over submissions, then over coins).
- `lazyMean_sum_range` (:160), `mean_sum_range` (:152): linearity.
- `campaign_le_sum_ksEps` (:232): for every decoder `D`, adversary `A`, number of submissions `k` and budgets `Q : Nat -> Nat` with `hq : forall i < k, forall H, (eval H (pre D dV_aspisR33 A i [] [])).1.length <= Q i`:
  `campaignWin D dV_aspisR33 A k <= sum_{i<k} ksEps (Q i)`.
  Proof: pointwise union bound, `lazyMean_sum_range`, then for each `i` the lemma `OracleProgramLawExt.lazyMean_le_of_eval` between `camp` and `HitMass.original D dV_aspisR33 (pre i)` using `camp_get`, then `single_pass_KS` applied to the prefix prover and `queryScan_nonneg` (the query-scan term on the left of `single_pass_KS` is nonnegative and is dropped).
- `campaign_le_sum_per_query` (:267): with `Q i <= 2^150`, the bound is `sum_{i<k} ((Q i : Q) + 1) / 2^100` (by `ksEps_le_per_query`, :263, from `rhs_per_query`).
- `campaign_le_total` (:277): with `hbudget : forall H, (eval H (camp D dV_aspisR33 A k [] [])).1.length <= Q_tot` (the whole campaign log: adversary reads and all `k` verifier passes) and `Q_tot <= 2^150`: `campaignWin <= k * (Q_tot + 1) / 2^100`. Uses `camp_prefix` to bound each prefix prover's log by `Q_tot`.
- `campaign_one` (:295): `k = 1` gives `(Q+1)/2^100` for `Q` bounding the adversary's own log, the per-proof figure, with no loss.
- `sum_exceeds_target` (:308): for `k >= 2` and `Q >= 1`, `Q + k < k * (Q + 1)`.

What the black-box composition gives and does not give. The prefix prover `i` carries every query made before submission `i`, so the per-proof figure is charged at the CUMULATIVE budget at each submission. The union bound over the submissions therefore adds `k` terms, each with the full query term, giving `k * (Q_tot + 1) / 2^100`, not `(Q_tot + k) / 2^100`. The step "hence at most `(Q_tot + k)/2^100`" of the brief is not a consequence of the per-proof theorem applied to the prefix adversaries; `sum_exceeds_target` compiles the arithmetic. This is a non-implication of that derivation, not a counterexample to a protocol-level campaign claim: whether `(Q_tot + k)/2^100` holds for the model is not decided here.

Corrected term and what is missing. The additive form needs the per-proof proof opened, not its statement used: its right-hand side is `kappa(Q+1111) + (Q * capMax + verifierCharge40) + 2^-126 + 2^-454`, where the first two terms come from union bounds over the run's reads (`BinCombinedMerkleCollision.mass`, `ChargedHitMass40.restricted_union_bound_weighted40`) and the rest are per-verification constants. A campaign version would have to bound the collision event and the classifier-hit event over the single campaign log once (the events for earlier submissions being prefixes of the events for later ones), and charge `verifierCharge40`, the extractor-abort `2^-126` and the query-scan `2^-454` once per submission. The expression that composition would have to prove is `kappa(Q_tot + 1111) + Q_tot * capMax + k * (verifierCharge40 + 2^-126 + 2^-454)`. It is stated here as the shape of the owed theorem, not as a proved or claimed bound; the campaign analogues of `CleanAcceptedModel` / `failure_bound40` / `restricted_union_bound_weighted40` on one log are the missing work, and no compiled statement of it exists.

## Item 3: the D4 figure, from what is proved

D4 (OWNER-DECISIONS-20261117 item 4): bits are `t / eps(t) >= 2^100` for every attacker running time `t`, `t` = the attacker's hash invocations plus one step per submitted proof.
- Single proof (`k = 1`), `t = Q + 1`: `eps(t) <= (Q+1)/2^100 = t/2^100`, so `t / eps(t) >= 2^100`. This is `campaign_one`, i.e. `rhs_per_query` for the single-pass endpoint, under its premises (below).
- Campaign, `t = Q_tot + k`, with what is proved here: `eps(t) <= max over k + Q_tot = t of k * (Q_tot + 1) / 2^100 <= ((t + 1)/2)^2 / 2^100`, so `t / eps(t) >= 4 t / (t + 1)^2 * 2^100`, which is below `2^100` for every `t >= 2`. The D4 campaign figure is therefore NOT derived by this route. The route that would derive it is the additive composition above.
Premises of what is proved: the read budgets `Q_i` on the prefix prover logs (adversary reads plus replayed verifier passes), `Q_i <= 2^150`, the model decoder `D` arbitrary, decision `dV_aspisR33`, the model's single-pass endpoint `single_pass_KS` with its own premises (the log-length bound only; the remaining named parameters and cap constants of `ksEps`, `capMax`, `verifierCharge40`, `kappa` as in the Rust-level theorem's record).
Not covered: the remaining named parameters of the rhs theorem; the source-to-model refinement; redirect resistance of observed honest proofs (a separate property); that the single-pass experiment's extractor failure is the forgery event of the security contract beyond what `ksEps` already assumes; randomised adversaries (a `Prover` is a deterministic program; a randomised adversary is a mixture of these, which the bound covers by averaging only if its coins are independent of the oracle, not formalised here); the extractor coins are one shared vector over the submissions (the union bound does not depend on the coupling).

## Counterexamples

None to a compiled statement. The additive target is not derivable from the per-proof theorem by composition (see above).

## Hypotheses of the new theorems

`camp_get`, `camp_prefix`, `camp_length`, `original_bind`, `mean_sum_range`, `lazyMean_sum_range`, `campMass_le_sum`, `queryScan_nonneg`, `ksEps_eq_rhs`, `sum_exceeds_target`: none beyond their displayed arguments. `campaign_le_sum_ksEps`: the read budgets `hq` on the prefix provers. `ksEps_le_per_query`: `Q <= 2^150`. `campaign_le_sum_per_query`: `Q i <= 2^150` and `hq`. `campaign_le_total`: `Q_tot <= 2^150` and `hbudget` on the campaign log. `campaign_one`: `Q <= 2^150` and a read budget on the adversary's own log.

## Receipts

`RR-KS-ROUND2-RECEIPTS.json` (search path in `RR-KS-ROUND2-LEAN-PATH.txt`; `origin/future-version` already merged, source revision 3a13c3e8f8f). Accepted attempts, each exit 0, swap 0, MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0: `rr-ks-Camp-a5` (check), `rr-ks-Camp-e1` (emit). Replaced attempts (no result claimed): `rr-ks-Camp-a1` (identifier `indicator` and a type variable not in scope), `rr-ks-Camp-a2` (a simp that made no progress and two nonnegativity goals), `rr-ks-Camp-a3` (an association step removed too early), `rr-ks-Camp-a4` (one list-index step). `#print axioms`: every new top theorem `[propext, Classical.choice, Quot.sound]`. Modules reused from the main RR lane's overlay and the environment, not recompiled: every import (`AspisRR190Single`, `AspisNumeric` and their closures).

## Obligation list after RR-KS round 2

D4 campaign theorem: black-box form DONE (`campaign_le_sum_ksEps`, `campaign_le_total`); additive `(Q_tot + k)/2^100` form OPEN, next deliverable: the campaign analogues of the collision term and the classifier-hit term on one log, with per-submission constants. RR obligations 13, 14, 15: unchanged.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
