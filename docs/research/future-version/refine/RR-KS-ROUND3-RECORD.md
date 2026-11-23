Proved: the white-box campaign theorem. For every decoder, every adaptive adversary (the round 2 campaign experiment `camp`: one shared lazily sampled oracle, `k` submissions, every verifier pass in the one log) and every `N` bounding the length of the WHOLE campaign log, `campaignWin <= kappa (N + 1111) + (N * capMax + k * verifierCharge40) + k * 2^-126` (`campaign_white_box`); with the query-scan failure of each of the `k` extractions on the left, `campaignWin + k * queryScan(2^18) <= campRhs N k` with `campRhs N k = kappa (N + 1111) + N * capMax + k * (verifierCharge40 + 2^-126 + 2^-454)` (`campaign_white_box_scan`). For `1 <= k` and `N <= 2^150` this is at most `(N + k) / 2^100` (`campaign_additive`), with margin: `campRhs N k <= (N + 1 + 0.152 (k - 1)) / 2^100`. The D4 ratio `t / eps >= 2^100` with `t = N + k`, `eps = campRhs N k` is `campaign_D4`. No counterexample arose. Open: nothing inside this item; the real program, any bit figure and redirect resistance of observed proofs are out of scope.
Obligation note: advances the D4 campaign theorem (OWNER-DECISIONS-20261117 item 4, "Still owed"): the additive `(Q_tot + k)/2^100` form for the model's single-pass knowledge-soundness experiment is now derived, where `Q_tot` is the total number of oracle reads in the campaign (adversary and every verifier pass). Status: target not yet established.

# RR-KS round 3

Four new modules in `lean/refine/`: `AspisRRKS3Numeric`, `AspisRRKS3Weight`, `AspisRRKS3Events`, `AspisRRKS3Campaign`. No earlier file is edited, no earlier theorem or premise is changed, and nothing constrains what the adversary submits or reads; a bound on the length of the whole campaign log is the only budget premise.

## Item 1: the per-proof bound split into shared and per-verification terms

The per-proof endpoint is `AspisNumeric.rhs Q = kappa (Q+1111) + (Q * capMax + verifierCharge40) + 2^-126 + 2^-454` (`lean/AspisNumeric.lean:24`; `Round190.ksEps Q` is the same term). Its proof (`AspisRefine.Collision.failure_union_collision_bound40P_model`, `union_at`) gives, for the single-pass run of a prover `P` with at most `Q` reads of its own:

| term | where it comes from | class |
| --- | --- | --- |
| `kappa (Q+1111)` | `BinCombinedMerkleCollision.mass`: the binary collision event `hitsBad` on the oracle log, `Q+1111` the log length | SHARED (a function of the log) |
| `Q * capMax` | `restricted_union_bound_weighted40`: weight at most `capMax` for each fresh decoded read of the prover | SHARED (one `capMax` per log read) |
| `verifierCharge40` | the same weighted bound, the verifier-row reads of the single verification pass, charged together | PER-VERIFICATION |
| `2^-126` | `union_at`, branch outside the exceptional event: the extractor-bank abort mass `bankAbortMass <= 2^-126` of the one accepted run, a function of the extractor coins only | PER-VERIFICATION |
| `2^-454` | `QueryScanModelFailure.exhaustion_bound`, the query-scan failure of one extraction, on the left of `single_pass_KS` | PER-VERIFICATION |

`AspisRRKS3Numeric` (`sharedTerm` :17, `perVerTerm` :23, `rhs_split` :31) states the split: `rhs Q = sharedTerm Q + perVerTerm` with `sharedTerm Q = kappa (Q+1111) + Q * capMax` and `perVerTerm = verifierCharge40 + 2^-126 + 2^-454`; `perVerTerm` contains no `Q`.

## Item 2: the white-box campaign theorem

The round 2 black box applied the per-proof theorem to the prefix prover of each submission, so the shared terms were charged at the cumulative budget `k` times. Here the per-proof proof is opened:

- `AspisRRKS3Weight` (`camp_weight`, :99): for every oracle `H` and every table `T`, the decoded first-read weight of the campaign log is at most `|log| * capMax + k * verifierCharge40`. Per read `charge40 <= capMax` (`trace_weight_le_length` :29); the verifier-row reads of one pass are charged together at most `verifierCharge40` (`pass_weight` :42, from `AspisR33.RowStarts40.verifier_weight40`), the rest of the pass at `capMax` per read; induction over the `k` submissions with `decoderFirstWeight_append`.
- `AspisRRKS3Events`: the exceptional event of the `i`-th submission is an event of a PREFIX of the one campaign log. `camp_prefix_orig` (:140): the single-pass log of submission `i` is a prefix of the campaign log. `charged_prefix_original` (:174): the charged program's log is a prefix of the single-pass log. `collision_transport` (:192): the collision event of the `i`-th recorded two-pass run at budget `N + 1111` is the collision event of the campaign log at the same budget (the recorded run is the single-pass log followed by a verbatim repeat of the verifier segment, `Round190.exp_log` with `hitmass_verifier_canon`; `hitsBad_dup` :127 shows a repeated segment adds no fresh bad read). `hit_transport` (:223): the prefix classifier hit of the `i`-th run (`HitMass.recovered_eval`) is the classifier hit of the campaign log, by `hitsChain3_append3` (:59, a copy of the chain-extension lemma, proved here because the module that proves it is not in the X20 environment). `pre_budget` (:162): each prefix prover's log is within `N`.
- `AspisRRKS3Campaign` (`camp_pointwise`, :86): for every oracle `H`, `campMass (runs) <= indicator (Coll_campaign v or Hit_campaign v) + k * 2^-126`. Per submission, `single_failure_le` and `union_at` give `term i <= indicator (bad40 ..) + 2^-126`; if some submission has `bad40`, the transport puts the event in the campaign log and the left side is at most 1; otherwise every term is at most `2^-126` and the sum at most `k * 2^-126`. This is the first-read structure of the campaign log used directly: the union over submissions is contained in ONE collision event and ONE classifier-hit event of the log, not a sum of per-submission events.
- `camp_collision_mass` (:46): `BinCombinedMerkleCollision.mass` on the campaign program, with `firstReads <= length <= N <= N + 1111`: at most `kappa (N + 1111)`. `camp_hit_mass` (:59): `weighted_decoded_first_read_bound` with `camp_weight`: at most `N * capMax + k * verifierCharge40`.
- `campaign_white_box` (:160): `campaignWin D dV_aspisR33 A k <= kappa (N+1111) + ((N:Q) * capMax + (k:Q) * verifierCharge40) + (k:Q) * (1/2^126)` for `hbudget : forall H, (eval H (camp D dV_aspisR33 A k [] [])).1.length <= N`.
- `campaign_white_box_scan` (:186): `campaignWin + k * queryScan(2^18) <= campRhs N k`, with `exhaustion_bound` for the query-scan term, as `single_pass_KS` carries it per proof.
- `campaign_white_box_one_rhs` (:226) with `campRhs_one` (Numeric :36): `campRhs N 1 = AspisNumeric.rhs N`; one submission is the per-proof endpoint, with no loss.

## Item 3: the numeric consequence and D4

- `campRhs_le_margin` (Numeric :63): for `1 <= k`, `N <= 2^150`: `campRhs N k <= ((N + 1) + (k - 1) * 152/1000) / 2^100`. The first submission costs one unit (this is `rhs_per_query`); every further submission costs at most `152/1000` of a unit (`perVerTerm_le` :44, from `verifierCharge40_le`).
- `campRhs_le_work` (:81) and `campaign_additive` (Campaign :200): for `1 <= k`, `N <= 2^150`, `campaignWin <= (N + k) / 2^100`. Margin to the target form: `(k - 1) * 0.848 / 2^100`.
- D4: `t / eps(t) >= 2^100` for every attacker running time `t`, `t` = hash invocations plus one step per submitted proof. `campaign_D4` (:214): with `t = N + k` and `eps = campRhs N k`, `campaignWin <= eps` and `2^100 <= (N + k) / eps` (`d4_ratio`, Numeric :105). The additive form of round 2 (`sum_exceeds_target`) is obtained by the white-box route, not by the black-box composition.

Premises of the D4 derivation, all of them:
1. `D` an arbitrary decoder, `A` an arbitrary adaptive adversary (a `Prover` is a deterministic program; randomised adversaries are averages of these only if their coins are independent of the oracle, not formalised here), decision `dV_aspisR33`.
2. `hbudget`: the whole campaign log (the adversary's reads and the reads of all `k` verifier passes) has length at most `N` for every oracle. `t = N + k` therefore charges the verifier's hash invocations to the attacker, which over-counts the attacker's own invocations; the claim is at the weaker, conservative accounting.
3. `N <= 2^150` and `1 <= k` (`k = 0` is the empty campaign and is not covered by the stated numerics).
4. The model endpoint's own premises, unchanged: `union_at` and `single_failure_le` for each prefix prover with budget `N` (these carry `final_decoding40`, `clean40`, `word_alignment40` as proved in the model; the log-length bound is the only hypothesis exposed).
5. The failure event is the model's extraction failure (an accepted run on which the model extractor returns no witness, over the extractor's coins), as in round 2; the extractor coin vector is shared over the submissions, and the union bound over submissions does not depend on that coupling.
Not covered: the source-to-model refinement of the real program; redirect resistance of observed proofs; that the model extractor's failure is the forgery event of the security contract beyond what `ksEps` already assumes; any bit figure.

## Hypotheses of the new theorems

`rhs_split`, `campRhs_one`, `sharedTerm_zero`, `perVerTerm_le`, `perVerTerm_nonneg`, `trace_weight_le_length`, `pass_weight`, `original_weight`, `camp_log_succ`, `camp_weight`, the generic trace lemmas, `camp_prefix_orig`, `charged_prefix_original`: none beyond their displayed arguments. `pre_budget`, `camp_collision_mass`, `camp_hit_mass`, `camp_pointwise`, `campaign_white_box`, `campaign_white_box_scan`: `hbudget`. `collision_transport`, `hit_transport`: an index `i < k`. `campRhs_le_margin`, `campRhs_le_work`, `d4_ratio`: `1 <= k`, `N <= 2^150`. `campaign_additive`, `campaign_D4`: `1 <= k`, `N <= 2^150`, `hbudget`.

## Counterexamples

None. The shape stated in the brief, `kappa (Q_tot + k * 1111) + Q_tot * capMax + k * (per-verification terms)`, is replaced by `kappa (N + 1111) + N * capMax + k * (..)` because `N` is the length of the whole log (the verifier reads are inside `N`), which is the form the proof gives and is smaller.

## Receipts

`RR-KS-ROUND3-RECEIPTS.json` (search path in `RR-KS-ROUND3-LEAN-PATH.txt`; `origin/future-version` merged, source revision 4b678c6e984). Accepted attempts, each exit 0, swap 0, MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0: `rr-ks-R3Num-a1` (check), `rr-ks-R3Num-e1` (emit); `rr-ks-R3Wt-a1`, `rr-ks-R3Wt-e1`; `rr-ks-R3Ev-a3`, `rr-ks-R3Ev-e1`; `rr-ks-R3Camp-a2`, `rr-ks-R3Camp-e1`. Replaced attempts (no result claimed): `rr-ks-R3Ev-a1` (identifier `canon` not in scope; an `unfold` of an abbreviation), `rr-ks-R3Ev-a2` (a `congrArg` type mismatch), `rr-ks-R3Camp-a1` (identifiers `mean_const`, `indicator` not in scope). `#print axioms`: every new theorem `[propext, Classical.choice, Quot.sound]` or a subset. Modules reused from the main RR lane's overlay and the environment, not recompiled: every import (`AspisRRKS2Campaign`, `AspisRR190Single`, `AspisCollisionFailureBound`, `AspisNumeric` and their closures).

## Obligation list after RR-KS round 3

D4 campaign theorem: additive `(N + k)/2^100` form DONE at the model's single-pass knowledge-soundness endpoint (`campaign_additive`, `campaign_D4`), with `N` the total log length. Next deliverables: attachment of the model endpoint to the main chain is not part of this lane; the randomised-adversary averaging noted above. RR obligations 13, 14, 15: unchanged by this round.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
