Proved: the campaign theorem in the attacker's own read count, with a per-submission term that is larger than the round 3 candidate. For every decoder, every adaptive adversary, every `k` and every `Q` with `advReads <= Q` for every oracle (`advReads` counts only the adversary's own segments over the `k` submissions), `campaignWin <= kappa (Q + (k+1)*1111) + (Q * capMax + k * (verifierCharge40 + 1111 * capMax)) + k * 2^-126` (`campaign_attacker_count`), and with the query-scan failure of each extraction on the left, `campaignWin + k * queryScan(2^18) <= campRhs4 Q k` (`campaign_attacker_count_scan`), `campRhs4 Q k = kappa (Q + (k+1)*1111) + Q * capMax + k * perSubAtt`, `perSubAtt = verifierCharge40 + 1111 * capMax + 2^-126 + 2^-454`, with `31/2^100 <= perSubAtt <= 31.7/2^100`. The D4 form `campaignWin <= (Q + k)/2^100` is derived only for `32 k + 1 <= Q` (`campaign_D4_attacker`); `k = 0` gives `campaignWin = 0` (`campaignWin_zero`); for `Q < 30 k` the derived bound exceeds `(Q + k)/2^100` (`bound_exceeds_work`).
Not proved (stays open): the per-origin weight of the round 3 review with the verifier-origin reads of each pass charged `verifierCharge40` once per pass and nothing for the Merkle-tail reads of the pass. The bound that is proved charges the at most 1111 reads of each pass `capMax` each, in addition to `verifierCharge40`. Consequently the form `kappa (Q + (k+1)*1111) + Q*capMax + k*(verifierCharge40 + 2^-126 + 2^-454)` is not established, and the contract's campaign figure `eps(t) <= t/2^100` with `t = Q_tot + k` is established only in the regime `Q_tot >= 32 k + 1`. Out of scope: the real program; any bit figure.
Obligation note: advances the D4 campaign theorem (OWNER-DECISIONS-20261117 item 4, "Still owed") by stating the campaign bound in the attacker's count `Q_tot`, which round 3 stated in the whole-log length. The campaign claim of the contract remains owed for `Q_tot < 32 k + 1`. Status: target not yet established.

# RR-KS round 4

Three new modules in `lean/refine/`: `AspisRRKS4Origin`, `AspisRRKS4Numeric`, `AspisRRKS4Campaign`. No earlier file is edited, no earlier theorem or premise is changed, and nothing constrains what the adversary submits or reads; the only budget premise is a bound `Q` on the adversary's own reads.

## Item 1: the log split by origin

`advReads D d A H n L h` (`AspisRRKS4Origin.lean:40`) is the number of reads of the adversary's segments `A L h` in the campaign run for `n` submissions; the verifier passes are not counted. `pass_length` (:49): every verifier pass `HitMass.verifier D dV_aspisR33 input` has at most 1111 reads (from `AspisR33.verifier_issued`). `original_length_origin` (:55): one submission has at most the adversary's own reads plus 1111. `camp_length_origin` (:75): the whole campaign log has length at most `advReads + n * 1111`. `original_weight_origin` (:62) and `camp_weight_origin` (:94): the decoded first-read weight of the whole campaign log, for every oracle and every table, is at most `advReads * capMax + n * (verifierCharge40 + 1111 * capMax)`.

What this establishes: the adversary-origin reads are charged `capMax` each, the passes are charged per pass and not per submission-log-length, and the shared terms depend on `Q` alone. What it does not establish: that the reads of a pass after its 40 rows (the Merkle leaf and node reads of `verifyMergedAll`) are free. `AspisRR.RoundKS3.pass_weight` charges the rows at `verifierCharge40` (`verifier_weight40`) and every read of the pass at `capMax`; no lemma in the closure shows the decoder `decFinal` rejects the addresses of those reads. The single-pass proof does not meet the question because its charged program is the adversary's reads followed by the 40 rows only (`AspisR33.ChargePrefix.charged`), so the tail of the pass is outside the event. In the campaign the tail reads of pass `j` lie in the log of every later prefix prover (`pre_succ_log`, :118), and the classifier event of a later submission ranges over the whole of its prefix log. The Merkle addresses have the forms `0x12 :: left ++ right` (65 bytes) and `0x10 :: tag :: packed ++ salt` (162 or 514 bytes); whether any of them is a fresh decoded start under `decFinal` depends on `RawUnifiedDecoder.decode` and the public selection at the table, which this round does not analyse. The corrected per-pass term is therefore `verifierCharge40 + 1111 * capMax`, an upper bound, not a statement that such reads can be decoded.

## Item 2: the campaign theorem in the attacker's count

- `budget_of_adv` (`AspisRRKS4Campaign.lean:35`): `advReads <= Q` for every oracle gives log length at most `Q + k * 1111` for every oracle.
- `camp_hit_mass_origin` (:45): the classifier-hit event of the campaign log has mass at most `Q * capMax + k * (verifierCharge40 + 1111 * capMax)` (`weighted_decoded_first_read_bound` with `camp_weight_origin`).
- `campaign_attacker_count` (:73): round 3's `camp_pointwise` and `camp_collision_mass` at `N = Q + k * 1111`, with the new hit mass: `campaignWin D dV_aspisR33 A k <= kappa (Q + (k+1)*1111) + ((Q:Q) * capMax + (k:Q) * (verifierCharge40 + 1111 * capMax)) + (k:Q) * 2^-126`.
- `campaign_attacker_count_scan` (:102): `campaignWin + k * queryScan(2^18) <= campRhs4 Q k`.
- `campMass_le_one`, `campaignWin_le_one` (:113, :120) and `campaignWin_zero` (:131).

The candidate shape of the round 3 review, `kappa (Q_tot + (k+1)*1111) + Q_tot*capMax + k*(verifierCharge40 + 2^-126 + 2^-454)`, differs from the proved bound by `k * 1111 * capMax` (about `31.46 k / 2^100`). It is not proved and no counterexample to it was compiled: it would follow from a lemma that the tail reads of a pass have decoded weight zero or at most a constant, which is not available.

## Item 3: numerics and D4 with `t = Q_tot + k`

`AspisRRKS4Numeric.lean`: `perSubAtt_le` (:28): `perSubAtt <= 317 / (10 * 2^100)`; `perSubAtt_ge` (:37): `31 / 2^100 <= perSubAtt`; `campRhs4_le` (:52): for `Q <= 2^100`, `k <= 2^100`, `campRhs4 Q k <= (3/100 * Q + 32 * k + 1/10) / 2^100`; `campRhs4_le_work` (:91): if also `32 k + 1 <= Q`, `campRhs4 Q k <= (Q + k) / 2^100`; `bound_exceeds_work` (:101): for `1 <= k` and `Q < 30 k`, `(Q + k) / 2^100 < campRhs4 Q k`; `work_ge_one` (:121).

`campaign_D4_attacker` (`AspisRRKS4Campaign.lean:140`): for every `k`, `Q` with `32 k + 1 <= Q` and `advReads <= Q` for every oracle, `campaignWin <= (Q + k) / 2^100`. Cases: `Q + k >= 2^100` is `campaignWin <= 1`; otherwise `Q, k <= 2^100` and the arithmetic above applies. No bound `Q <= 2^150` is used; it is implied by the first case for `Q >= 2^100`.

Margin per submission with `t = Q_tot + k`. The contract allows one unit of `2^-100` per submission. The proved bound charges `perSubAtt`, between 31 and 31.7 units, and `capMax` is about `0.0283` units per own read; so each own read leaves `0.97` units of slack, and the regime `32 k + 1 <= Q` is the one in which the slack of the own reads pays for the passes. For `Q < 30 k` the derived expression exceeds the contract figure and no statement of the form `win <= t / 2^100` follows from this derivation; this is a property of the derived bound and says nothing about an attack. The contract's campaign claim is owed outside the regime.

Premises of the D4 derivation, all of them: (1) `D` an arbitrary decoder, `A` an arbitrary adaptive adversary (a deterministic program; randomised adversaries are not formalised), decision `dV_aspisR33`; (2) `hadv`: the adversary's own reads over the campaign number at most `Q` for every oracle; (3) `32 k + 1 <= Q`; (4) `k = 0` is the empty campaign and has `campaignWin = 0`; (5) the model endpoint's own premises through `camp_pointwise` (`union_at`, `single_failure_le`, carried over unchanged from round 3); (6) the failure event is the model's extraction failure, as in rounds 2 and 3. Not covered: the source-to-model refinement of the real program; redirect resistance of observed proofs; that the model extractor's failure is the forgery event of the security contract beyond what `ksEps` already assumes; any bit figure.

## Hypotheses of the new theorems

`pass_length`, `original_length_origin`, `original_weight_origin`, `camp_length_origin`, `camp_weight_origin`, `pre_succ_log`, `perSubAtt_le`, `perSubAtt_ge`, `kappa_nonneg4`, `campMass_le_one`, `campaignWin_le_one`, `campaignWin_zero`: none beyond their displayed arguments. `budget_of_adv`, `camp_hit_mass_origin`, `campaign_attacker_count`, `campaign_attacker_count_scan`: `hadv`. `campRhs4_le`: `Q <= 2^100`, `k <= 2^100`. `campRhs4_le_work`: those and `32 k + 1 <= Q`. `bound_exceeds_work`: `1 <= k`, `Q < 30 k`. `campaign_D4_attacker`: `32 k + 1 <= Q`, `hadv`.

## Counterexamples

None compiled. The per-origin weight of item 1 as worded in the round 3 review was not refuted; it was not provable from the existing closure, and the proved form carries the extra term above.

## Receipts

`RR-KS-ROUND4-RECEIPTS.json` (search path in `RR-KS-ROUND4-LEAN-PATH.txt`; `origin/future-version` merged, source revision 6e3daf56686). Accepted attempts, each exit 0, swap 0, MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0: `rr-ks-R4Or-a1` (check), `rr-ks-R4Or-e1` (emit); `rr-ks-R4Num-a1`, `rr-ks-R4Num-e1`; `rr-ks-R4Camp-a1`, `rr-ks-R4Camp-e1`. No replaced attempts. `#print axioms`: every new theorem `[propext, Classical.choice, Quot.sound]`. Modules reused, not recompiled: every import (`AspisRRKS3Campaign`, `AspisRRKS3Weight`, `AspisRRKS3Events`, `AspisRRKS3Numeric`, `AspisR33Experiment` and their closures).

## Obligation list after RR-KS round 4

D4 campaign theorem: attacker-count form DONE at the model's single-pass knowledge-soundness endpoint for `Q_tot >= 32 k + 1` (`campaign_D4_attacker`); OWED for `Q_tot < 32 k + 1`. Next deliverable: a bound on the decoded first-read weight of the Merkle-tail reads of a pass (either `decFinal` rejects their addresses at every table, or a count of fresh decoded starts among them); with it the per-submission term drops to `verifierCharge40 + 2^-126 + 2^-454` and the regime restriction disappears. RR obligations 13, 14, 15: unchanged by this round.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
