# RR-KS lane: lead reviews (soundness lead, session zk-a9)

Parallel lane of redirect resistance opened 23 November 2026 on the owner's approval of parallel workers. Branch
aspis/rr-ks-20261123, created from aspis/rr-lean-20261116 at 9d648cbc926.

## Lead review of round 1 (Sonnet worker): FreshKS at the N-call trace length (23 November 2026)

Accepted. Checker exit 0; 2 of 2 clean in X20; "raised limits: none"; no co-author trailers; one failed attempt
(namespace opens) replaced, not cited.
Proved for every number of calls n and every interleaving, with only the existing AdvBudgetN read-count premise:
gen_run_view_N (view equality), prodN_length (the prover prodN is the erased game followed by the submitted input; its
length is bounded by round 203's block count), mean_freshKS_N: mean over injective tapes of the FreshKS score <=
ksEps(traceLenN n + Q_H), traceLenN n = n*786,507 (1,573,014 at n = 2, matching round 190). RR_end_N_ks: round 207's
RR_end_N_of_fresh with the FreshKS term replaced by ksEps(traceLenN n + Q_H); all other premises kept
(FreshChainBound, the fresh-salt inventory, the budgets). RR obligation 13: the FreshKS term for N calls is CLOSED at
model level; ksEps is the model knowledge-soundness endpoint, whose own attachment to the main chain is not part of
this lane.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 2 (Sonnet worker): the D4 campaign theorem, black-box form only (23 November 2026)

Accepted as a partial round. Checker exit 0; "raised limits: none"; no co-author trailers.
camp (AspisRRKS2Campaign): one adaptive adversary submits k proofs against one shared lazily sampled oracle, every
verifier pass in the log; win = some accepted run without an extracted witness; built on the single-pass per-proof
experiment (ksEps = AspisNumeric.rhs by rfl). campaign_le_sum_ksEps: win <= sum_{i<k} ksEps(Q_i), Q_i the prefix
prover's log; campaign_le_total: <= k(Q_tot + 1)/2^100 for Q_tot <= 2^150; campaign_one recovers (Q+1)/2^100.
This black-box composition charges the per-proof figure at the cumulative budget k times; sum_exceeds_target compiles
Q + k < k(Q+1) for k >= 2. So the contract's campaign claim, success at most (Q_tot + k)/2^100 (OWNER-DECISIONS-20261117
item 4, "still owed"), does NOT follow from it: by this route t/eps(t) >= 2^100 holds only for k = 1. This is a limit of
the composition, not an attack; the claim stays owed and is not to be stated as established anywhere.
Next: the white-box composition: reopen the per-proof proof so the collision and query-hit terms are charged once over
the single campaign log and only the per-verification terms per submission; the record's candidate shape
kappa(Q_tot + 1111) + Q_tot*capMax + k*(verifierCharge40 + 2^-126 + 2^-454) is not proved.
Status: target not yet established.

## Lead review of round 3 (Sonnet worker): white-box campaign theorem; the D4 reading REJECTED as a change of metric (23 November 2026)

Theorems accepted; the D4 derivation rejected. Checker exit 0; 4 of 4 clean in X20; "raised limits: none"; no
co-author trailers.
Accepted: the term split (rhs_split: shared kappa(Q+1111) + Q*capMax; per-verification verifierCharge40 + 2^-126 +
2^-454), camp_weight, camp_collision_mass, camp_hit_mass, and campaign_white_box / campaign_white_box_scan:
campaignWin <= kappa(N+1111) + N*capMax + k*(verifierCharge40 + 2^-126 + 2^-454), where N bounds the length of the
WHOLE campaign log, the adversary's reads AND the reads of all k verifier passes. Each shared event is bounded once on
the one log: this is the white-box composition that round 2 lacked.
REJECTED: campaign_additive / campaign_D4 as a statement of the contract. The contract (OWNER-DECISIONS-20261117 item
4) defines t as the ATTACKER's hash invocations plus one per submission. Taking t = N + k with N including the
verifier's reads redefines t (AGENTS.md section 2: no silent change of metric). In the attacker's count Q_tot, N can be
as large as Q_tot + k*V (V the verifier's reads per pass), and N*capMax then charges about V*capMax per submission;
with V of order 1111 and capMax <= 2^-105 that is of order 2^-95 per submission, above the contract's 2^-100 per
submission. The theorem is true; it does not establish the contract's campaign figure. The record's sentence that the
choice "over-counts" is wrong as a justification: it over-counts t, which flatters t/eps.
Next (round 4): charge the earlier verifier passes' reads as the single-pass proof does (through verifierCharge40, not
capMax each), so that the bound is stated in the attacker's own count:
win <= kappa(Q_tot + (k+1)*1111) + Q_tot*capMax + k*(verifierCharge40 + 2^-126 + 2^-454), and only then the D4
derivation with t = Q_tot + k. If the verifier reads of earlier passes cannot be charged that way (for example
because the adversary can choose inputs that make a verifier read fresh and decoded), compile why and state the
best proved form in the attacker's count.
Status: target not yet established. The campaign claim of the contract remains OWED.
