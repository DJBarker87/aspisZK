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
