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
