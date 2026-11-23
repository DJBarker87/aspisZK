Proved: items 1, 2 and 3 of the brief. Item 2 is the N-call FreshKS bound: for every number of calls n, every campaign (honest calls and adversary reads in any order, any submitted input), decoder and read budget Q_H, the mean over injective tapes of the FreshKS score of the erased N-call run is at most `ksEps (traceLenN n + Q_H)`, where `traceLenN n = n * 786,507` (the length the proof gives; for n = 2 it is 1,573,014, round 190's figure). Item 3 is round 207's `RR_end_N_of_fresh` with that term substituted, every other premise kept. Open: `FreshChainBound C D eps` (the terminal-arm term, `eps = threeTermN n W Q` not established), the fresh-salt inventory, `eps` itself, and everything round 210 lists as open; the real program; any bit figure.
Obligation note: advances RR obligation 13 of RR-LEAN-20261116.md (the FreshKS term of the N-call END at the N-call trace length). Obligations 14 and 15 are unchanged.

# RR-KS round 1

Two new modules in `lean/refine/`: `AspisRRKS1Prover` and `AspisRRKS1End`. No earlier file is edited, no earlier theorem or premise is changed, and nothing constrains what the adversary submits or queries; `Q_H` bounds only its read count, through round 203's `AdvReads` / `AdvBudgetN`. Status: target not yet established.

## Item 1: which steps of round 190 depend on two calls

Generic (reused unchanged, no new proof): `AspisRR190Verifier.verifier_erase`, `hitmass_verifier_canon`; `AspisRR190Extract` (`singleView`, `original_canon33`, `exp_log`, `same_single_canon`, `extract_exp_eq`); `AspisRR190Single` (`ksEps`, `single_failure_le`, `single_pass_KS`: the model endpoint for the single-pass experiment, for every prover with a log-length bound); in `AspisRR190Match`: `queryScan_nonneg`, `freshKS_score_le_view`, `freshKS_le_single` (FreshKS on a trace is bounded by the single-pass failure of any prover whose single view is the trace's extractor view); `AspisRR190End.pairBudget_value` aside, the averaging step of `average_END_explicit` (mean of a pointwise bound).
Two-call specific: `Match.ksProver` (the honest pair then the continuation, via `Round174.twoCallProgram`), `pairLog_length` and `ksProver_length` (the census 1,573,014, from the two published call logs), `actual_ok` and `gen_run_view` (the view equality, proved by `Round188.shape` and the two-call log decomposition), `freshKS_mass_ks` (uses `Round188.gen_eq`), `average_END_explicit` (the fixed tape from `Round168.expand (decodeCoins coins)`, `Round168.coinCount` coins, and the `Round187`/`Round188` post program).
The three transports of round 190 are therefore: (a) the prover (`ksProver`), (b) the view equality (`gen_run_view`), (c) the length bound (`ksProver_length`). For N calls, (a) and (b) need no census: the prover is the erased game followed by the output of the submitted input, so the view equality is the definition of `experiment` and `HitMass.original_eval`. Only (c) depends on N, and it is round 203's block count.

## Item 2: FreshKS at the N-call trace length

`AspisRRKS1Prover.lean`
- `prodN tape C` (:26): the prover `bind (erase game) (fun o => done o.forgery)` for the campaign `C`, game as in `genN`.
- `prodN_eval` (:30): its evaluation is the run's log and forged input.
- `gen_run_view_N` (:47): for every tape, campaign, decoder and oracle, `extractorView (eval H (erase (genN tape C D))) = singleView D (prodN tape C) H`. N-call analogue of `gen_run_view` (transport b).
- `prodN_length` (:58): `(eval H (prodN tape C)).1.length <= traceLenN n + Q_H` given `AdvReads tape C H Q_H`. Uses round 194's `canon_facts` and round 203's `blocks_length`, as `genN_budget` does (transports a and c). Premise: `AdvReads`, the adversary read count only.
- `ksEps_nonneg` (:72): `0 <= ksEps Q` for every Q (needed for the non-injective tapes; from `capMax_nonneg`, `classCap_nonneg`, `finalCap_nonneg`).
- `freshKS_N_pointwise` (:93): at one tape, `lazyMean (erase (genN tape C D)) emptyTable (coinScore (FreshKS (own (genN tape C D)))) <= ksEps (traceLenN n + Q_H)` given `AdvReads` at every oracle. By `single_pass_KS`, `freshKS_le_single`, `queryScan_nonneg`.
- `mean_freshKS_N` (:109): `mean (fun t : Fin n -> State => if Injective t then lazyMean (...) FreshKS (...) else 0) <= ksEps (traceLenN n + Q_H)` given `AdvBudgetN C Q_H`.
- `traceLenN_two`: `traceLenN 2 = 1573014`, so at n = 2 the bound is round 190's `ksEps (1573014 + Q_H)`.
Not claimed: that this bound is small, any bit figure, the Outside term, or that the N-call fixture of round 191 equals round 168's for n = 2 (round 191 says it is a new fixture).

## Item 3: the instance of RR_end_N_of_fresh

`AspisRRKS1End.lean`, `RR_end_N_ks` (:22): same premises as `AspisRR.Round207.RR_end_N_of_fresh` (`viewBudget`, `advBudget : AdvBudgetN C Q_H`, the fresh-salt inventory on every injective tape, `FreshChainBound C D eps`, and the coins, address and coord parameters); conclusion: `mean weakMass <= ksEps (traceLenN n + Q_H) + (Q_H + QSc n + 1111) * C(264,22)/C(262144,22) + (eps + sum_j ...) + collisionEps (QN n Q_H) + sum_m (Qv m + KK Qv m)/2^256 + C(n,2)/2^256`. Before: the first term was the mean FreshKS score at the N-call trace length, unbounded. After: that term is `ksEps (traceLenN n + Q_H)`. No quantifier, carrier or event changes; the remaining premises are those of round 207. The conditional on `FreshChainBound` is still open; the theorem does not establish it, nor the inventory.

## Counterexamples

None. No requested statement was false as worded.

## Hypotheses of the new theorems

`prodN_length`: `AdvReads`. `freshKS_N_pointwise`: `AdvReads` at every oracle. `mean_freshKS_N`: `AdvBudgetN C Q_H`. `RR_end_N_ks`: those of round 207's `RR_end_N_of_fresh`. `gen_run_view_N`, `prodN_eval`, `ksEps_nonneg`: none.

## Receipts

`RR-KS-ROUND1-RECEIPTS.json` (search path in `RR-KS-ROUND1-LEAN-PATH.txt`; `origin/future-version` merged first, source revision b13a036e61e). Accepted attempts, each exit 0, swap 0, MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0: `rr-ks-Prover-a2` (check), `rr-ks-Prover-e1` (emit), `rr-ks-End-a1` (check), `rr-ks-End-e1` (emit). Replaced attempt (no result claimed): `rr-ks-Prover-a1` (namespaces of rounds 193 and 194 do not exist in the import closure; the definitions are in `AspisRR.Round196`). `#print axioms`: every new theorem `[propext, Classical.choice, Quot.sound]`; `traceLenN_two` none. Modules reused from the main RR lane's overlay, not recompiled: every import.

## Obligation list after RR-KS round 1

13. FreshKS at the N-call trace length: DONE (`mean_freshKS_N`, `RR_end_N_ks`). Open under obligation 13's END: `FreshChainBound` at `threeTermN n W Q`, the fresh-salt inventory.
14. unchanged. 15. unchanged.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
