# RR-SALT round 21: attempt-sensitive call census

Proved an attempt-sensitive upper bound on the number of honest code reads in one genR3 call. The numerical terminal bound, its adaptive hidden-label transport, the complete campaign census, RR_end_R3 and its size table remain open. This model result advances RR obligation 15; it does not establish source refinement or the endpoint.

`AspisRR.RoundSalt21.call_code_attempt_census` (lean/refine/AspisRRSalt21Census.lean:15) states, for every `D : R3Data`, `tape : RTape`, public input `x`, history `h` and oracle `K`:

```
(eval K (callCodeR3 D tape 0 x h)).1.length ≤
  (3 * nAttempts D tape h) * 524287 + nAttempts D tape h
```

It bounds the complete call-code log by three tree traversals of 524287 reads plus one challenge read per attempted iteration. It uses the existing stage-chain length theorem. The arguments are universally quantified; there are no proposition hypotheses, and no restriction on adversarial submissions or queries. It does not separately enumerate hidden labels, establish marginal laws, or prove a campaign-level origin census. The unchanged round 16 `callCodeR3_length_le` gives the coarser maximum of 12582896 reads.

The prior `terminal_mass_window` is an inclusion bound on the genR3 END experiment, not the requested numerical estimate. Round 133's `stopped_compression_kernel` requires stopped-cache coverage; that certificate has not been constructed for genR3. Round 160's `salt_log_law` pre-samples derivation addresses, but does not by itself establish the required stopped-history transport for every hidden tree label. The stored arm of `MissingLabelSHA2` is also distinct from the terminal arm and still needs its routing argument. No claimed counterexample follows merely from these missing proofs.

For the round 224 endpoint, genR3 analogues remain to be established for the honest-code provider, conditional table law, source-opening and campaign origin/read budgets; the terminal hidden-label transport and census; the END composition on the genR3 experiment, including the charge events corresponding to `whole_oracle_average`; and the FreshKS transport and first-paid, root-binding and bad-event estimates underlying `mean_freshKS_N_G`. Their compatibility and complete premise list have not been audited, so this is a list of identified work rather than a completeness claim. No endpoint or table is claimed.

The clean compile receipt is in `RR-SALT-ROUND21-RECEIPTS.json`; its path list is `RR-SALT-ROUND1-LEAN-PATH.txt`. The compile used the existing X20 dependency objects. It exits 0, with axioms `propext`, `Classical.choice`, `Quot.sound`; swap 0. The initial attempts failed during proof elaboration and were replaced by the recorded source. Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
