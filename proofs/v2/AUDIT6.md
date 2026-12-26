# Audit of the PIN-6 pool theorems

For one payment and one submitted proof with no prior queries, I proved an extraction error below $2^{-133}$ and a wallet simulation distance below $2^{-130.24}$. The [two Lean statements](closeout7/Single7.lean) cover native SOL and legacy SPL tokens under the execution and cryptographic assumptions below. The verifier and the pool settle the payment in one ASQ2 transaction after staging. Neither bound includes grinding.

## The wallet and the oracle log

I checked whether the wallet could request one payment without first asking the oracle a question. In the earlier statement the client type prescribed the number of requests in advance. By induction on the client I proved that every possible recorded output contains exactly the prescribed numbers of payments and queries. Because the visible queries must form an ordered sublist of the full log, the earlier wallet premise excluded the intended example.

I changed the client and the uniform seed vector together. In the [new wallet check](closeout7/Scope7.lean), a client requests one payment and returns a fixed value for every worker plan. I proved the wallet equations with no queries, and also for a client that follows an adaptive sequence of covered requests. The empty log tests the wallet equations. To replay a settled payment the log must include the verifier's requests and answers.

For privacy I compared the joint law of the keys and the recorded output with the simulator law. Both experiments reconstruct the same public execution from the output. The wallet must draw an independent uniform master seed, cover every possible request in its oracle table and reproduce the recorded observation for every table and seed. I checked that the wallet result still depends on the honest input, durable storage, worker publication and allocation premises in [the client proof](closeout7/Client7.lean). For the separate fresh publication calculation I proved that sampling just the first seed preserves the probabilities of exhaustion and of failure to publish an accepted proof.

## Numerical checks

I checked the fifteen [field error terms](PROOF128.md#round-errors-in-transcript-order) with rational arithmetic. Their sum is approximately $2^{-133.546341}$. In the byte experiment I charged each parsed request at its own stage, including repeated requests, and retained the hash term for every log entry. The [schedule condition](closeout7/Stages7.lean) must hold for every possible sequence of oracle replies. At 1,369 entries the upper bound is approximately $2^{-133.049082}$. The negative binary logarithm of the privacy ceiling $620901/10^{45}+2^{-211}$ is approximately 130.242761. I proved both strict inequalities in [Lean](closeout7/Bounds7.lean).

## Custody and authorisation

The failure event is a settled spend for which the extractor cannot recover a valid spend witness from an authorised submission. I checked that the runtime premises require successful initialisation, a matching physical history, a submitted call on the forwarded accounts and successful verifier replay on the visible log. The extracted witness is a conclusion. The balance inequality and marker uniqueness and retention depend on the [SDK and account contracts](TRUST-V2.md#adopted-solana-and-legacy-spl-token-runtime-contracts). For SOL the pool owns the vault. For SPL the runtime must preserve the custody configuration and prevent outside debits. The token invariant permits a frozen vault.

## Chronology and the two work meters

I checked the ordered note history separately from the physical balance. For note conservation the error includes the assumed Poseidon2 collision and zero-image bound at the charged ledger work. For a redirect, the attacker submits different public payment bytes with the protected nullifier. The [redirect proof](closeout7/Redirect7.lean) charges the simulation error and the assumed probabilities of recovering a key or finding a distinct input with the same nullifier. The [two work assumptions](TRUST-V2.md#cryptographic-assumptions) enter as hypotheses.

## The browser quantifiers

The browser comparison covers the full framed response under fixed request preparation and successful receipt verification. I checked the effect of varying an oracle reply during preparation. If a field in the request reveals that reply at a covered input, two constant tables with different answers contradict the fixed preparation premise. The [formal check](audit6/Scope6.lean) assumes the projection to that field. The simulator receives the same framing data as the observer.

I also checked the [retry predicate](audit6/Attempt6.lean). On rejection the predicate allows a successful result, and on a scan abort the predicate alone imposes no condition. The [separate live-row lemma](closeout/Retry6.lean) requires a transcript error on a scan abort.

## Evidence

I compared the [axiom printouts](closeout7/evidence/Single7.log) by name with the [PIN-6 baseline](auditfix/axioms-pin6.tsv). Both theorems depend on the same 86 names. The [declaration index](audit6/axioms.tsv) identifies three Lean foundations and 83 external types and functions. The [proof notes](CLOSEOUT7.md) give the derivation, checks and remaining obligations.
