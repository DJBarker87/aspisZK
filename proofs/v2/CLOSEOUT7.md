# Soundness and privacy for one PIN-6 payment

In [Single7.lean](closeout7/Single7.lean) I proved `V2.Closeout7.native_pool7` for a SOL vault and `V2.Closeout7.spl_pool7` for a legacy SPL vault. For one payment, one submission and no prior queries the probability of settling a spend without an authorised submission and extracted witness is below $2^{-133}$. The statistical distance between the wallet observation and the simulation is below $2^{-130.24}$. Both results assume a classical random oracle and the [execution conditions](AUDIT6.md). The soundness bound includes the verifier calls under the schedule condition below.

## Counting the verifier calls

Write $L$ for the length of the full oracle log. A verifier can make up to 1,369 calls, including transcript, leaf and parent hashes. For each call I parse the input bytes before charging a field error. If the input requests a challenge for test $i$, I charge the [field bound](lean436/Sound/Charges.lean) $c_i$. Otherwise the field charge is zero. Every call contributes to the bound for hash collisions and advance references.

In [Weighted7.lean](closeout7/Weighted7.lean) I fix all the independent answers except the current answer. The client chooses the next input from the preceding answers, so varying the current answer leaves the input and its charge unchanged. I bound the conditional probability of error, average over the other answers and sum over the positions in the log. The [byte sampler](closeout7/Stages7.lean) increases the field charges by a factor $f$ with $1 ≤ f < 1+2^{-95}$.

Let $R$ be the sum of the fifteen field bounds. I allow ten equality challenges, ten masked rounds, six final rounds and one occurrence of each other test, with an additional allowance for the copy and auxiliary calls. For one submission the sum of the charges must be at most

    S = R + 9(c_equality + c_masked) + 5 c_finalRounds + 1369 c_copy.

The [counting lemma](closeout7/Counts7.lean) gives a sufficient check by test on every possible sequence of replies, including early exits and repeats. The [soundness proof](closeout7/Sound7.lean) applies the resulting bound to the same recorded bytes and extraction event as the physical custody theorem. With $L ≤ 1369$ the bound is

    f S + J(L) < 2^(-133),     J(L) = (choose(L,2) + L(L+1)) / 2^256.

I proved $S ≤ 0.997 · 2^{-133}$ in Lean. Evaluating the unrounded rational expression at $L=1369$ gives approximately $2^{-133.049082}$. The [exact-field sum](PROOF128.md#round-errors-in-transcript-order) counts each test once and is approximately $2^{-133.546341}$.

## The wallet comparison

The [experiment](closeout7/Game7.lean) samples one master seed per requested payment. If the client requests $n$ payments and makes $r$ visible oracle queries, the recorded drive requires $r ≤ L$. The ledger interface reads the payment family and submitted offers. I proved that both projections agree with the variable client. Only the wallet drive and simulation run the client.

In [Compare7.lean](closeout7/Compare7.lean) I applied the adaptive simulation bound at the actual $n$ and $r$. I added the probability of a repeat among the $8n$ attempt seeds, bounded by $8n(8n-1)/2^{257}$. For $n=1$ and $r ≤ 1369$ the combined distance is at most $620901/10^{45}+2^{-211}$. Raising both sides to the 25th power gives the strict comparison with $2^{-3256/25}$.

For a fresh honest request I projected the driver law to [one master seed](closeout7/Fresh7.lean). Exhaustion has probability below $42078/10^{13}$ and failure to publish a proof accepted by the verifier has probability below $4208/10^{12}$. The pool separately checks the payment expiry on successful ASQ2 calls.

## General form

The [general pool theorems](closeout7/Pool7.lean) leave the counts and work parameters free. For $Q$ additional reads and $k$ submissions the [corollary](closeout7/Corollaries7.lean) allows $L ≤ Q+1369k$ and charges up to $Q$ arbitrary inputs separately from the test counts. The bound is

    f (Q · readLimit + k S) + J(L) ≤ Q · 2^(-133.6) + k · 2^(-133) + J(L).

Without the stage counts the funds conclusion retains the full-log bound $L · 2^{-133.6}+k · 2^{-133.5}+J(L)$. In either case the note conservation bound adds the ledger game at the external work plus the ledger allowance. The redirect bound charges the wallet distance, simulation and extraction errors and twice $\min(1,t/2^{128})$, where $t=U+5912(r+1124n)+99014419355k$ and $U$ covers the work outside the batch extractor.

## Remaining obligations

Construct a joint spending instance with a result-dependent wallet, both histories and the submitted verifier calls. Verify the parsed counts on all paths through the intended oracle schedule. Justify the runtime, allocation, entropy and publication premises, and account for the browser preparation hashes, framing and receipt verification. An overall work claim above 128 bits also requires independent accounting for both work meters and adequate bounds for SHA binding and the [Poseidon2 games](TRUST-V2.md#cryptographic-assumptions). The [PIN-6 ledger](PARITY4.md) records the wider release work.

## Reproduction

The source revision is `db40a98e43b`. I checked translation prefixes `6449e344`, `16506334`, `3083671b`, `83aeeae3` and `cc3f06a0` for the verifier, prover, pool, R13 client and browser wrapper respectively. I used the PIN-6 cache through LEAN_PATH and fresh object directories. Each invocation ran Lean 4.36.0-rc2 on one file with one thread, 6 GiB high, 8 GiB maximum and swap disabled.

| Focused checks | Exit | Total seconds | Largest peak RSS in KiB | Swaps |
|---|---:|---:|---:|---:|
| 17 new files | 0 | 45.11 | 5,382,592 | 0 |
| Including nine retry and browser dependencies | 0 | 79.69 | 5,382,592 | 0 |

From this directory run `python3 -B closeout7/check.py` to check source hashes, receipts, exact arithmetic and the [axiom printouts](closeout7/evidence/Single7.log). Both single and general results for each vault match the same 86 baseline names.

For Lean, prepare a fresh working directory with the [PIN-6 environment and staged R13 sources](closeout/README.md#reproducing-the-focused-checks). Copy the Lean files from `closeout7` into `src`. In the order in [runs.tsv](closeout7/runs.tsv), invoke `bash "$C/check-one.sh" MODULE` once per file, replacing dots in the module name with slashes. Here `C` denotes the absolute path of the existing `closeout` directory. Pass the resulting logs directory to `python3 -B closeout7/check.py --logs LOGS` from this directory.
