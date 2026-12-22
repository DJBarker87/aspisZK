# Reservation refusals in the R3 wallets

Consider a campaign of one request after the wallet reopens a file with a single record. The probability of a repeat among the new masters is zero. For the statement in the record, the probability that a fresh uniform master matches the stored seed is exactly \(2^{-256}\). I proved in [Lean](coupling6/Reservation.lean) that for some fixed single record the pointwise comparison with the current monitor fails, even if every vector of new masters is injective. I kept the premises in [ComposeCoupled](coupling/ComposeCoupled.lean#L43).

## Which seeds the wallets reserve

For a public statement with digest \(d\), the [wallet](pin8/client.rs#L69) draws a 32-byte master \(s\) with `getrandom`. The [driver](../../crates/aspis-r1-cost-probe/src/f5w24_prover.rs#L1849) takes \(s\) for attempt zero. After a rejection the driver derives the seed for attempt \(i\), from 1 to 7, by hashing the ASCII string `UNPROVED:V2:F5W24:RETRY`, the master and the single byte \(i\), in order. The [overlay](pin8/overlay.py#L39) copies the loop into the wallet. Before each attempt the [wallet callback](pin8/client.rs#L45) reserves the pair of \(d\) and the attempt seed. On refusal the wallet returns `Entropy` before executing the body.

The [CLI](wallet/src/bin/wallet_v2.rs#L215) compares both fields with each stored pair. The [browser](pin8/nonce.js#L49) reads previous records on reopening and [compares both fields](pin8/nonce.js#L72) before appending. Neither wallet distinguishes a retry seed from a master in the record. The HKDF assumption for wallet keys gives no extra randomness for these comparisons.

## One request with an earlier record

As in [COUPLING5](COUPLING5.md#a-repeated-master), the client records a seed error when the wallet returns `Entropy`. I assume successful entropy, allocation and storage for the example. The client requests a proof once and never submits a transaction. For a ledger containing only \((d,s)\), a draw of \(s\) gives a refusal. Changing the draw to a different master allows the first reservation for the same public input. The public statement alone therefore cannot determine the refusal.

The [pointwise obligation](multirho/Aborts.lean#L120) requires agreement on each sample unless the model marks a private sampling failure. To prove `historyGap` I fixed the payment, the model witnesses and the masked arithmetic as in [the earlier comparison](coupling4/ReservationGap.lean). Suppose every fixed single record satisfied the obligation. On each sample apply the corresponding universal statement to the record containing the sample's master and the payment digest. By `prior` the client returns true. Constant refusal would therefore satisfy the obligation on every sample, contradicting the one-request case of [the zero-slot theorem](coupling4/ReservationGap.lean#L47). Consequently there exists a single record fixed before sampling for which the obligation fails.

## Two different masters from an empty file

Let \(t\) be the first retry seed for \(s\), with \(t\ne s\). If attempt zero returns `Rejected`, the wallet reserves \((d,t)\) before executing attempt one. Whatever happens in the second body, both records remain. If the next request for the same statement draws master \(t\), the wallet refuses before any body query. I proved [the refusal after a retry](coupling6/Reservation.lean#L49) for the translated attempt in the R3 reservation model. The implication assumes a rejection. I did not establish a naturally rejecting SHA-256 fixture.

I ran [two tests](coupling6/reservations.test.mjs) against the pinned browser reservation code with in-memory file handles and the [linked transfer and withdrawal statements](b3replay/chain-fixtures). I reopened a single-record file and separately supplied the two reservations for the rejection branch using the test master of 32 bytes of value 42 and its actual SHA-256 retry seed. Both refusals preserved every byte of the log. The store accepted a different seed in the first test and a different statement in the second. The tests exercise the store directly. Node 26.13.1 exited zero in 0.07 seconds with peak process RSS 55,604 KiB and zero swaps.

## Minimal correction to the experiment

Retain duplicate protection. For a refusal determined by public history, apply the same stopping rule to both experiments before the next body and give the client the same error and continuation. For a duplicate, mark the first repeated reservation pair, including a match in the initial file. Stop the wallet at the actual refusal, retaining the retry query if the index is positive. Charge the probability of the mark once in the comparison with the driver. Adding a term to a distance cannot by itself change the pointwise obligation.

Write \(N=2^{256}\) and let \(h\) count the distinct seed values in a fixed initial file, ignoring the statement field. Define

\[
B(h,m)=1-\frac{(N-h)_{m}}{N^m},
\qquad (a)_m=\prod_{i=0}^{m-1}(a-i)
\]

with the product zero for \(m>a\). Among the \(N^m\) equally likely vectors of independent uniform draws, exactly \((N-h)_m\) are injections into the remaining seeds. I proved [the count and probability](coupling6/Birthday.lean) for any finite index type. For \(n\) independent uniform request masters the exact probability of repetition is \(B(0,n)\).

I also proved the following conditional distance bound in `addReservationCost`. If two continuations agree on every injective vector avoiding the old seeds, and the second distribution is within \(\delta\) of the simulator, the first is within \(\delta+B(h,m)\). For each binary test the difference is zero on the agreeing vectors and at most one elsewhere. Averaging and applying the triangle inequality gives the sum.

For a fixed initial seed set independent of the random oracle and fresh masters, the following counting argument covers retries. Allocate all \(n\) masters in advance, including unused requests. A repeated master or a hit on an old seed already marks the enlarged event. Conditional on any remaining master vector, the \(7n\) retry inputs are distinct because the master and index have fixed lengths. In a uniform shared table containing all these inputs, the probability that the retry outputs avoid all earlier seeds and each other is \((N-h-n)_{7n}/N^{7n}\) when \(h+n\le N\). Multiplying by \((N-h)_n/N^n\) gives the probability of avoiding the enlarged event. The resulting upper bound for the wallet distance under the driver comparison is

\[
\delta+B(h,8n)\ \le\ \delta+\frac{8nh+\binom{8n}{2}}{2^{256}}.
\]

Counting unused attempts and ignoring the statement field can overestimate refusals. For \(h=0\) and \(n=2^{20}\), the union bounds for masters alone and all potential attempts are below \(2^{-217}\) and \(2^{-211}\), respectively. The bound for all attempts already includes the master term. For a history generated with the same oracle, include the earlier requests in the campaign or justify the conditional law of the remaining table. The counting argument for retry inputs is on paper. The Lean distance theorem treats a uniform vector and does not identify the joint law of the R3 table and ledger.

## Remaining obligations

Target not yet established. The [composition](coupling/ComposeCoupled.lean#L59) concerns the translated driver. The wallet comparison still requires the enlarged failure event under the joint law, correspondence for wallet fields and witnesses, replay inputs, lower-rank membership, stopping branches, publication bytes and the complete ordered query schedule. The overall objective of more than 128 bits of classical security without grinding also requires concrete hash bounds, shared campaign analysis and correspondence to compiled verification and settlement including pool operations in one transaction within 1,300,000 CU after staging. I changed no wallet or on-chain code and made no CU measurement.

## Reproduction

I checked both pins on branch `v2-128-coupling6` at `a64a9be0256`. The Lean sources are in `73637b6b5190796f862c3953bea4079daf438982`. I ran [16 focused targets](coupling6/runs.tsv) on BUILD_HOST with Lean 4.36.0-rc2 and a fresh object directory. The successful checks took 31.85 seconds in total with peak process RSS 4,739,956 KiB and zero swaps. I recorded [56 axiom reports](coupling6/axioms.tsv). For the counting and distance results Lean reported `propext`, `Classical.choice` and `Quot.sound`. For the reservation results Lean also reported 33 translated external declarations. No report includes `sorryAx`.

From the repository root, set the [PROVER9 environment](PROVER9.md#reproduction) for a matching PIN-5 cache and set `FRESH` to a new absolute directory on a case-sensitive filesystem. The focused checks read the verifier and prover caches through `LEAN_PATH`.

```bash
set -euo pipefail
bash docs/v2-128/pin_check5.sh .
bash docs/v2-128/pin_check8.sh .
V2=$PWD/docs/v2-128
mkdir "$FRESH"
cd "$FRESH"
bash "$V2/coupling5/check.sh" Driver Seed Parametric Running Stopping Monitor MonitorFor \
  ClientRun Adaptive Capacity ReservationGap WalletRun WalletDriver CampaignWallet
cp "$V2/coupling6/"{Reservation,Birthday}.lean src/
bash "$V2/coupling5/check.sh" Reservation Birthday
cp "$V2/pin8/nonce.js" "$V2/wallet/web/ordinary.js" .
node --test "$V2/coupling6/reservations.test.mjs"
```
