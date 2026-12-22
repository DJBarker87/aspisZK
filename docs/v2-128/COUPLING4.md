# Seed reservations in the PIN-5 browser wallet

The browser wallet can return `Entropy` after a successful random draw because the wallet reserves a slot before each attempt and the durable nonce file holds 65,536 records. The [experiment](MULTIRHO.md) allows up to 1,048,576 payments, including repeated proof requests for the same valid payment.

Consider a client that asks for 65,537 proofs without spending the input and records whether any request returned a seed error. Suppose each request reaches reservation and the wallet has exclusive access to the same file throughout. The client observes a seed error with probability one in the wallet and probability zero in the [public simulator](multirho/Aborts.lean#L18).

I stopped at this counterexample to the wallet comparison. The [translated master-seed driver](retry5/Driver.lean) accepts a master seed directly and omits the browser's reservation check. The result leaves the comparison for that driver alone open. I retained the hypotheses in [ComposeCoupled.lean](coupling/ComposeCoupled.lean).

## A single request with a full file

I used the [browser bridge](wallet/web/rpc_bridge.js#L47) with in-memory file handles and Node's SHA-256. I supplied the digest of the [linked transfer](b3replay/chain-fixtures/step2_transfer_A_to_R_C1.statement.bin) and the integers 1 through 65,536 encoded as 32 little-endian bytes. The bridge called write and flush for every record. I then requested a fresh reservation with integer 65,537 for the [linked withdrawal](b3replay/chain-fixtures/step3_withdrawal_C1_to_C2.statement.bin) and for the transfer. Both calls returned `Error: nonce capacity used up`. Repeating the first reservation returned `false`. After reopening the same files I obtained the same answers. The 5,242,880 bytes in the nonce file remained unchanged.

The [capacity test](wallet/web/rpc_bridge.js#L59) is independent of the statement and seed. On reopening, the bridge sets the next index to one past the last occupied record. The [Rust adapter](wallet/src/rpc_bridge.rs#L138) requires a successful reply containing `true`. Both the [single-threaded wrapper](wallet/wallet_v2_overlay.py#L38) and the [parallel session](wallet/src/browser_payment_v2.rs#L142) return `Entropy` on refusal, before starting the attempt. The [worker](wallet/web/flow-worker.js#L338) reports the error to the caller. I exercised the JavaScript reservation path and traced the Rust callers in source. The test used synthetic inputs to the reservation function and made no RPC calls.

## The failure event

I represented the visible `Entropy` outcome by `Wire.Result.failedSeed`. This is a choice of observation. The [driver projection](coupling/ClientRun.lean#L23) leaves the response to other errors to its caller. A caller who can distinguish reservation refusal directly can record the same bit. The bit concerns the wallet's ability to start proving and gives no evidence of disclosure of a payment witness.

In [Capacity.lean](coupling4/Capacity.lean) I modelled each request by a refusal or by the number of additional slots required for retries after the first reservation. I allowed any schedule, including choices that depend on the entire random sample. With no free slots, the first request fails. With \(0<k<n\) slots for \(n\) requests, either the first request reports a seed error or at most \(k-1\) slots remain for \(n-1\) requests. By induction the client always records an error. I proved separately by induction that the simulator preserves the initial Boolean value at every oracle history. Starting from false, the two Boolean laws therefore have statistical distance one. This step requires no assumption on the witness arithmetic.

The [monitor](multirho/Aborts.lean#L52) permits arbitrary implementation behaviour on samples where the capped model encounters a private sampling failure. Filling the wallet file does not set that mark. In [ReservationGap.lean](coupling4/ReservationGap.lean) I granted the model its valid witnesses, zero inactive sums and prescribed masked arithmetic. If refinement held, the existing replacement theorem and model bound would give distance below \(2^{-130}\) for the same client. This contradicts the distance of one. I proved the negation of `RefinesUntilFailureFor` for every expansion permutation when \(k<n\le 2^{20}\), and of `RefinesUntilFailure` for an empty file with 65,537 requests and a full file with a single request. The Lean result concerns the reservation count and this observation of errors. The connection to the browser uses the source argument above.

## Minimal correction

For the current wallet, include the initial reservation state and a reservation step before every attempt on both sides of the experiment. Return the same visible refusal and stop before issuing any attempt queries when the store is full. For the capacity branch a count of remaining slots suffices. Duplicate refusals also require the reserved pairs or a proved bound on replacing the duplicate check. Preserve the durable records and the refusal on storage errors. An alternative implementation change for capacity alone would append new durable segments while retaining every old record and checking duplicates across segments.

The retry schedule also matters for the remaining count. The [model](coupling2/CampaignLog.lean#L22) hashes the master and retry index after rejection. The wallet draws and reserves a fresh seed each time. The [parallel worker](wallet/web/flow-worker.js#L103) permits 16 iterations, while the [translated loop](retry5/Driver.lean#L31) permits eight. A corrected comparison must account for the attempts actually reached, including failures before publication, and rederive the bound for the resulting joint history.

Target not yet established. The eighteen library contracts, wallet entropy and adopted HKDF-PRF assumption leave the reservation state unconstrained. The [remaining driver obligations](COUPLING3.md#which-facts-still-require-proof) include the wallet fields and witness, replay arithmetic, lower-rank equality, stopping branches, publication bytes and the ordered prover and settlement queries. The overall target above 128 bits without grinding also requires the concrete hash argument, shared campaign analysis and correspondence with compiled verification and settlement. I made no on-chain changes or CU measurements. The budget is 1,300,000 CU for verification and settlement including pool operations in one transaction after staging.

## Reproduction

I used branch `v2-128-coupling4`, proof revision `e9bd9b7769d`, [V2-PIN-5](V2-PIN-5.md), Node 23.1.0 and Lean 4.36.0-rc2. All 38 pin checks passed and the stage verified 1,241 source hashes. I used a fresh object directory with the PIN-5 cache on the import path. Eight sources in the wider base cache differed from the stage outside the focused imports. Among 994 imported sources located in the stage, the only difference was an introductory comment in the external ArkLib curve bridge.

I ran one Lean job at a time with a 6 GiB high watermark, an 8 GiB limit and swap disabled. The four [focused checks](coupling4/runs.tsv) exited zero in 7.34 seconds of summed wall time with peak process RSS of 4,713,372 KiB and zero swaps. The [eleven axiom reports](coupling4/axioms.txt) list only `propext`, `Classical.choice` and `Quot.sound` or a subset. I ran no full replay.

| Item | SHA-256 |
|---|---|
| Nonce file after 65,536 writes | `2175a65c9ce869fc784dd734527398e2e3d2a957a44697b7d4c108dc22996051` |
| Run receipts | `48f23fb953dd4730468db92212bdf32614fdfd3cd2e05e4f9ca7e5ca170559d2` |
| Axiom reports | `076a0c5980341f7525365270fbaab5b7492a522dec55bf085fce0abc7913cfd1` |

Use the [PROVER9 environment](PROVER9.md#reproduction) and a fresh absolute stage directory on the build host. The two new modules import only the monitors and PIN-5 model dependencies, so the base cache suffices for both cache arguments.

```bash
set -euo pipefail
bash docs/v2-128/pin_check5.sh .
V2=$PWD/docs/v2-128
node "$V2/coupling4/reservations.mjs"
python3 -B "$V2/port5b/stage.py" "$FRESH" --compiled-only --with-prover5 \
  --pin5-verifier-dir "$VERIFIER_RAW" --pin5-prover-dir "$PROVER_RAW"
cd "$FRESH"
bash "$V2/coupling/check.sh" Monitor MonitorFor
cp "$V2/coupling4/"*.lean src/
PROVER_CACHE="$PIN5_BASE" bash "$V2/coupling3/check.sh" Capacity ReservationGap
cat logs/{Monitor,MonitorFor,Capacity,ReservationGap}.time
grep 'depends on axioms' logs/{Monitor,MonitorFor,Capacity,ReservationGap}.log
```
