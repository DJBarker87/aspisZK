# The R3 wallet and the master-seed driver

I proved equality with the translated driver for the [R3 reservation model](coupling5/WalletRun.lean) whenever the wallet can reserve the pairs it reaches. This includes the attempt number and proof bytes on success and the stopping outcome on failure. There is no capacity hypothesis. I also proved that a client making two requests for the same payment can distinguish a duplicate reservation on a particular sample, even from an empty initial file. With the [previous observation of seed errors](COUPLING4.md#the-failure-event), pointwise refinement of the wallet is therefore false. The narrower question for the driver alone remains open.

## Reservations and publication

I represent a reservation by a pair of digests, the hash of the public statement and the attempt seed. I keep the newest records first. For a file of any finite length a reservation succeeds exactly when the pair is absent. After reopening, a pair occurs in the combined list exactly when it occurs in the legacy or the new records. Every attempt preserves all earlier entries, including an attempt that ends in rejection or a terminal error.

For a fixed hash table and master I [identified the eight seeds](coupling5/WalletDriver.lean) with the translated derivation. The first is the master. Later indices use the domain, master and index from [the driver](retry5/Driver.lean#L94). Given success of the translated encoder and equality to the public field encoding, I [identified the first component](coupling5/Prefix.lean) of each reservation with the hash of the model's 2,037 bytes. This argument holds for both payment variants.

Suppose that the two shared tables have been allocated and that appending just the pairs through the first terminal outcome leaves the ledger free of duplicates. I proved by induction on the number of attempts left that the wallet then has the driver's entire result. On rejection I apply the induction hypothesis with the new pair already present. For any other outcome the run ends at that pair. At zero remaining attempts the outcome is exhaustion. Applying the same public projection on each side preserves equality, including the returned vector of bytes. I [extended the equality](coupling5/CampaignWallet.lean) to adaptive clients by carrying the updated ledger into each continuation. Comparison with the monitored payment model additionally uses the [live-attempt hypotheses](coupling/Stopping.lean).

I [proved the exact list of attempts](coupling5/Issued.lean) in chronological order. Filter the eight indices by the condition that all earlier results were rejections. For each retained index, concatenate its retry query, empty at zero, with its body queries. On a fresh run this gives the order used in the [campaign calculation](coupling2/CampaignLog.lean#L19) before reversal for storage. For any initially duplicate-free ledger I also proved the alternative in which the first duplicate occurs. Its retry query follows the preceding complete bodies, and its own body contributes no query. The model takes each body list as an argument. The wallet's separate initial statement hash precedes this list.

The Lean comparison uses the open-hash translation with the same table on both sides. Its relation to the original host functions uses the [two oracle equalities](coupling/Running.lean). I modelled successful durable storage and used the translated attempt as the body. I connected the Rust callbacks, browser file operations and parallel sessions to this account by source inspection and [tests](V2-PIN-5R3.md), including byte equality for one fixed master. I have no machine-checked translation of those parts.

## A repeated master

Consider the [two-request client](coupling4/Capacity.lean#L42) which remembers whether it has seen a seed error. Let it ask twice for the same payment with the same master on the same table. After the first request the first pair is present, whether it was already there or the wallet has just reserved it. The second request therefore returns a refusal before proving. When the observer records `Entropy` as a seed error, the client's answer is true for any initial ledger.

For the [comparison with the monitor](coupling5/DuplicateGap.lean) I assumed valid model witnesses and the prescribed masked arithmetic, including the inactive sums. There exists an unmarked sample for this client. Otherwise constant refusal would satisfy refinement on every sample, contradicting the [zero-slot case of the earlier bound](coupling4/ReservationGap.lean). Keep the table and the first master of an unmarked sample and replace the second master by the first. The model repeats the same first response, so it still has no private sampling failure. Its client returns false. Thus neither allowed outcome of the pointwise comparison holds on this sample. I proved this for any expansion permutation and [specialised it](coupling5/Prefix.lean) to `RefinesUntilFailure`.

This argument gives no estimate of the probability of a duplicate. It concerns repeated proof requests, with no need to submit a payment. To compare distributions while preserving duplicate protection one would need to account for the reservation state on both sides or bound the probability of reaching an already reserved pair under the joint law. The translated master driver has no such refusal.

## Progress on the driver

For [two successive relation rounds](coupling5/ReplayWallet.lean) I assumed two 240-byte frames of six canonical decic coefficients each, canonical challenges and a canonical initial claim. I derived both translated calls, canonicality of the result and the nested Horner evaluation including the omitted coefficient in each round. I also evaluated the translated cubic. Given the two canonical halves of the line sums and the canonical inputs, I [derived the combined call](coupling5/LineReplay.lean), the fifth pair and the two cubic values.

For the [rank comparison](coupling5/LowerRank.lean), write \(v_j\) for raw vector \(j\) in the 119-dimensional observation space and \(B\) for the span after balancing against \(v_{1023}\). I proved that the two ranks agree exactly when \(v_{1023}\in B\). In particular, suppose \(\sum_j w_j v_j=0\) and the sum of the coefficients on the inactive rows is nonzero. The same combination of the balanced vectors is the negative of that sum times \(v_{1023}\). Division gives membership even when the balanced rank is below 119. I still need such membership on every passing lower-rank input.

Target not yet established. For unconditional driver refinement I still need the [wallet fields and witness](COUPLING3.md#which-facts-still-require-proof), actual encoded bytes and fingerprints, the replay body and query bounds, preparation, joint coefficients, line halves and equality test. I also need the translated guard and stopping branches, the returned layout including salts and certificate, and the ordered body and settlement queries with a common budget and observation. The overall objective of more than 128 bits of classical security without grinding also requires concrete hash bounds, shared campaign analysis and correspondence with compiled verification and settlement in one transaction within 1,300,000 CU after staging.

## Reproduction and trust

I used branch `v2-128-wallet5r3`, Lean source revision `2272e945b83392a0a540ebbded16473e17b666a3` and Lean 4.36.0-rc2. I ran [26 focused targets](coupling5/runs.tsv), including dependencies, in a fresh object directory on `BUILD_HOST`. All exited zero with 98.55 seconds of summed wall time, peak process RSS 5,661,632 KiB and zero swaps. These figures cover the successful checks. I ran no full manifest replay.

I recorded [115 axiom reports](coupling5/axioms.tsv) from `#print axioms`. For the abstract prefix, replay and rank results I obtained only `propext`, `Classical.choice` and `Quot.sound`. For the driver equality and the wallet counterexample I obtained 33 additional translated external declarations. No report contains `sorryAx`. The run and axiom files have SHA-256 digests `49066b8a205741344d86bb4ecc40a0d06c71f73ca682e5064f26e35b5a0bde44` and `bee99971ca8486baf9dcd33e4c7481002b8cf8594802836046a27e752917e40e`, respectively.

Use the [PROVER9 environment](PROVER9.md#reproduction) with a matching PIN-5 base cache, the staged source directory from [COUPLING3](COUPLING3.md#reproduction-and-measurements) as `IMPORTS` and a fresh absolute directory on a case-sensitive filesystem. I used [selected source ranges](coupling5/parts.py) for the frame reader and relation round, checking the input hashes against the earlier import receipts. No object from the import directory is needed.

```bash
set -euo pipefail
bash docs/v2-128/pin_check5.sh .
bash docs/v2-128/pin_check8.sh .
V2=$PWD/docs/v2-128
mkdir "$FRESH"
cd "$FRESH"
bash "$V2/coupling5/check.sh" Driver Seed Parametric Running Stopping Monitor MonitorFor \
  ClientRun Adaptive Capacity ReservationGap WalletRun WalletDriver CampaignWallet \
  DuplicateGap Prefix Issued LowerRank
python3 -B "$V2/coupling5/parts.py" "$IMPORTS"
bash "$V2/coupling5/check.sh" ErrorSurface5 Checkpoints6 CopyHelperRefine5 AttemptRefine5 \
  Prover4Base RoundRead ReplayWallet LineReplay
```
