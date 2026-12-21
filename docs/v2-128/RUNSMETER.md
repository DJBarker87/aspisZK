# Counting permutation calls in the D1 reductions

I proved in Lean that the three D1 reductions return the prescribed pair or failure and produce the prescribed work receipt on every sample. After setup, salt recovery costs zero permutations, nullifier search costs two per input and commitment search costs three per opening. Each count includes every row of the relevant tables, even when the first comparison succeeds.

## From a hash request to a receipt

In the [oracle program](runsmeter/Oracle.lean), a request specifies the current sponge state and a message block. The interpreter absorbs the block, evaluates the width-24 Poseidon2 permutation, passes the full state to the continuation and adds one to the count. I proved that sequencing adds the two counts, including when the second request depends on the first reply. For example, the program for an opening first hashes the secret key to obtain the owner digest. It then absorbs the owner digest and four salt words, followed by the remaining six salt words, value and asset. I proved equality with the [model commitment](model/SpendRelation.lean) and a count of three.

The [ledger scan](runsmeter/Search.lean) reads origins, salts, values and assets directly from deposits and extracted spends. I proved equality with the projection of the full list of created notes in ledger order. This avoids hashing commitments for unrelated notes. To recover the two salt tags, the reduction compares stored salts at distinct origins and looks up each origin in the ledger.

For a target note the reduction needs the salt at the end of its path. I count one call for a deposit, zero for a salt delivered by an external spender and three for each subsequent output. Each output requires two nullifier blocks and a third block for the selected role. Write P for the sum over the requested and inventory paths, including repeats. The [programs](runsmeter/Tables.lean) prepare the entire list once per run and include P in setup. A wallet refusal suppresses the answer after evaluation, so even on a refusal the receipt includes the work.

Let t₀ be the number of targets, j the number of recovered answers among k submissions and b the number of targets with a matching ledger origin. Each target contributes at most one opening. The nullifier program hashes each of the t₀ + j inputs once and the binding program hashes each of the k + b openings once. Both compare stored digests in the original order. The following counts are **proved** in the permutation model. Pair comparisons and list traversal still take ordinary computation.

| Reduction | Calls after setup | Additional calls for a returned pair |
|---|---:|---:|
| Salt recovery | 0 | 2 for two deposits, 4 for a deposit and an output, 6 for two outputs |
| Nullifier search | 2(t₀ + j) | 4 |
| Commitment search | 3(k + b) | 6 |

The final test costs zero when the program returns no pair. I proved that the [final tests](runsmeter/Budget.lean) evaluate the three original collision predicates within the respective 6, 4 and 6 call allowances.

## Which premises remain

The [earlier construction](d1route/Budget.lean) took an auxiliary receipt and three hypotheses about abstract execution relations. In the [new construction](runsmeter/Receipts.lean) I fix the law, upstream program and search. An execution requires equality of the law and pointwise equality of both the answer and the three receipt fields. I proved `runSalt`, `runNull` and `runBind` for this relation and constructed `AuxReceipt` from the upstream execution. No abstract execution premise remains. In the [adaptive application](runsmeter/Audit.lean) I retained all nine conclusions, the same events and the same sample space. I left the original redirect theorems unchanged.

The upstream program records the caller, simulator, setup and batch phases separately. Its materialised output must agree on every sample with the sentinel decision, keys, ledger, targets, recovered answers and extracted spends in the model. The caller must fit Q, simulation must fit 2,972n, batch extraction must fit 57k, and upstream setup plus P must fit 3D + h + 6n. The list of targets must have length at most T. These conditions apply even to samples of probability zero. I also derived the [routed budget](runsmeter/Budget.lean) from both searches with shared setup. The public reader log, h + 5m private rows and any additional caller work must together fit Q.

The interpreter counts explicit requests. A pure Lean input or continuation can supply precomputed data. Applying the result to a full simulator requires establishing the provenance and cost of those data, including the SHA replies and the wallet decision. For the [external-transfer fixture](runsmeter/Example.lean) I supplied the historical spend as input and proved both input agreement and the size bounds for every key and tape. With the registered key, one owner lookup and no submissions, the three receipts total 1, 3 and 4 calls respectively. Both tables together cost 6 including the shared lookup. For a refusal with two copies of a deposit path and no matching origin I proved counts of 6 and 2 for nullifiers and openings.

## Work and conditional bounds

Each work unit counts a SHA-256 compression or a Poseidon2-24 permutation. For n honest requests, h keys, k submissions, a deposit allowance D and a target allowance T, the **proved conditional ceiling** outside Q before the final pair test is

    u = 2972n + 57k + (3D + h + 6n) + 2(T + k) + 3(k + T).

At n = h = k = m = 2²⁰, D = 2²³ and T = 3 · 2²⁰ the five terms sum to

    3,116,367,872 + 59,768,832 + 32,505,856 + 8,388,608 + 12,582,912 = 3,229,614,080 = 385 · 2²³.

The exact logarithm is 23 + log₂(385), approximately 31.588714636. The setup and target allowances are **estimates** for a general campaign. In particular, T alone gives no bound on path depth. A full honest private transfer can cost eight setup calls even before separate path reconstruction, as discussed in the [scope assessment](REFEREE-D1PATH.md).

For the joint event of the adaptive theorem, put t = Q + u, d = h + 5m and p = 2³¹ − 1. Here A is the [recovery error](model4/SoundWork.lean), N and S are the nullifier and salt curves and B is the commitment curve. For d ≤ t and t + 6 < 2¹²⁸ the conditional bound is

    F = min(1, A(n,Q) + (2dt + 1 + kh)/p⁶ + N(t+4) + S(t+6) + B(t+6)).

I reproduced the [27 exact rational calculations](d1route/budget_grid.csv) with both extra privacy allowances zero and B = S for illustration. The table gives **calculated** logarithms rounded to nine decimal places. The last column normalises by caller work Q. The bound including sentinel refusal adds the refusal probability before capping at one.

| Q | −log₂ F | log₂(Q/F) |
|---:|---:|---:|
| 0 | 103.467223301 | undefined |
| 1 | 103.467223300 | 103.467223300 |
| 2⁶⁴ | 69.601649627 | 133.601649627 |
| 2⁹⁶ | 37.601649602 | 133.601649602 |
| 2¹⁰¹ | 32.601648844 | 133.601648844 |
| 2¹⁰² | 31.601648061 | 133.601648061 |
| 2¹²⁰ | 13.240418024 | 133.240418024 |
| 2¹²⁷ | 1.375957610 | 128.375957610 |

Target not yet established. More than 128 bits of classical security without grinding still requires a complete metered campaign, a uniform wallet with refusal probability and registry coverage, justification of the ideal model and fixed-permutation collision and binding assumptions, and resolution of the SHA-256 birthday limit. The [PIN-4 candidate](V2-PIN-4.md) also requires source, compiler and runtime correspondence for verification and settlement in one transaction within 1,300,000 CU after staging.

## Reproduction

I measured the seven successful single-file compiles at source revision `ce279dcacf3` on branch `v2-128-runsmeter` with Lean 4.36.0-rc2. The [compile receipts](runsmeter/checks.tsv) give 19.20 seconds summed wall time, 4,756,612 KiB maximum RSS, zero swaps and exit status zero throughout. The [56 axiom reports](runsmeter/axioms.tsv) contain only subsets of `propext`, `Classical.choice` and `Quot.sound`. I reused the compiled D1 dependencies after matching all 43 staged source hashes. PIN-4 passed 35/35. I made no CU measurement.

From `docs/v2-128`, use a fresh Lake workspace with the D1 cache described in [D1PATH.md](D1PATH.md#reproduction) and its library paths exported. Set WORK to the workspace. The [single-file runner](d1sound/one.sh) starts each compile in a separate user scope with 6 GiB memory high, 8 GiB maximum and zero swap allowance.

```sh
set -eu
mkdir -p "$WORK/src/runsmeter"
cp runsmeter/*.lean "$WORK/src/runsmeter/"
cp d1sound/one.sh "$WORK/"
for name in Oracle Search Tables Receipts Budget Example Audit
do
  (cd "$WORK" && bash one.sh "runsmeter/$name")
done
python3 -B runsmeter/receipts.py "$WORK/logs" ce279dcacf3
python3 -B d1route/budget_grid.py --check
```
