# Counting the D1 simulation and extraction

For [PIN-4](V2-PIN-4.md) I fixed the computation that supplies the ledger and the candidate spends to each of the five reductions in the [joint campaign](D1CAMPAIGN.md). A receipt has to agree with that computation on every sample, including a refusal or a tape of probability zero. I proved that the four costs on the external transfer example are 1, 3, 4 and 6 primitive calls. Omitting the owner calculation would give 0, 2, 3 and 5. None of those shorter receipts satisfies the new execution relation.

## From the wallet to the ledger

I count one unit for a width-24 Poseidon2 permutation or a SHA-256 compression block. The front end first computes the owners of the h registered keys. It checks the whole finite menu of payments because a sentinel failure anywhere in the menu can cause a refusal. For each entry I charge two permutations for the input commitment, two for the nullifier, one for each of the two output salts and two for each output commitment. Both salt derivations start from the same final nullifier state. I evaluate both roles even for a withdrawal, giving ten calls per entry.

The simulator takes the same random tape as the D1 client experiment. I proved equality with the original simulation by induction over the client's requests. I record each caller query and its reply, including repeated requests, and separately record the transcript queries published for the payment and the Merkle queries made during simulation. The caller sees the programmed replies where applicable. Padding the pure history to r + 1124n entries uses tape words. For a request of b bytes I charge 1 + floor((b + 8)/64) blocks.

I proved an upper bound of 493 blocks for the 245 possible transcript positions, allowing a block even for a skipped squeeze. The three trees contribute at most 388, 388 and 348 vertices. Each costs two blocks plus an extra 7, 2 or 2 respectively for a leaf, with at most 21 leaves per tree. This gives 2,479 blocks for the trees and 2,972 in total per honest request. The calculation applies to the recorded byte strings on every tape.

I use the D1 batch extractor once on the padded history. For a fresh offer I take the recovered rows. For a replay on an enabled menu I look up the first matching payment by public bytes and use its saved rows. With no witness I use zero rows. I evaluate all 57 permutation blocks for every slot and compare the resulting states with the recorded cells. I also require public validation and the D1 algebraic constraints before reading a spend, with the existing default entry on failure. I check each deposit salt and commitment separately for three permutations. I assemble the ledger from these deposits, the prior entries and the indexed spends, and filter the inventory using the owner table.

I proved that the public payment, secret key, input salt and both output salts agree with the existing extraction on all rows. Agreement on the entire spend is a separate premise. In [the ledger definition](model/Bridge/Entry.lean#L37-L40) the witness comes from an existence theorem which specifies those four private fields. Directly reading the values, owners, pair and path from the trace requires agreement with that choice on valid rows. The front end reads the cells directly. It uses the equality only in the comparison with the old ledger.

The original [Front interface](runsmeter/Receipts.lean#L42-L68) permits an arbitrary ready frame. I proved equality of the complete record after compiling the block requests to that interface and replaying the two SHA logs. Even with malformed input, setup costs at least h. Each campaign reduction fixes its own search and uses the interpreter which retains the resolved targets as well as the record. This avoids a second traversal for the search. No caller can supply a ready frame to this relation.

I also proved simultaneous satisfiability of the five collision assumptions with B = S on the external transfer fixture, for any key law and a claim repeating the same note. There is one registered key, a prior transfer at the fixture key, and no requests or offers. No reduction can return a winning pair there. The general campaign still assumes the collision bounds.

## Memoisation and the auxiliary allowance

I use one cache per key vector for both the payment menu and the final target list. The index includes the whole path, with the spender and output role at each step. For the union of all prefixes, let R count distinct deposit roots and E distinct output edges. I proved that filling the cache from empty takes exactly R + 3E permutations. An external root supplies its salt directly. A chain from a deposit to depth d costs 1 + 3d even if every intermediate depth occurs in any order and with repetitions. For 3 · 2²⁰ copies of the same depth-four path this gives 13 calls in place of 39 · 2²⁰. Traversing lists, testing membership and comparing pairs still take time outside this measure.

Write L for a bound on the menu size, D on deposits, T on targets and P on R + 3E. Assume at most k + T ledger spends. For n honest requests and k offers I proved the following common allowance outside the caller budget Q. I retain both search terms even though an individual reduction may use less.

    u = 2972n + h + 10L + 3D + P + 57k + 2(T+k) + 3(k+T)

For the numerical estimate I took n = h = m = L = 2²⁰, D = 8n and T = 3n, with m the number of private spend rows in the routing model. I assumed at most 8n distinct deposit roots and 2n distinct output edges across both lists, giving P = 14n. A target count alone places no bound on the size of this union. Under these assumptions setup costs at most 49n = 51,380,224, an increase of 18n over the earlier allowance. The totals below are proved arithmetic conditional on those sizes.

| Outside Q | k = 2²⁰ | k = 2⁴⁰ |
|---|---:|---:|
| Simulation | 3,116,367,872 | 3,116,367,872 |
| Setup including paths | 51,380,224 | 51,380,224 |
| Batch permutations | 59,768,832 | 62,672,162,783,232 |
| Nullifier search | 8,388,608 | 2,199,029,547,008 |
| Opening search | 12,582,912 | 3,298,544,320,512 |
| Total u | 3,248,488,448 | 68,172,904,398,848 |

The separate bound on batch extraction is 5912(Q + 1124n) + 99014419355k model operations. At Q = 2⁹⁶ and k = 2⁴⁰ this is 468,396,896,893,198,269,258,311,244,185,600 operations.

## Joint probability

Put t = Q + u, d = h + 5m and p = 2³¹ − 1, with d ≤ t and t + 6 < 2¹²⁸. I use the [D1 recovery term A and the nullifier and salt curves N and S](D1CAMPAIGN.md). I charge recovery once for the union. There are two nullifier games, one salt game and two opening games, for consumption and reuse. The extra four or six calls cover verification of the returned pair.

    K = (2dt + 1 + kh)/p⁶
    F = min(1, A + K + 2N(t+4) + S(t+6) + 2B(t+6))

I calculated the table with exact fractions at k = 2⁴⁰, rounding only the logarithms. Each entry is log₂(Q/F). The first column assumes the salt curve for opening binding. For Poseidon2's 128-bit design level I used the illustrative birthday curve C(v) = min(1, v²/2²⁵⁶) for both openings. A design level alone does not imply a probability curve. The last column is a sensitivity calculation replacing all five collision terms, outside the Lean theorem which fixes N and S.

| Q | B = S | B = C | N = S = B = C |
|---|---:|---:|---:|
| 1 | 103.467046 | 103.467046 | 103.467046 |
| 2⁶⁴ | 133.601650 | 133.601650 | 133.601650 |
| 2⁹⁶ | 133.601650 | 133.601650 | 133.601650 |
| 2¹⁰¹ | 133.601649 | 133.601648 | 133.601646 |
| 2¹⁰² | 133.601648 | 133.601646 | 133.601643 |
| 2¹²⁰ | 133.240418 | 132.867094 | 132.442712 |
| 2¹²⁷ | 128.375958 | 127.175767 | F = 1 |

At Q = 2⁹⁶ I proved F < 0.659000014 · 2⁻³⁷ for B = S and F < 0.659000050 · 2⁻³⁷ for B = C. Under the campaign premises the failure probability ε therefore satisfies (ε/Q)⁵ < 2⁻⁶⁶⁸ in both cases. At Q = 2¹²⁷ the single opening in the routed calculation gives 127.654497 for B = C. Including the second opening gives the joint figure above. With the linear assumption B(v) = min(1, v/2¹²⁸), the joint figures are 126.985221 at Q = 2⁹⁶ and F = 1 at Q = 2¹²⁷. At Q = 0 the normalisation is undefined. Small budgets are arithmetic comparisons until the caller can cover the specified workload.

## Scope

Target not yet established. More than 128 bits of classical security without grinding requires justification of the fixed permutation collision bounds and projected routing law, and a resolution of the SHA-256 birthday limit. Applying this result requires a uniform wallet with fresh seeds, masking and a refusal bound, matching menu openings, authenticated saved traces and prior spends, the witness agreement above, complete inventory and registry coverage, and enforcement of the pool markers. The recorded simulated caller queries cover the SHA dialogue. The model takes the client strategy, source data, pool history and claim as inputs. Any primitive work hidden in preparing them or in callbacks must be accounted for in Q on every tape, including rejected submissions. Lean does not enforce that condition on arbitrary functions. Correspondence with the PIN-4 verifier, prover and pool, the SBF compiler and the Solana runtime remains open for verification and settlement together in one transaction within 1,300,000 CU after proof staging. I made no new CU measurement.

## Reproduction

On branch `v2-128-front` at Lean source revision `5d3182bb6da`, I added [the concrete execution](front/Assemble.lean), [the original interface projection](front/Lower.lean), [the redirect application](front/Adaptive.lean), [the joint bound](front/Joint.lean) and [the numerical application](front/Audit.lean). The existing redirect and campaign files are unchanged. The [row comparison](front/Rows.lean), [external example](front/Fixture.lean) and [chain calculation](front/Regression.lean) give the scope of the checks.

I measured 35/35 PIN-4 checks passing and matched the 43 staged D1 source hashes and 12 source hashes from RUNSMETER and D1CAMPAIGN. The [19 focused compiles](front/checks.tsv) all exited zero, with 56.56 seconds summed wall time, 4,774,144 KiB peak individual RSS and zero swaps. The [70 axiom reports](front/axioms.tsv) use subsets of `propext`, `Classical.choice` and `Quot.sound`. The [90 calculated rows](front/grid.csv) include both campaign sizes and hashes of the uncapped fractions.

Run `bash docs/v2-128/pin_check4.sh .` from the repository root. From `docs/v2-128`, use a fresh Linux workspace with the [D1 campaign cache](D1CAMPAIGN.md#reproduction), Lean 4.36.0-rc2 and the workspace library first in `LEAN_PATH`. Each invocation of the runner uses one user scope with 6 GiB memory high, 8 GiB maximum and no swap.

```sh
set -eu
mkdir -p "$WORK/src/front"
cp front/*.lean "$WORK/src/front/"
cp d1sound/one.sh "$WORK/"
for name in Cache Depth Menu Sim Transcript Merkle Sha Batch Assemble Rows Lower Cost Adaptive Joint Example Fixture Bounds Audit Regression
do
  (cd "$WORK" && bash one.sh "front/$name")
done
python3 -B front/receipts.py "$WORK/logs" 5d3182bb6da
python3 -B front/grid.py --check
```
