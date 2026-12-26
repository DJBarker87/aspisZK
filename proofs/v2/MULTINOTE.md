# Spending two notes in one payment

I recommend testing a two-input private transfer with 17 queries over 2²⁵ fibres. Both notes can come from any lane under the same checkpoint. The wallet proves ownership once, opens both notes and pays one recipient with one fee. The pool would verify the proof, record both nullifiers and append the recipient and change commitments in one transaction after staging.

I estimate 1,285,862 compute units (CU) for the most expensive settlement, with a range of 1,269,399 to 1,308,006 against the signed limit of 1,299,999. The proof occupies 105,853 bytes. The main disadvantage is proving time, about 100 seconds on one browser thread. I would measure the integrated transaction before starting a new pin.

A wallet that owns two slots below the same parent can do considerably better. I built witnesses for both cases, including an example where the two notes came from deposits in different lanes. The short path works for two neighbouring deposits only when the leaves are siblings in the same lane. A common checkpoint alone gives no guarantee of proximity.

## Cost of each design

[The earlier two-input study](TWOIN.md) estimated 1,407,589 CU from component measurements against a later pool. I used [V2-PIN-5](V2-PIN-5.md) throughout. Its most expensive signed withdrawal consumed 1,274,148 CU. I used the higher analytical estimate of 1,280,171 CU as the starting point for every row, without deducting the payout cost that a transfer avoids.

All CU totals below are estimates for verification and settlement together. Bytes are calculated for fixed capacities, excluding the 848-byte candidate afterstate. The time in the parents column is a Chromium measurement of the internal hashes of all three trees. The last column estimates the whole proof on one browser thread.

| Inputs and operation | Fibres, queries | Tree | CU estimate (low to high) | Bytes | Parents (s) | Proof (s) |
|---|---|---|---:|---:|---:|---:|
| Shared parent, transfer | 2²¹, 21 | Binary | 1,295,809 (1,290,609 to 1,304,609) | 65,372 | 2.09 | 7 to 9 |
| Shared parent, transfer | 2²¹, 21 | Mixed | 1,239,477 (1,234,277 to 1,248,277) | 99,516 | 1.48 | 7 to 9 |
| Independent paths, merge | 2²², 21 | Binary | 1,403,009 (1,392,546 to 1,419,153) | 70,573 | 4.03 | 14 to 17 |
| Independent paths, transfer | 2²², 21 | Binary | 1,406,664 (1,396,201 to 1,422,808) | 70,573 | 4.03 | 14 to 17 |
| Independent paths, transfer | 2²², 21 | Mixed | 1,343,341 (1,332,878 to 1,359,485) | 110,765 | 2.67 | 14 to 17 |
| Independent paths, transfer | 2²⁴, 18 | Binary | 1,359,977 (1,345,014 to 1,380,621) | 66,769 | 15.83 | 50 to 61 |
| Independent paths, transfer | 2²⁴, 18 | Mixed | 1,301,421 (1,286,458 to 1,322,065) | 103,697 | 11.52 | 50 to 61 |
| Independent paths, transfer | 2²⁵, 17 | Mixed | 1,285,862 (1,269,399 to 1,308,006) | 105,853 | 21.38 | 100 to 122 |

The merge pays no recipient. The wallet commits the sum less the fee to the same owner in slot zero, with occupancy zero for slot one. Removing the recipient sponge and its salt squeeze saves three permutations, leaving 79. Both private paths, both nullifiers and the output append still require the larger trace. The measured saving on selectors and copy checks is 3,655 CU. A merge also requires the remaining value to fit in one note. I would keep the direct transfer, which can distribute the total between two outputs.

### What I measured

I ran three standalone arithmetic programs in signed LiteSVM transactions with a limit of 1,299,999 CU each. Each program runs several independent benchmarks on synthetic data. None accepts a payment instruction or writes a pool account. I subtracted the cost of an empty pair of log calls. The [selector and final message readings](multinote/measured.txt), [parent readings](multinote/parents.txt) and [query readings](multinote/folds.txt) include the empty brackets.

| Component | PIN-5 dimensions | Shared parent | Independent transfer | Merge |
|---|---:|---:|---:|---:|
| Copy links | 138 | 155 | 220 | 214 |
| Active rows | 213 | 235 | 344 | 335 |
| Selector expansion and both copy checks, CU | 124,153 | 124,645 | 162,243 | 158,588 |
| Final message and equality tables, CU | 42,213 | 42,213 | 83,571 | 83,571 |

For a fair comparison I allocated the selector arrays on the heap in all four cases. Earlier versions exceeded the SBF frame limit in the benchmark itself. The final builds retained 34 frame diagnostics in dependencies and none in the benchmark routines. I used the same append index, 12,345, for all schedules. All 20 path levels have one active append link each. The 128-entry equality calculation is a cost probe for a seventh variable.

For the mixed trees I kept the first parent binary. Above the first parent I grouped eight children per hash, inserting one four-child level immediately above the binary level for 21 and 24 bits. Each parent hashes the two bytes `0x52, arity` followed by the child digests in order. Both original trees share the index traversal. The folded indices occupy the bottom quarter of the third tree.

At each level let a be the arity and u the number of occupied children. For v occupied parents the prover sends av − u digests. The maximum v is the lesser of the query count and the number of possible parents in the active subtree. Reversing the bits of consecutive indices attains the maxima simultaneously. I set the unused low bits to ones in the CU tests to exercise odd positions. All measured sibling counts matched the calculation, including 778, 778 and 729 at 17 queries. The three trees then require 377 parent hashes, costing 128,053 CU against 184,392 CU for 1,061 parents at the original dimensions. This maximises the number of parents. Other distributions of siblings can change branch costs.

I measured the first aggregation, line sums with cubic evaluation and six-variable query weight calculation together at 309,306, 272,806 and 261,866 CU for 21, 18 and 17 queries. The 17-query loop processes five triples and a final pair. I charged the seventh variable separately. The central estimate for the recommended case is

    1,280,171 + 38,090 + 41,358 − 56,339 − 47,440 + 15,146 + 20,876 − 6,000 = 1,285,862 CU.

The [calculation](multinote/model.py) retains the earlier study's low, central and high estimates for the following work. The common allowance includes extra semantic checks, statement processing and the second marker, including 2,946 CU for prefunding. The larger trace adds a semantic and a final round, both weight calculations and the selector sum. I allowed a further 0 to 3,000 CU saved per omitted query for leaf hashing, geometry, scanning and packing, with 1,500 as the midpoint. The ranges are sensitivity calculations. They exclude changes in compiler behaviour and any additional cost of the new masking tables or settlement checks beyond those allowances.

In [Chromium 149](multinote/browser.txt) I measured 0.377 ms for the short witness and 0.372 ms for the independent witness, averaging 128 runs including fixture construction and literal link checks. I timed one pass of scalar SHA-256 over all internal nodes of three trees per configuration with synthetic leaf digests. The wallet's SIMD kernels have different throughput. For full proofs I used the [single-thread browser measurements](DOMAIN2.md) of 7.07, 12.40 and 44.99 seconds at 2²¹, 2²² and 2²⁴ fibres. For the doubled trace I budgeted roughly 10 to 35 per cent extra for encoding, sumcheck and rank tests, and doubled the 2²⁴ estimate for 2²⁵. I applied no discount for wider parents.

## Payment relation

I restricted the prototype to two real inputs with one spending key and one asset. The public statement needs a distinct type and two ordered 40-byte nullifiers. Each input opens its commitment under the owner derived from the shared key. The first input supplies the full nullifier state for both domain-separated D1 squeezes. Reuse of that first input would require the pool to accept its spent marker again. The verifier must bind both public nullifiers, both output commitments, the fee and the live append transition to the same transcript.

For independent notes I used 82 Poseidon2 permutations in 2,048 rows. Each input has its own occupied-slot test, pair compression, 20 lane levels and three super-root levels. Both paths end at the public anchor. For nearby notes I assigned the second commitment to blocks 3 and 57, its nullifier to 58 and 59, its pair leaf to 60 and its parent to 61. A ten-limb copy links the output of block 5 to the output of block 61. The remaining 22 levels are shared. Rows 13 and 14 in blocks 0 through 25 hold the direction and ordered children for 26 path steps. This leaves blocks 62 and 63 for values and occupancy. The verifier need not learn either index. A public short-path type reveals proximity, and all two-input types reveal the input count.

Let A and B be input values, R the recipient amount, C the change and F the fee. Range-check all five values and an intermediate D as 30-bit integers, and require

    S = A + B,    S = R + D,    D = C + F.

Each right-hand side is at most 2³¹ − 2, strictly below the M31 modulus. Consequently field equality implies integer equality even when S needs 31 bits. The restriction C + F < 2³⁰ affects completeness. For a merge fix R to zero and require the output owner to equal the authenticated input owner. The host tests include A = B = 1, R = C = 2³⁰ − 1 and F = 3, where a single field equation would accept an excess of exactly one modulus.

The [Rust witness tests](multinote/witness.rs) derive the commitments, both paths, both salts, both nullifiers and the candidate afterstate with PIN-5 helpers. I compared the short and independent constructions on the same notes and exercised two different lanes with zero change. I checked the selected copy links literally and rejected changed path data, an empty second slot, a second key, a wrong sum and a modified link. An in-memory spent set rejects equal markers and replay in either position before inserting anything. The release implementation remains unchanged. Staging a claimed intermediate root would still require authentication against the checkpoint and a proof tying both openings to the nullifiers. I assign no CU saving to staging that value.

## Soundness and privacy budgets

These are exact rational substitutions into the [per-proof calculation](PROOF128.md) and a conditional [privacy budget](MULTIRHO.md), expressed as negative base-two logarithms. The arithmetic uses no grinding. The privacy comparison fixes the public payment data, including both nullifiers and the type.

| Trace rows, fibres, queries | Sampling alone | Per proof | Privacy budget | Ranks for mask, D, helper, trace |
|---|---:|---:|---:|---|
| 1,024, 2²¹, 21 | 133.625 | 133.545 | 130.180 | 91, 319, 209, 119 |
| 2,048, 2²², 21, transfer or merge | 133.618 | 133.532 | 130.147 | 91, 447, 273, 119 |
| 2,048, 2²⁴, 18 | 133.245 | 133.063 | 130.175 | 79, 423, 255, 107 |
| 2,048, 2²⁵, 17 | 133.664 | 133.424 | 130.185 | 75, 415, 249, 103 |

For dimension k and N fibres I used the first integer strictly above 1.1√(4Nk) for the initial agreement threshold, except at 18 queries where I used 1.07√(4Nk). I recomputed all three list sizes and the BCH+25 multiplicities. In the recommended case the initial list has at most 1,336 members and the bad support has 144,179 fibres. The sampling term is the ratio of the binomial coefficients for choosing 17 fibres from that support and from 2²⁵. I included dual copy checks with 28 times the link count as the root allowance, up to 40 batched residuals, degree 27, three out-of-domain draws, both folds, the residual checks and the final rounds. Parent arity changes the hash binding argument separately.

For privacy I used 2²⁰ payments, submissions and public computations each, 2⁹⁶ observer queries, eight attempts and independent uniform 256-bit master seeds in the shared random-oracle model. Keeping the bottom level binary bounds the number of opened leaves and their immediate siblings by 6q. I budgeted at most 15 per cent rejection per attempt, 245 transcript reads for the short trace or 254 for the long trace, 2,048 verifier reads, 8(9N + 500,000) private positions per payment, and 2³² reads per public computation. The model lists the sampling allowances and retains the 200 hidden-field groups and two-secret event charges. The budget assumes zero commitment refusal under B3.

I computed the [matrix ranks](multinote/ranks.py) with optimised Rust elimination over M31 at the PIN-5 specialisations. Restricting the short trace to 134 free rows gave rank 114. Including the unused value-block rows gave 146 columns and rank 119. On the long trace, retaining the old permutation with an extra high bit gave helper ranks 268 for transfer and 272 for merge against 273 required. I exchanged row bits 9 and 10 after the old permutation. The 11 mask polynomials now begin at coefficient indices 192, 224, 256, 288, 448, 480, 512, 544, 960, 992 and 1984, taking the first 14 positions of each successive half-block. The measured ranks then reached every listed dimension, including the [17-query case](multinote/rank17.txt).

## Work for a new pin

I estimate 150 to 230 job-hours for the shared-parent binary design, 330 to 480 for independent binary paths and 310 to 460 for the merge. I would add 35 to 60 for mixed trees and 20 to 40 for changing the query count and domain beyond 2²². The recommended build therefore needs about 385 to 580 job-hours. I used the [two-input estimates](TWOIN.md) as a starting point. Sharing a path preserves the opening dimensions, while a merge still changes the proof relation, conservation and settlement.

Every design needs a separate verifier, prover and pool source pin, new transcript and profile bindings, both ELFs, all three translations, the wallet and relayer formats, and fresh fixtures. The remaining work is to implement the AIR and complete prover, prove degree, packing, extraction, conservation, completeness, statement binding and D1 salt security, certify the new ranks and retry bounds, and connect the adaptive simulator to the compiled prover. Mixed trees also require the authentication and deep-leaf arguments for every arity. A release requires a shared-oracle campaign bound including SHA-256 collisions and concrete Poseidon2 assumptions, together with compiler and runtime correspondence. SHA-256 has a generic birthday scale of 2¹²⁸.

For the integrated measurement I would stage a maximum-capacity proof and exercise rollover with two prefunded markers and the fee-paying SPL path. The pool must reject equal nullifiers, aliased addresses and either existing marker, then record both markers and append once atomically. The implementation needs a release file and line inventory for each copied check, and a signed LiteSVM rejection with unchanged state for each check. The present signed runs measure only arithmetic. See the [PIN-5 obligations](V2-PIN-5.md) for the existing implementation.

## Reproduction

On branch `v2-128-multinote`, run `bash docs/v2-128/pin_check5.sh .` at the repository root. Reconstruct the verifier and pool with [the PIN-5 preparation script](pin5/prepare_v2_pin5.sh) from base `43efee8066`. In a fresh Linux workspace name that source directory `src`, and copy `multinote/`, `twoin/`, `pin5/` and `p11_minor.py` alongside it. Supply the pinned cargo-build-sbf tools on PATH and set CHROME to the offline headless Chromium executable. Run `bash multinote/run.sh`. The [overlay](multinote/overlay.py) checks all eleven source hashes before generating the benchmark. The script uses release builds with at most two jobs and capped scopes with swap disabled. It runs the browser on a local, self-contained test page.

The [witness receipt](multinote/witness.txt) records the generated example and link digests. The [cost table](multinote/model.txt) can be reproduced from the committed readings with `python3 -B docs/v2-128/multinote/model.py`. The [opening tests](multinote/openings.py) exercise dense and dispersed multiproofs on sparse synthetic trees, including modified leaves, changed siblings, truncation and trailing data.
