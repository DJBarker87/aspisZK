# Explicit occupancy in the B3 payment model

I proved that a validated public payment with a valid B3 trace has a spend witness. A withdrawal can spend the entire input and leave an occupied change note of value zero. The wallet accepts every key vector, so I average the privacy comparison over the original key distribution. At 2²⁰ requests and 2⁹⁶ external oracle reads, the model bound on statistical distance is approximately `2^(-130.24)`, subject to the tape assumptions below.

This work concerns the B3 proposal for PIN-5 on the [PIN-4 baseline](V2-PIN-4.md). I kept the D1 salt derivation, the Rust overlays and the pinned translations unchanged.

## From the trace to the pair

For commitments L and R and a bit o indicating whether the second slot is occupied, I use the first ten outputs of the permutation on (L, R, 0, 0, o, 0x41531006). The next 23 levels use the ordinary node domain 0x41531005. For a transfer the output pair holds recipient and change, with o = 1. For a withdrawal the first slot holds change, the second holds ten zero limbs and o = 0. An unused pair position has digest zero.

In the [generated payment equations](b3model/stage.py), input block 4 takes o from row 64, column 22. The selected slot b comes from row 913, column 0. Two links copy these cells to columns 0 and 1 of row 1017, where the residuals are o(o−1) and b(1−o). Each has degree two in the cells. Rows 1018 and 1019 have no occupancy or sentinel tests. I checked the packing, the two constraints, the value equations, the key and salt openings, the 24 path steps and the output of block 33. The extracted balance holds over the natural numbers. Both output salts come from the final nullifier state with the D1 role words.

I generated 138 tagged links from the candidate schedule, using the twelve windows including (2,1). The 276 endpoints occupy 213 rows. In the [row proof](b3model/Paths.lean) I proved equivalence between the 138 individually indexed polynomial equalities and their conjunction in the fixed-width Lean relation. The conjunction suffices for extraction from valid rows. An implementation proof still has to connect the verifier's random copy check to these equations.

### Witnessed children

I use the [witness restriction in PROOF128](PROOF128.md#poseidon2-assumptions-and-generic-bounds) for both [pair games](b3model/Pair.lean). Each answer includes a slot, the owner digest, a 30-bit value, the asset and salt. Recomputing the note commitment must yield the selected child, and selecting the second child requires occupancy. The sibling may be arbitrary.

* In `PairLeafCR` the two ordered triples differ and have equal digests. Each side supplies its own computed child.
* In `PairLeafZeroPreimage` one such witnessed triple has digest zero.

Checking a supplied child costs two note permutations and one pair permutation. I charge six evaluations for the collision and three for the zero target. The reference scales for p = 2³¹−1 are p⁵ ≈ 2¹⁵⁵ for collisions and p¹⁰ ≈ 2³¹⁰ for a fixed target. These are generic scales. In the joint node game of PROOF128 the assumed ceiling is min(1, (4C+4t)p¹⁴/(p²⁴−t)), with C = t(t−1)/2 and t < p¹⁰ including answer checks. This quadratic ceiling alone does not establish a linear fixed-target bound. I keep separate campaign curves for the fixed permutation and make no assumption about triples of arbitrary digests without openings.

I proved the comparison at a common anchor and position. A first disagreement above the pair gives a node collision with computed paths on both sides. Otherwise, at an unused position the extracted child witnesses the zero target. At a used position different triples give the witnessed collision. Equal triples identify the selected commitment and its occupancy. Deposits supply a computed first child, and accepted outputs supply the change child even when its value is zero. Relating the historical paths to the actual pool remains a separate obligation.

## Adaptive payments and privacy

The [adaptive reduction](b3model/Adaptive.lean) allows a client to interleave hash calls and payments. The client may retain replies, errors, recipient deliveries and proof bytes. I compare the joint laws of the keys, query trace, requested indices and client output. I also proved the comparison with the chronological salt history attached. On the real side I read the salts from witnesses. On the simulated side I evaluate the recursive D1 paths. The simulator receives the public payment family and compiled client. The claim concerns the information added to the public payments and agreed disclosures.

For every key vector x, GoodKey(x) is true. Consequently δ = Pr[¬GoodKey] = 0 under any key law. The [privacy theorem](b3model/Coupling.lean) has no conditioning or refusal term. I assume finite uniform random tapes with two injective matchings outside exceptional sets. The first matches the sampler to fresh draws. The second matches those draws to a public simulation. I require equality of the resulting client laws on matched tapes and bounds on the exceptional sets for sampling, seed queries, publication and tree paths. I extended each injection to a permutation, charged the exceptional mass, then averaged over the original keys. These are model hypotheses. To apply them to the running B3 prover one needs its sampler, masking and rank arguments, retry law and shared-oracle coupling.

The 811 inactive rows give 2,643 field samples. The free base count remains 8,246. The other base draws increase from 21,345 to 21,353, giving 29,599 draws and 151,520,128 internal calls per payment. I passed 8,246 + 8 to the earlier formula because its fixed term is 21,345. With both extra allowances zero I proved in Lean that the privacy bound D at the stated budget satisfies

    620900 / 10⁴⁵ < D < 620901 / 10⁴⁵ < 2⁻¹³⁰.

The rounded value of −log₂ D is 130.242761972. The two extra allowances of 2²⁰ each used in the [candidate calculation](REFEREE-PIN5.md) change the exact fraction, with the same rounded value.

### One request for every key

I constructed a [single withdrawal](b3model/Example.lean) for every ten-word key, with a deposit of 10, payout of 10, fee zero and change zero. I proved validity of the resulting [ledger](b3model/Model.lean), including the zero-value note with its computed commitment. The [unconditional instance](b3model/Instance.lean) has one uniform account, one request, one exact public replay and no external reads. I proved the adaptive and privacy conclusions for every distribution of the prover reply. The client discards that reply and retains the request. Its observed distribution is therefore identical under simulation. The offer rule recognises the public replay and the inventory is taken before settlement. I proved the post-payment ledger separately. This instance establishes non-vacuity at the spend-relation level. It does not generate a trace or verify proof bytes.

## One recovery tape for the campaign

In the [combined model](b3model/Model.lean) I require an honest trace menu for all keys. For a replay I proved that equal public bytes of validated payments allow reuse of the requested rows after normalisation. For fresh accepted offers I require [batch recovery](b3model/Recovery.lean) of valid rows. I also require the joint trace and request projection, a bound on failed recovery tapes, a caller log, uniform independent keys, registration of protected notes and the routed key and collision hypotheses. From distinct deposit positions, authenticated prior entries, accepted slots and distinct nullifier markers I derived [ledger validity](b3model/Pool.lean).

I proved a [joint settlement bound](b3model/Settlement.lean) for one tape explaining all accepted offers, the ledger and the authorised uses of registered notes. The ledger test includes distinct salts by origin, a reported pair of different notes with equal nullifiers, and repeated consumption of any input commitment, including prior spends. Distinct nullifiers imply distinct key and salt inputs in the last case. Matching commitments then give two openings. Conflicting instructions for one origin incur a separate term if the test compares an offer against every instruction.

I used the work allowances from [D1CAMPAIGN](D1CAMPAIGN.md) and [FRONT](FRONT.md) as hypotheses for B3. With n = h = m = 2²⁰, k = 2⁴⁰ offers and Q = 2⁹⁶ caller units, the auxiliary allowances are 68,172,885,524,480 and 68,172,904,398,848 respectively. For FRONT at k = 2²⁰ the allowance is 3,248,488,448. These are model counts, measured in primitive calls. At the larger offer budget the inherited extractor ceiling is 468,396,896,893,198,269,258,311,244,185,600 operations.

Put t = Q+u for auxiliary allowance u and s = Q+1124n. Recovery costs A = D(n,Q) plus the coupling, algebra, birthday and marked-query terms at s. The key term is K = (2(h+5m)t+1+kh)/p⁶. Write N for the nullifier curve at t+4, S for the salt curve at t+6 and B for the opening curve at t+6. The routed sum is A+K+N+S+B. For the joint test I obtained min(1, A+K+2N+S+2B), charging recovery once. The second nullifier and opening terms require bounds for the report and the settlement scan.

The following [rational estimates](b3model/grid.csv) agree to the displayed precision under both allowances at k = 2⁴⁰. The last column divides the probability bound ε by Q before taking the negative logarithm.

| Assumed opening bound B | −log₂ ε | −log₂(ε/Q) |
|---|---:|---:|
| S | 37.601649602 | 133.601649602 |
| ((t+6)/2¹²⁸)² | 37.601649570 | 133.601649570 |
| (t+6)/2¹²⁸ | 30.985220710 | 126.985220710 |

I [proved the arithmetic](b3model/Figures.lean) for B = S under both allowances and for the quadratic choice under FRONT. The respective ceilings are 0.659000014 × 2⁻³⁷ and 0.659000050 × 2⁻³⁷. In both cases (ε/Q)⁵ < 2⁻⁶⁶⁸. Work normalisation at one budget does not establish overall security.

Target not yet established. In addition to the running-prover and recovery obligations above, the remaining work includes fixed-permutation bounds for the witnessed games and routed searches, B3 execution and work receipts for the reductions, the SHA-256 birthday limit, and an implementation proof and measurement of verification plus pool settlement in one transaction within 1,300,000 CU after staging, without grinding.

## Where this comes from

On branch `v2-128-b3model` at source revision `086343252b5`, I checked 26 individual files with Lean 4.36.0-rc2. The [compile receipts](b3model/checks.tsv) record 74.01 seconds summed across successful checks, peak RSS 4,772,064 KiB, zero swaps and exit status zero throughout. Of the [79 axiom reports](b3model/axioms.tsv), one used no axioms and 78 used only propext, Classical.choice and Quot.sound. Four generated files had deprecation or tactic-style warnings. I kept the copy predicate opaque during row proofs after a focused elaboration timeout.

From the repository root run `bash docs/v2-128/pin_check4.sh .` (35/35). For a focused replay use a fresh build directory with the D1 and FRONT dependencies on LEAN_PATH and the pinned Lake environment. From `docs/v2-128` the following commands generate the sources and check a chosen module after its predecessors in the receipt order. The wrapper uses a 6 GiB high watermark, 8 GiB maximum and zero swap.

```sh
python3 -B b3model/stage.py "$WORK/src/b3model"
python3 -B b3model/stage.py "$WORK/src/b3model" --check
cp d1sound/one.sh "$WORK/"
(cd "$WORK" && bash one.sh "b3model/$MODULE")
python3 -B b3model/grid.py --check
```

After all focused checks, `python3 -B b3model/receipts.py "$WORK/logs" 086343252b5 --write` records regenerated source hashes, resource measurements and axiom reports. I used SHA-256 of the reduced decimal numerator and denominator separated by a slash with no newline for the privacy fractions. The grid uses hexadecimal integers for its individual ratio hashes.

| Quantity | SHA-256 |
|---|---|
| D with zero extra allowances | `fd4219a0445b9e97af2afac1d799c432234d7882fdc0c7a5297cd2a49e774d6c` |
| D with both extra allowances at 2²⁰ | `2565c0d7beb70a5c69733cefd507388011a7a61fe8c5abe076eece83c4486c55` |
| 81-row grid | `1fdbd6f22467faf158c27f0852853b41752715d5cc6bb2e82b7821f709dafbe0` |
