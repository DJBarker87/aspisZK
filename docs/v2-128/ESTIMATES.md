# Mixed V2 screening results

Superseded as a current-parameter screen: [SECURITY128.md](SECURITY128.md) accounts for the five-coordinate points, active split residual test, OOD fallback exposure and campaign variables; the older partial sums below remain conditional historical calculations.

The [84,423-byte candidate](MIXED.md) still targets honest-verifier zero knowledge. No V2 simulator or end-to-end security bound has been established. These experiments extend the prover checks in scratch only. The verifier and frozen release are unchanged.

## Privacy

The original guards see 22 positions. For 25 positions the trace target rises from 112 to 124 (4q + 24), the padding target from 94 to 106, and the aggregate uses 100 points. The compensated semantic test seeks 1,080 pivots. See [per-attempt results](rank.csv).

* On seed 1 all 16 trace lanes reached 124 in each of eight fixtures. Simply appending twelve rows failed padding and semantic checks in all eight, although aggregate passed. The legacy guards alone controlled publication in this diagnostic.
* Greedy independent row selection passed all eight on the same seed with unchanged proof hashes. We fixed the ten sets in chart.txt from the first SPL transfer before testing seed 2.
* Enforcing both sets of guards, all eight seed 2 cases settled on the first attempt with unchanged replay state. Signed LiteSVM terminal cost ranged from 1,273,907 to 1,296,774 CU under a 1,299,999 cap. These are the same synthetic witness families with fresh seeds. They give no worst-case CU or rejection-rate guarantee.

To reproduce in a scratch copy of the mixed benchmark, save the original prover as prover.orig. Use trace25.sh for trace diagnostics. Run guard25.py then pivot25.py separately, each followed by the signed low-cap harness with QUERIES=25 and separate output directories. Run chart25.sh for the fixed holdout. Use rank_receipts.py on the collected logs and JSON. Linux optimized Rust 1.94.1, 6 GiB high, 8 GiB maximum, swap disabled. Holdout exited 0 in 52.91 s with peak 493900 KiB and zero swaps.

The [mask calculation](MASKS.md) checks the selected coordinates and proves equal counts under uniform free draws. The next proof must connect those draws to the sampler, establish joint translation for every allowed opening pattern and simulate commitments, messages, openings and shared oracle history including conditioning, retries, aborts and visible errors. Rank on fixtures alone supplies none of those distributional guarantees.

For comparison, under the V1 hypotheses of proofs/privacy/certificates/HvzkNoPole_V1PrivacyHeadlines.lean (privacy_one_spend_simulated_np, zero pole allowance), the one-spend distinguishing bound is Q1/2^186 + (Q2+1256)/2^159 + 2^-200 + 56/2^190. Allocating all reads to Q2 gives roughly 2^-95 at 2^64 reads and 2^-31 at 2^128 reads. V2 has no justified numerical privacy estimate until the new transcript, mask distribution and oracle counts are connected to a simulator.

## Soundness sensitivity

Run python3 estimates.py. All exponents below are negative base-two logs of probability terms. They do not measure attack work. For a fixed support of at most 13,516 points, uniform distinct sampling gives C(13516,25)/C(524288,25), exponent 131.972. The support and sampling hypotheses need V2 proofs.

Using the 40-row V1 accounting in proofs/foundations/core/AspisNumeric.lean as a proxy, set a = (2^31-1)^(-d) + 2^-256 and m to the maximum modular atom used in the script. The semantic charge is 1,577,601a. The narrower 303,100-root calculation omits charges and cannot stand in for this sum. With c the sampling term, M = max(217600a,24m,c), the partial screen is 1577601a + c + M + 37m + bank. The illustrative extractor bank uses 156 trials and the constants in estimates.py.

|Semantic extension degree|Semantic sum|Partial screen|
|---|---:|---:|
|4 as tested|103.411|103.224|
|6 hypothetical|165.411|130.779|
|8 hypothetical|227.405|130.779|

Eight-limb Horner timings use zero upper limbs. Widening the actual semantic, rho and final draws could change all costs and constants. The script adds Q M and an illustrative 6(Q+2048)^2 / 2^h collision term for sensitivity only. The 256-bit case is vacuous at Q = 2^128. A wider digest scenario assumes every relevant hash is widened. Eight M31 elements alone have at most 248 bits of range.

V2 list, opening, scan, extractor, implementation and repeated campaign accounting remain open. No grinding credit is included. No release replay ran.

Target not yet established.
