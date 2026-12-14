# Wider parents and extractor retries

The eight-way schedule reduced the additional cost of a wider parent digest. The 25-query projection leaves too little room to assume that the full verifier will fit. No alternative tree passed a strict transaction test here. The [strict binary baselines](QUERY-SWEEP.md) still authenticate each proof.

## Paired parent measurements

Each diagnostic transaction ran the existing optimized eight-limb Horner probe plus one supplemental traversal. The control repeated the existing binary authentication. The alternative traversed the same sorted positions, assembled parent inputs from synthetic siblings drawn from the existing proof bytes, and propagated computed digests. It extended the fixture leaves with zeros. A 36- or 40-byte parent uses two SHA-256 calls with distinct prefixes, keeping 4 or 8 bytes from the second output. The alternate root is consumed by a compiler barrier. It is never accepted as a commitment.

For each matched proof, subtract the diagnostic control CU from the alternative diagnostic CU and add the difference to the original strict fast8 CU. The table reports the largest projection across eight fixtures per row. All diagnostic runs used a 2M cap. Code layout, extra copies and the existing control's root and padding checks affect the difference. No wider leaf hash, root binding, parser, transcript, upload, or additional account handling is priced. The size column changes sibling slots only.

|Queries|Children|Bytes per digest|Paired CU difference range|Projected peak CU|Proof bytes with old framing|
|---:|---:|---:|---:|---:|---:|
|25|4|32|−53,971 to −51,359|1,336,292|80,007|
|25|4|40|52,328 to 57,604|1,445,632|92,199|
|25|8|32|−84,679 to −82,132|1,305,896|105,415|
|25|8|36|5,439 to 10,060|1,398,088|114,687|
|25|8|40|15,639 to 20,612|1,408,640|123,959|
|24|8|36|5,635 to 9,325|1,374,818|110,939|
|24|8|40|15,451 to 19,429|1,384,922|119,887|

The first pass counted parent groups at each level and timed contiguous hash inputs without assembly. Among 40-byte parents, the peak extra CU over the original fast8 transaction was 372,985 for binary, 226,442 for four, 200,534 for eight and 218,614 for sixteen. This motivated the traversal comparison. A new digest construction needs its own security analysis. No generic assumption about two SHA-256 calls is used to claim a security level.

## Extractor bank

The 2^-126 allowance in AspisNumeric.lean comes through GSConcreteByteDecoderBank.failure_small and GSRejectingSamplerDecoderBank.failure_small. The latter adds sampler rejection bounded by 2^-467 to a decoder bound below 2^-127 and rounds up. The underlying GSFixedInputDecoderFamily.abort_le gives the coefficient directly. For initial and final degree limits a and b and t trials, the corresponding screening calculation is

    pairs = (1025a + 256b)t
    bank <= (29*1025a + 5*256b)/2^t + 16*pairs/2^496

The sampler term follows M31PairedSamplerRejectBound.actualPairTape_abort_mass_le_union. The shared tape count follows GSDecoderTapeReindex. For the existing 112/112 and 149 trials, the exact expression gives 127.27 bits. Tightening rounding alone is insufficient.

The larger-domain numbers below assume analogous bounds with the new degree limits. The current Lean decoder has fixed input sizes and degree limits. This is a sensitivity calculation. Trials are for off-chain extraction and are separate from prover fixture retries and on-chain CU.

|Queries|Multiplicity|a/b|Trials|Sampled pairs|Bank bits|Bank plus two query terms as fraction of 2^-128|
|---:|---:|---:|---:|---:|---:|---:|
|25|3|158/159|149|30,195,446|126.78|246.40%|
|25|3|158/159|156|31,614,024|133.78|14.57%|
|24|6|294/295|156|58,791,720|132.88|86.82%|

The 25-query option has a smaller hypothetical extractor and more probability budget. The 24-query case needs higher multiplicity for this comparison, and still needs enlarged list and factor proofs. Both omit other security terms. The next integration check should measure the full widened wire and leaf handling under the strict limit and revisit semantic hashing separately.

## Receipts

[25 queries](trees.csv) and [24 queries](trees24.csv) include 128 measurements across 16 probe and query-count combinations. Each row records diagnostic CU, proof and verifier hashes, baseline and matched differences. The validator checks successful replay rejection without state changes, matched proofs, and Pool hashes. The diagnostic probes retained all 34 baseline frame diagnostics. No release replay or deployment was performed.

Use the same isolated host setup as the query sweep. In each scratch tree save the query-specific optimized one_tx.rs as tree.orig before instrumentation. With QUERIES exported to the matching count, run the following under the same resource caps.

- At 25 run bash fanout.sh bin32 bin40 four40 eight40 sixteen40 four32 eight32, then PROBE=traversal bash fanout.sh ref32 tree840 tree832 tree440 tree432 tree836. The two scopes took 34.35 and 29.58 seconds with peak RSS 216,172 and 216,488 KiB.
- At 24 run PROBE=traversal bash fanout.sh ref32 tree836 tree840. This took 14.81 seconds with peak RSS 216,796 KiB. All three scopes reported zero swaps.
- Use python3 tree_results.py . for 25 or python3 tree_results.py . 24 ref32 tree836 tree840 for 24. Run slots.py and bank.py separately for the size and probability calculations.

Target not yet established.
