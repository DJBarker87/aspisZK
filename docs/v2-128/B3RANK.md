# Masking and copy checks for B3

I proved the four masking ranks in Lean for the 213 active rows of the B3 candidate. I also derived the enabled copy equalities from the two LogUp lanes outside the copy exception in the payment model. With these results the [adaptive privacy comparison](B3MODEL.md#adaptive-payments-and-privacy) gives a bound D on statistical distance at 2²⁰ requests and 2⁹⁶ external reads. I proved that −log₂ D rounds to 130.24 under the assumptions below.

## The four matrices

Write M for the field of order 2³¹−1, F for its degree five extension and G for the quadratic extension of F. I used the coefficient order of the AIR. If j has five base four digits, numbered from the least significant, I take digits 3, 4, 2, 0, 1 in that order to obtain the row number, again starting with the least significant digit. I proved that the support of all 276 endpoints in the B3 payment table equals the active row mask. Both endpoints of each link avoid the free cells. There are 811 inactive rows, including the balancing position 1023.

For each coefficient the first 92 weights consist of the inactive indicator, seven opening weights and 84 leaf weights. The seven come from the three trace evaluations, the terminal mask and three circle points. At each of 21 line nodes the four leaf weights separate the four residue classes of j modulo four. I use 162 more weights in G for the two folds, comprising 64 block values, 84 leaf values and 14 coefficients from the two dual contractions.

| Matrix | Field | Rows × columns | Rank at the test point | Entries of the inverse |
|---|---|---:|---:|---:|
| Mask | F | 92 × 744 | 91 | 8,281 |
| D | F | 416 × 744 | 319 | 101,761 |
| Helper | G | 254 × 811 | 209 | 43,681 |
| Trace | M | 119 × 220 | 119 | 14,161 |

I reserve the first 14 positions of each coefficient block numbered 4 to 19 and 60 to 63 for the ten round polynomials. Mask uses the first 92 weights on the remaining 744 positions, where the terminal mask weight vanishes. For D I append both F coordinates of each fold weight. Including the 280 reserved columns raises the D rank to 320. For Helper I take all 254 weights on the inactive positions. For Trace I take the five coordinates of each of the seven opening weights and the 84 leaf weights. I restrict to the 220 positions free in every base column apart from the balancing position. For each inactive position I subtract the column at 1023.

I used nodes 101 through 121. For Mask and Helper I took circle parameters 7, 8, 9, trace coordinates 17 + j² for 0 ≤ j < 10, combination parameter 43 and fold challenges 23 and 31. For D the fold challenges have coordinates (23, 11) and (31, 13). For Trace I used 17 + j² for the 65 base coordinates of the thirteen extension elements.

I checked a square minor of each stated order against the [pinned inverse data](v2-pin5-evidence/v2_pin5_rank_right_inverse_certificate.json). I proved the entry formula for each minor, including the vanishing second coordinate in Helper. For the [product checks](b3rank/Product.lean) I packed a row and a reversed column in base 2⁷². Every convolution coefficient is less than 319 × 2⁶², so there is no carry into the central digit. Reducing that digit in M gives the inner product. I joined checks of at most eight rows at a time to obtain all 167,884 entries of the four identity matrices. For Trace I first cleared denominators by a row transformation T. From (TA)R = I I derived A(RT) = I for the original minor. The [four identities](b3rank/Products.lean) concern the symbolic minors at their respective test points.

## From the copy lanes to the spend witness

Each of the 138 links has a distinct constant tag. The source and destination have the same tag and up to 24 further coefficients. At each of the twenty append levels at least one of the two alternatives is disabled, leaving at most 118 enabled links. For an enabled source that differs from its destination, the product of its differences with every enabled destination is nonzero and has degree at most 2,832.

Away from the roots of that product, the source value has no matching destination. Its multiplicity is positive and smaller than the field characteristic. The signed sum of reciprocals therefore has a pole there. After collecting repeated values the numerator has degree at most 235. I included all 276 endpoint factors and a factor for empty slots in the denominator guard. Multiplying the numerator by this guard gives degree at most 512.

I checked the two source and two destination slots per row against the B3 schedule. On active rows the residuals in lanes 31 and 32 give the two signed reciprocal sums away from poles. For each helper, subtracting the inactive sum from the total gives its active sum. I proved the degree bound of 27 for the terminal summand and its Boolean sum identity, including the four helper terms. In the honest direction the enabled equalities imply cancellation for each helper away from poles.

In the converse direction I assume a listed codeword agreeing with the witness, the specified copy message and vanishing row and sum equations. A broken link would then require both challenge pairs to conceal it. Outside that copy exception I derived the [indexed B3 relation](b3rank/Rows.lean) and used it for every payment in the menu. The probability of the copy exception belongs to recovery.

## Privacy of the campaign

The ranks above witness nonzero minors as polynomials. For surviving challenges I obtained a nonzero polynomial of degree at most 188,190 in the line nodes. Including the other challenge and sampling losses, the chance of passing the guard on a fresh uniform draw is greater than 0.9102557. The probability of no publication in the eight-attempt model is less than 4,208 / 10¹².

I assume a fresh uniform draw conditional on reaching each attempt. Reaching the next attempt requires a miss, so if c bounds the miss probability, the chance of reaching attempt i, starting at zero, is at most cⁱ. In the [publication calculation](b3rank/Reach.lean) I charge the fixed exceptional mass separately and at most 491r / 2²⁵⁶ per reached attempt for r external reads. This gives the sum of the first eight powers of c in the [D1 calculation](PRIVD1.md#exact-campaign-bound).

On a passing draw I proved that [translating the 270 positive-degree coefficients](b3rank/Masking.lean) preserves the joint law with all 600 openings and both vectors of 811 inactive helper entries. For each translation I constructed a compensating change of the balanced randomness that fixes these observations. Addition of that change permutes the uniform sample space. I used this equality for sequences of such translations on matched tapes.

The [privacy theorem](b3rank/Privacy.lean) uses the original key law and includes the chronological D1 salt history. I assume checked rows with the specified key and salt for each key vector, the two injective tape matchings, agreement after resampling, and a sequence of the stated changes on good tapes. I also assume the sampler, seed, path and local publication estimates. I derived the aggregate publication bound and equality on the matched tapes. The B3 sentinel refusal term is zero in this model.

Each of the two extra inactive rows adds four base draws. I used 21,353 + 8,246 = 29,599 draws and 151,520,128 internal calls per payment. I used only the matrix certificates from the candidate calculation, whose fixed draw count was 21,345. With both extra query allowances zero, I obtained D ≈ 6.20900383965 × 10⁻⁴⁰ by exact rational arithmetic followed by decimal rounding. From the Lean enclosure between 620900 / 10⁴⁵ and 620901 / 10⁴⁵ I proved [130.235 < −log₂ D < 130.245](b3rank/Bits.lean) by comparing integer powers. Setting both extra allowances to 2²⁰ gives the same rounded exponent.

Target not yet established. Applying this result to the running prover requires the trace construction for every key and a coupling of its sampler, retries and shared oracle. The [remaining security obligations](B3MODEL.md#one-recovery-tape-for-the-campaign) include batch recovery, the append and pool history, concrete permutation and hash bounds, and correspondence with the compiled programs. Verification and pool settlement must fit in one transaction within 1,300,000 CU after staging, without grinding.

## Where this comes from

On branch `v2-128-b3rank` at `ea47a834bbb`, I used Lean 4.36.0-rc2 with the [PIN-4 baseline](V2-PIN-4.md) and the B3 candidate. Both pin checks passed, 35/35 and 38/38 respectively. The [152 single-file checks](b3rank/checks.tsv) exited with status zero, with 1,026.77 seconds summed wall time, 5,779,964 KiB peak RSS and zero swaps. I recorded 280 deprecation and tactic warnings. The [527 axiom reports](b3rank/axioms.tsv) used only propext, Classical.choice and Quot.sound or no axioms. The [receipt summary](b3rank/results.txt) includes the SHA-256 digests of the source manifest and both tables.

For a replay, run the two pin checks from the repository root with `bash docs/v2-128/pin_check4.sh .` followed by `bash docs/v2-128/pin_check5.sh .`. Use a fresh Linux build directory with the pinned Lake environment, the checked [B3 model](b3model/checks.tsv) and its dependencies on LEAN_PATH, and the local lib directory first. Copy docs/v2-128 to tools in that directory. The [generator](b3rank/stage.py) checks the original template hashes and specialises the matrices and guard in a separate namespace. The historical Pin3 module names refer here to the regenerated B3 definitions. The following commands reproduce the checks with capacity for an 8 GiB scope. The single-file wrapper imposes the same limits on each Lean job.

```sh
set -euo pipefail
run_capped() {
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 "$@"
}
b=tools/b3rank
run_capped rustc +1.94.1 --edition=2021 -O -C overflow-checks=yes tools/p11_inverse.rs -o inverse
for mode in "" "--check"; do
  run_capped python3 -B "$b/certs.py" inverse src/Rank5/Priv/P11 $mode
  run_capped python3 -B "$b/stage.py" src $mode
  run_capped python3 -B "$b/logup.py" src $mode
done
head -7 rank.sha256 > product.sha256
python3 -B "$b/check.py" product.sha256
head -8 rank.sha256 > mask.sha256
python3 -B "$b/check.py" mask.sha256
python3 -B "$b/check.py" rank.sha256
python3 -B "$b/check.py" copy.sha256
cat rank.sha256 copy.sha256 > all.sha256
for key in Rows Reach Masking Products Privacy Bits; do
  cp "$b/$key.lean" src/Rank5/
  sha256sum "src/Rank5/$key.lean" >> all.sha256
done
python3 -B "$b/check.py" all.sha256
python3 -B "$b/receipts.py" "$SOURCE_REVISION"
```

Use the full source revision in [results.txt](b3rank/results.txt). For the exact fractions run `python3 -B b3model/grid.py --check` from docs/v2-128. I hashed each reduced decimal numerator and denominator separated by a slash without a newline.

| Extra allowances | SHA-256 |
|---|---|
| Both zero | `fd4219a0445b9e97af2afac1d799c432234d7882fdc0c7a5297cd2a49e774d6c` |
| Both 2²⁰ | `2565c0d7beb70a5c69733cefd507388011a7a61fe8c5abe076eece83c4486c55` |
