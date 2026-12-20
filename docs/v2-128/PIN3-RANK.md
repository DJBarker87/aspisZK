# Masking ranks for the proposed PIN-3 layout

I proved in Lean that the trace, helper, front mask and spare D matrices have ranks 119, 209, 91 and 319 at their respective test points. For the 8,246 free base cells in [the proposed layout](FAERIE-V2.md#4-masking-rank-and-privacy-impact), the campaign formula gives a distance bound of approximately $6.209003839650000 \times 10^{-40}$ at $n=k=p=2^{20}$ and $Q=2^{96}$. Its negative base-two logarithm is approximately 130.242761971635. The calculation concerns privacy in the mathematical model.

## Layout and matrices

**Proved in Lean.** I appended the six pairs of endpoints in section 3.3 to the previous 133 links. For each endpoint I set the bit at the row number, then took the bitwise union. In [Layout.lean](lean436/Pin3/generated/Pin3/Layout.lean) I proved equality with the 64 masks of 16 bits each and checked that every endpoint lies within constrained columns. Rows 427, 444, 492 and 1019 become active, so the two helpers together have 422 active and 1,626 inactive coordinates. On row 1019 the first four columns become constrained. The free widths sum to $57\cdot108+6\cdot308+242=8246$ before the balancing row 1023. In coefficient blocks 46 and 50 the old diagonal witnesses selected active rows. I replaced offsets 6 and 7 by 14 and proved the inactive-row condition in all 64 blocks.

**Measured.** I ran the [original elimination](zk128.py) on the new layout with Rust 1.94.1, optimisation and overflow checks. Each SHA-256 covers two dimensions followed by row-major entries, all unsigned 32-bit little-endian words. The ranks, pivot products and digest prefixes agree with section 4.

| Matrix | Shape | Rank | Pivot product modulo $2^{31}-1$ | SHA-256 |
|---|---:|---:|---:|---|
| Trace | 119 × 220 | 119 | 991342565 | `baa7f6e6565b5dd7f2055c31d5325236aed1948a2927c669ca0defa4f8ea782e` |
| Helper | 254 × 813 | 209 | 573738708 | `adc41f6f56d38612db2adb5175e95b5d852cd4b3f7155f28e06adfe7555509ac` |
| Spare D | 416 × 744 | 319 | 1778379911 | `37b447f9ad35fe5dad5936bbe37cd1d9b352712c65b41b4fad32556914ef02ef` |

For the [Lean certificates](lean436/Pin3/generated/Priv/P11) I followed [the pass 11 generator](p11_minor.py). The fixed nodes are $101+i$ for $0\le i<21$. For the trace I assigned base coordinate $j$ the value $17+j^2$ and cleared the circle denominators before projecting onto the quintic basis. For the other tests I chose $t=(7,8,9)$, $x_i=17+i^2$ and $\kappa=43$. I retained the divisions by 4 and 16 in the final dual contractions. The helper fold parameters are 23 and 31, while the D parameters have coordinate pairs $(23,11)$ and $(31,13)$. These choices explain why the last four [matrix digests](lean436/Pin3/matrices.txt) differ from the three measurements above.

**Proved in Lean.** For each selected square matrix I verified a right inverse in bands of at most eight rows. In radix $2^{72}$ the middle product digit equals the dot product because $319\cdot2^{62}<2^{72}$. I proved the [entry identities](lean436/Pin3/generated/Priv/P12/Certificates.lean) for all 167,884 entries. The helper fold parameters have zero imaginary part, so I proved [vanishing of the entire imaginary component](lean436/Pin3/High.lean) by induction on powers and sums.

The two fold tests have different parameters. To bound the rank of D at its own point, I proved [an upper bound from the front mask alone](lean436/Pin3/Upper.lean). The front 91-minor gives 92 independent imaginary observations after adjoining the selected columns. I embedded the full D image together with 92 extra field coordinates into 203 quadratic-extension coordinates and six base coordinates over the quintic field. The resulting dimension bound is $2\cdot203+6-92=320$. Omitting the selected columns removes at least one dimension because the terminal mask evaluation vanishes on the spare columns. The certified 319-minor therefore gives equality.

## Failure probability and campaign formula

**Proved in Lean.** In [Ranks.lean](lean436/Pin3/Ranks.lean) I proved that whenever all four minors survive at the fixed nodes for a given choice of the other challenges, the four ranks hold away from the zeros of a nonzero polynomial in the 21 line nodes. The degree is at most $(119+209+91+319)255=188190$. The polynomial can depend on the other challenges. For sampling without replacement the line contribution is at most $188190/(2^{21}-20)$.

With $b=2^{31}-1$, $U=2^{256}$, $a=\lceil U/b^5\rceil/U$ and $c=a/(1-ba)$, I instantiated the [four-minor bound](lean436/Priv/P12/Fibre.lean) for failure of the strict check in one independent attempt.

$$C=\frac{188190}{2^{21}-20}+\frac{15870}{b}(ab^5)^{10}(cb^5)^3+(8192+54176+99566)c+2a+3(ba)^{16}+3c+2^{-679}<\frac{897443}{10^7}.$$

The probability of no publication in eight independent attempts under this check is less than $4208/10^{12}$.

Here $n$ counts honest payments, $Q$ counts external oracle queries, $k$ counts submissions and $p$ counts requested proofs. I parameterised the [campaign formula](lean436/Priv/P14/Measure.lean) by the number of free cells. For $s$ cells, the eight-attempt hash allowance is $8(9\cdot2^{21}-3+2(21345+s+3072)+245+64)$ and the base sampling term is $8(21345+s)/2^{496}$. At $s=8246$ the allowance is 151,520,000. In [Campaign.lean](lean436/Pin3/generated/Pin3/Campaign.lean) I proved agreement of `privacyBoundOfFree` with the specialised formula for all four budgets. At the stated budgets I proved the [exact expression](lean436/Pin3/generated/Pin3/Campaign.lean#L240) in the geometric sum $\sum_{i=0}^7 C^i$ and the enclosure

$$620900/10^{45}<D<620901/10^{45}<2^{-130}.$$

**Calculated and estimated.** I evaluated the formula independently with [rational arithmetic](lean436/Pin3/campaign.py) and compared the result with the exact expression in Lean. The [reduced fraction](lean436/Pin3/calculation.txt) has SHA-256 `9c08a45f5ad48fec5534ad40c6c75afbe2b0fd07e68cf3d9a5aefcf7a0ebd201` over the ASCII numerator, slash and denominator without a newline. The decimal estimates are $C\approx0.08974423064408026$ and $-\log_2 D\approx130.24276197163455326$.

## Reproduction and measured resources

I started with an empty project object directory on BUILD_HOST and compiled each source separately with `lake env lean -j1 -M7000 -DElab.async=false`. Each process ran in a separate systemd scope with 6 GiB high, 8 GiB maximum and zero swap allowance. I retained successful imports between focused checks. The [205 receipts](lean436/Pin3/runs.tsv) record the final successful invocation for each source at revision `a04ed5b6c31e2697934350629157828e04117c5e`. The sum of wall times was 1,019.16 seconds. Independent targets ran concurrently, so the sum exceeds elapsed time. All exits and swap counts were zero. The [712 axiom reports](lean436/Pin3/axioms.tsv) contain only `propext`, `Classical.choice` and `Quot.sound`, or no axioms.

| Target | Wall seconds | Peak RSS in KiB |
|---|---:|---:|
| Priv/P11/Trace | 9.05 | 3,694,876 |
| Priv/P11/Helper | 38.48 | 3,885,344 |
| Priv/P11/Mask | 5.74 | 3,653,536 |
| Priv/P11/D | 134.87 | 4,215,296 |
| Priv/P12/Basis | 69.96 | 4,642,376 |
| Priv/P12/Low | 75.29 | 4,685,920 |
| Priv/P12/High | 1.56 | 3,667,432 |
| Priv/P12/Direct | 83.53 | 5,772,428 |
| Pin3/Layout | 2.40 | 3,640,548 |
| Pin3/Upper | 3.61 | 3,655,848 |
| Pin3/Ranks | 1.52 | 3,685,368 |
| Pin3/Campaign | 4.12 | 3,692,016 |

I verified the [source manifest](lean436/Pin3/sources.sha256) against a fresh generation from the committed tree. Its SHA-256 is `3b6a603a48c11a59e2427b6e12d477f8e402ae1dce4ecf97b9a8096298a6d702`. I used Lean 4.36.0-rc2 at `b35cb10c`, Mathlib at `9d581dff` and the dependency cache for Aeneas at `0d21a9ec`.

From the repository root, set `WORK` to an unused absolute directory outside the repository, `LEAN_BIN_DIR` to the Lean bin directory and `AENEAS_LEAN` to the cached Lean project. Allow 24 GiB for up to three simultaneous scopes.

```sh
set -eu
bash docs/v2-128/pin_check2.sh .
bash docs/v2-128/pin_check.sh .
export LEAN_BIN_DIR AENEAS_LEAN RUSTUP_TOOLCHAIN=1.94.1
p="$PWD/docs/v2-128/lean436/Pin3"
rev=$(git rev-parse HEAD)
scope() { systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 "$@"; }
scope python3 -B "$p/generate.py" "$WORK"
scope python3 -B "$p/generate.py" "$WORK" --check
scope python3 -B "$p/campaign.py" --fraction
cd "$WORK"
cmp sources.sha256 "$p/sources.sha256"
python3 -B "$p/build.py" "$p/../Priv/check_priv.sh"
python3 -B "$p/receipts.py" "$rev"
```

## Scope

Target not yet established. I proved ranks and publication bounds for the masking model and evaluated the campaign formula. Applying the campaign inequality to PIN-3 still requires the new payment relation, a non-vacuous witness construction and the adaptive experiment for the changed prover. The link calculation covers endpoint support, excluding the salt equations and sentinel residuals. The overall objective also requires the implementation refinements, shared-oracle and binding arguments, fresh wallet entropy and a measurement of verification and pool settlement in one transaction within 1,300,000 CU after staging. The PIN-2 verifier and pool remain the artefacts of record.
