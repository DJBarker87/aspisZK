# Aspis V2. Privacy of the four-group prover

**Target not yet established.** At `n = k = p = 2^20` and `q = 2^96`, the combined bound in the independent-challenge model is approximately `2^(-132.356144)`. We proved the rank argument and the rational inequality in Lean 4.32. With public oracle calls made online, we proved consistency of the cache and a bound for replacing the private derivations. We still need a witness-independent simulation of the resulting public interaction. This distinction matters even for a single payment.

We changed only the experimental prover, with no grinding. Verification and pool settlement remain in one transaction after staging. On the eight fixed payments the largest measured cost was 1,268,450 CU, unchanged.

The [complete Lean statements and axiom reports](lean/P11-statements.txt) give all 360 declaration types, including the implicit arguments. The [per-file receipts](lean/P11-receipts.tsv) identify the source contents and resource use. The two campaign results have different hypotheses.

| Result | Inputs and oracle | Conclusion |
|---|---|---|
| P10 `Campaign.Seeded.many` | Public input, payloads, frames, payment family and trace. Shared private derivations, independent public slots. | Adaptive simulation with loss including `2176a` per payment. |
| P11 [`Seeded.Strict.many`](lean/P11/Campaign.lean) | Same interface and oracle as P10, with the stronger publication test. | Adaptive simulation with the sampling term alone in addition to private oracle cost. |
| P11 [`Seeded.Online.many`](lean/P11/Online.lean) | Public input and arithmetic functions of private expansion and earlier replies. Public and private reads share a history. | Adaptive comparison with fresh private tapes and the same arithmetic, with private oracle cost alone. |
| P11 `Seeded.Online.compose`, `owner` | Also require a simulation of the fresh-tape public interaction to distance at most `n L`. | Combined bound and the requested 128-bit inequality, conditional on that simulation. |

## Publication and the missing term

Write M for the field of order `2^31 − 1`, F for the quintic extension and G for the quadratic extension of F. Let O be the joint map to 600 coordinates over F, including the three inactive sums. At 21 queries its 3,072 columns fall into four groups. The counts in elimination order are 744 spare D entries, 280 selected D entries, 1,634 inactive helper entries and 414 active helper entries. Denote these groups by Sᴅ, D′, Sʜ and Kʜ. In the old order the first group comprised Sᴅ and Sʜ together.

In [the overlay](v2_private_rank.py) the four cumulative ranks are `r₀,…,r₃`. We require
```text
g[27].lo g[28].hi ≠ g[27].hi g[28].lo
r₁ = r₀ + 1
r₃ = r₂.
```
We retain the 27 trace checks. The decision uses the challenge values and query indices, with no access to the witness. For a fixed challenge sequence the decision is the same for every witness. We make no independence claim about challenge sequences obtained by hashing different commitments.

In the reconstructed crate `crates/aspis-r1-cost-probe/src`, the relevant locations are `f5w24_rank.rs:34–36,178–325,500–511` and `f5w24_prover.rs:1852–1860`. The first two rank increments concern D alone. At `r₂` the matrix includes all random columns. At `r₃` it also includes Kʜ. We test increments, so that the values 319 and 320 need not occur on every publication.

* In [`StrictRank.joint`](lean/P11/Rank.lean) we proved the old joint test from the two rank conditions and strict growth on adding D′ to the combined spares. For the concrete map, the terminal functional T vanishes on the spares and takes value one on a selected constant. This gives strict growth.
* In `sectionD` we proved that for any balance map B and any linear terminal T with those properties, in characteristic different from two, there is a linear section from the 270 positive coefficients to balanced random directions. Its openings and its 1,634 helper coordinates vanish, and composing with the positive mask map gives the identity. Indeed, we correct T with the constant, then cancel the remaining observations on Sᴅ.
* In [`fullResponse`](lean/P11/Payment.lean) the helper variation on this section is zero. For every fixed payment computation and every η the rank of the composed response is 270. In particular there is no exceptional set of roots in η. The explicit helper determinant test supplies the basis on every passing draw. In `zeroLoss` we proved `publicationLoss = 0` pointwise, including aborts. Rejecting singular draws can still affect the publication probability.
* In [`stopped`](lean/P11/Stopped.lean) we compared the hashed observation for a valid trace with the public simulator over eight attempts, including the scan error and exhaustion. The hypotheses include the payment statement, geometry, trace, computation family, field enumeration, node map and common encoders. The bound is `samplingCost`. No minor certificate or lower bound on the probability of publication is needed for this comparison.

## Exact campaign calculation

Set `U = 2^256`, `f = (2^31 − 1)^5`, `a = ceil(U/f)/U`, `B = 151520064`. Here p is a campaign count. In [Numerics.lean](lean/P11/Numerics.lean) we proved `Seeded.loss = Strict.loss + 2176a`. The deleted term was `8(2a + 270a)`. The private sampler is unchanged. The exact expressions are
```text
R = q + 1369 k + 2^28 (p + n)
C = (B² + 200 (1 + R)) / U
L = 8 (3/U + 29595/2^496) + 24576 ((U mod f)/U)²
total = min(1, n (C + L))
U mod f = 381116250383543610507298442165971595567872.
```
At the requested counts, `R = 79228162514264900544932872192`. The numerator and denominator of `total`, in order, are
```text
3499601159652849015710241593125531441683754303761522435578997251129342901026961028234086145140259938203
24388660549343689307668728357759111763660922989570087116087163747073216709529418907189891430183531024686147899385989241370687309994439728955392
```
We proved `2^(-133) < total < 2^(-132)`. With k, p and q fixed, we proved monotonicity in n and the strict inequalities at 21,474,836 and 21,474,837 on either side of `2^(-128)`. Thus `total ≤ 2^(-128)` if and only if `n ≤ 21474836`. This is the largest n for this bound. The corresponding P10 integer was 61,504.

The following negative binary logarithms are rounded numerical evaluations. The P10 combined value is 123.908399, the P11 combined value is 132.356144 and the P11 sampling contribution `n L` alone gives 201.156471. [p11_check.py](p11_check.py) recomputes the fractions and both integer crossings.

## Online public calls

In [Slots.lean](lean/P11/Slots.lean) we proved an injective enumeration of exactly the P10 `savedSlot` positions. With `N = 2^21`, there are `8(3(2N−1)+245) = 100665232` reservations. Within each attempt we visit the C1 tree, transcript slots 0–12, C2, slots 13–199, the folded tree and slots 200–244. In each tree larger heap indices precede smaller ones. We count skipped slots as repeat reads of the public input. The payment also reads the public input once before seed derivation. Even counting the unused positions of the private programme, `1 + 100665232 + B = 252185297 ≤ 2^28`.

[Draw.lean](lean/P11/Draw.lean) uses the P10 private batch. Its empty placeholders for payloads and frames never supply a public answer. We proved that each saved slot has no private key and that the fresh emission has the specified private expansion, success flags and salts. [Leaves.lean](lean/P11/Leaves.lean) evaluates the channels, encodes the four values per leaf and sets the unused suffix of the folded tree to zero. [PublicReads.lean](lean/P11/PublicReads.lean) constructs salted leaf inputs, ordered pairs of child digests, transcript headers, roots, field words, stopping counters and retry decisions from the current log. The scan tests completion before reading each word. On completion at word eight it consumes another block when available. Row 35 precedes the rank decision.

[Cache.lean](lean/P11/Cache.lean) and [Paths.lean](lean/P11/Paths.lean) give the following precise guarantee. For any continuation and initial history, execution is equal in law to running the continuation at a later history with an outcome. All previously kept key–answer pairs remain present. For a published outcome every disclosed pair is in the later history with the same value, and all positions outside the successful transcript and selected paths are empty. At height d the one-based ancestor of opening u is `floor((N + location(u))/2^d)`. Each parent key contains both child digests. The folded location is the first component of the line index. We proved preservation through subsequent reads and private resumes.

For any finite external mixture, adaptive strategy, background byte oracle and external budget `r ≤ q + 1369 k + 2^28 p`, we proved `Close actual fresh (n C)`. In both experiments each public read consults the same oracle within the campaign. The cost uses 200 hidden groups even with the public calls. There is no additional factor B on the external query budget.

**Remaining hypothesis.** The arithmetic functions supply the first 32 columns, the next ten, the ten folded columns and the transcript body words. They receive the private expansion and, where applicable, the available transcript prefix. They do not take a supplied `Payload`, `Frames` or `Trial.Family`. Their types alone allow a body word to reveal a private value. We have neither instantiated them with the complete Rust payment computation nor proved that the resulting fresh interaction has a witness-independent simulator within `n L`. We also need correspondence of the log projection to the complete serialised proof, including the multiproof and hints. The independent-challenge theorem cannot discharge this hypothesis by post-processing because the public replies determine subsequent requests.

## Four numerical certificates and the D rank bound

For a challenge point, suppose the helper matrix has rank at least 209 over G and the spare W matrix has rank at least 91 over F. In [Projection](lean/P11/Projection.lean), [Imaginary](lean/P11/Imaginary.lean) and [Dimension](lean/P11/Dimension.lean) we proved that the full D matrix then has rank at most 320. The unrestricted G image has dimension at most 209. The helper lower bound makes its 209-coordinate projection surjective. Prescribing six free coefficients of the first polynomial with the first 198 projected coordinates zero leaves all W coordinates zero. Separately, the 91 spare W directions and a terminal unit give 92 independent W directions. We can therefore prescribe 98 imaginary coordinates over F. They vanish on the D image. The dimension bound is `2 × 209 − 98 = 320`.

In [Transfer](lean/P11/Transfer.lean) and [Publication](lean/P11/Publication.lean) we proved that a nonzero 319-minor of spare D then gives exact ranks 319 and 320 and the equality of the spare image with the full D image intersected with `ker T`. We transferred the cancellation to the joint observation with the actual multiplier on D. Given successful circle and scan draws, the helper basis and nonzero minors of orders 119, 209, 91 and 319 at the draw, we proved `StrictRank.check e node i = .inr (some i)`.

We calculated the following specialisations with [p11_minor.py](p11_minor.py) and [optimised elimination](p11_inverse.rs). Each digest covers the two dimensions and all entries of the rectangular matrix in row order as little-endian 32-bit integers, before selection of the square minor.

| Matrix | Shape | Order | SHA-256 |
|---|---:|---:|---|
| [D](lean/P11/D.lean) | 416 × 744 | 319 | `b168c34e902478b8c512f42efff6a948a5bb5409640ab667e4464c043ee3d01f` |
| [Trace](lean/P11/Trace.lean) | 119 × 221 | 119 | `21451b237fd0306e5b9beef877d4aaeeba6c06c22259b396458ecdc4ffd03cf7` |
| [Helper](lean/P11/Helper.lean) | 254 × 817 | 209 | `e0e3184e1bb3d89dd4161dc1f678e6ab834750cdeef32172261256a422bba40c` |
| [Mask](lean/P11/Mask.lean) | 92 × 744 | 91 | `187c9afcb056cf2e04c3aae3908731d76b77179e5db1ebb1adee6c631cf3df61` |

For D we used `artificial dTest`, with folds `(23,11)` and `(31,13)`. The helper and mask tests use `artificial test`. We retained the divisions by four and sixteen in the two dual contractions. In the separate unscaled `zk128.py --minors` calculation we obtained D rank 319 and pivot product 1,778,379,911, with digest `28a6f8448749f810fe0661278128c038e9f187f1f6864f0f1c5452b7cf94cac6`. For the trace we used the 65 M coordinates `17 + j²` in the quintic power basis and cleared circle denominators before projection.

[Digit](lean/P11/Digit.lean), [Certificate](lean/P11/Certificate.lean) and [Chunk](lean/P11/Chunk.lean) contain the kernel calculation. We packed each row and reversed inverse column in base `2^72`. Each digit is below `2^31`. The bound `319 × 2^62 < 2^72` prevents carries into and out of the central digit. We proved that reducing this digit modulo the characteristic gives the dot product. We checked all diagonal and off-diagonal entries of the product, in bands of at most eight rows for the three larger matrices. The kernel verified four nonzero determinants of the packed numerical matrices. The inverse generator is outside this argument.

[Minors.lean](lean/P11/Minors.lean) contains the exact remaining entry hypotheses in `dMinor` and `three`. The separate [entry calculation](p11_entries.py) matched the 101,761 D, 14,161 trace, 43,681 helper and 8,281 mask entries without importing the generator. This is a numerical check. Formal identification of each packed operand with the designated submatrix of the symbolic Lean construction remains open. We also need a probability bound for the fourth minor over the challenge distribution. The P10 publication estimate concerned the earlier guard.

## Prover measurements

We reconstructed the record tree from `43efee80665356da7e07ca4cbb9617f7f1f01cbc` and checked all 35 zkfix source hashes before applying the overlay. The [two replacement hashes](p11-sources.sha256) are
```text
d023e64c62032ddda684066859d9cd3927b6932069f841c5b15b12a52b1b5c7d  f5w24_rank.rs
afa747a25e71a7fe9096bc0b21f5a23403bbfd5a6882eacea116587f6db1ca9c  f5w24_prover.rs
```
The native [instrumentation](p11_bench.py) checks one passing tuple and three separate failures, for a dependent basis, excess D increment and excess active increment. The generated example has SHA-256 `5164019ecba9425c5c00ee94d148a5547396aa241ba45b18d9a1cdbb58689ffe`. No adapter, verifier, settlement or pool code changed.

On the Linux host we used three threads and fresh production prover seeds. We measured elapsed time around `prove_f5w24_with_ranks`, excluding verification. Each cycle used withdrawal then transfer. During the first eight cycles we ran both versions for each operation, with the earlier version first on odd cycles and second on even cycles. Only the new version ran in the remaining 24 cycles.

| Sample | Publications / attempts | Ranks | Median prover time |
|---|---:|---|---:|
| [Earlier](p11-evidence/old.jsonl) | 16 / 16 | 509, 510, 510 | 2,765.733 ms |
| [Changed, first 16](p11-evidence/new.jsonl) | 16 / 16 | 319, 320, 510, 510 | 2,861.702 ms |
| Changed, all 64 | 64 / 64 | 319, 320, 510, 510 | 3,317.378 ms |

Every new proof was 65,372 bytes and verified natively on attempt zero. The interleaved median increased by 95.969 ms, or 3.47%. The full sample includes a later period without baseline measurements. The observed publication fraction was 1.000 on these two fixtures. Under independent trials the one-sided 95% lower confidence limit for their equal mixture is `0.05^(1/64) ≈ 0.95427` after 64 successes. For equal numbers of the two operations the probability of all successes is at most the 64th power of the mean success probability. This estimate does not give a uniform guarantee across witnesses.

We compared the rebuilt SBF v3 verifier byte for byte with the existing verifier. Both have 1,749,208 bytes and SHA-256 `26413556643c199929b383d1a0d656436561caf43807e9408f90cc9322bf82f5`. The build emitted 34 frame diagnostics. We used the existing native and signed LiteSVM matrix runner on all eight cached record proofs, covering all four asset and operation pairs at fees 0 and 37. Native verification and signed verification with settlement succeeded in every case. The entire [record JSON](v2-record-evidence/v2_record_matrix_strict.json) matched byte for byte, including the proof hashes, return data, balances and CU counts. Its digest is `d6c747201d8d046f6aa4fb6f31e30b21f9a2a3bf9580e8a74786572771ace445`.

| Transaction | Fee 0 CU | Fee 37 CU | Change on fixed proofs |
|---|---:|---:|---:|
| SOL transfer | 1,244,176 | 1,247,246 | 0 |
| SOL withdrawal | 1,247,383 | 1,245,772 | 0 |
| SPL transfer | 1,244,778 | 1,257,629 | 0 |
| SPL withdrawal | 1,255,799 | 1,268,450 | 0 |

The maximum leaves 31,550 CU below 1,300,000. We measured CU on the fixed record inputs only. Different openings can require different numbers of parent hashes.

### Build receipts

We used a new sibling workspace on `BUILD_USER@BUILD_HOST`, reused existing release caches and measured 1.3 GiB in the workspace after the runs. We retained the keys. We used only LiteSVM, with no deployment or network transaction. Each heavy command ran in its own user scope with `MemoryHigh=6G`, `MemoryMax=8G` and `MemorySwapMax=0`. The figures below are elapsed seconds and maximum resident sizes from GNU time for the command groups. All exited 0 with zero swaps.

| Group | Wall s | Peak RSS KiB |
|---|---:|---:|
| Optimised original minors, baseline release build and two smoke proofs | 44.13 | 562,380 |
| Changed release build, smoke test, SBF rebuild, byte comparison and signed matrix | 49.31 | 636,816 |
| Interleaved and extended native measurements | 257.21 | 42,560 |
| Final certificate generation and comparison | 1.81 | 131,948 |
| Independent entry comparison | 1.06 | 31,028 |

| Host binary | SHA-256 |
|---|---|
| Baseline | `2480116af31e15ac21081a0483ae35e9e06826d054ea069cdd4aa0d0019937c1` |
| Changed | `88bc196bfccefd13d34edda7236de419305564555f22912225eca5bcfa93b481` |
| Matrix runner | `f595e1e37db9f8d9dfca8e88698de9b661c7d285f6a832eabccf5fb3800b5c77` |
| Pool | `a0f5175f7b1bba93b6b658e0ac274540b9b7547b323bd797ce1d415f2632e16b` |
| No-op programme | `79ece80b350da5e04b53288585a3b5ba662019227d52f443c716c4c0b94387c9` |

## Reproduction and Lean receipts

Start in `docs/v2-128`. For a source reconstruction, set `OUT` to a new directory and keep it separate from the release tree. Run the builds and numerical generation in the capped Linux scope. Use the existing release target cache. The time-consuming steps are native and SBF compilation, native proof generation and the four optimised eliminations.

```bash
python3 -B p11_check.py
shasum -a 256 -c lean/P11.sha256
here=$PWD
bash prepare_v2_zkfix.sh "$OUT"
cd "$OUT/source"
scope() {
  systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 /usr/bin/time -v "$@"
}
build_example() {
  scope cargo +1.94.1 build --release --locked --offline -j3 \
    -p aspis-r1-cost-probe --features r1p-check,prover,aspis --example "$1"
}
build_example speed_bench
cp "${CARGO_TARGET_DIR:-target}/release/examples/speed_bench" baseline
python3 -B "$here/v2_private_rank.py" .
sha256sum -c "$here/p11-sources.sha256"
python3 -B "$here/p11_bench.py"
build_example p11
cp "${CARGO_TARGET_DIR:-target}/release/examples/p11" patched
scope cargo-build-sbf --manifest-path programs/r1-cost-probe/Cargo.toml \
  --features aspis --tools-version v1.57 --arch v3 -j 3 --sbf-out-dir p11_sbf -- --locked
verifier=p11_sbf/aspis_r1_cost_probe_program.so
cmp "$verifier" "$RECORD_VERIFIER"
scope "$MATRIX_RUNNER" "$POOL" "$verifier" "$NOOP" ./matrix.json
cmp matrix.json "$here/v2-record-evidence/v2_record_matrix_strict.json"
scope bash -ec '
  for i in $(seq 1 32); do
    for kind in withdrawal transfer; do
      if ((i<=8 && i%2)); then ./baseline "$kind" --verify --threads 3 >> old.jsonl; fi
      ./patched "$kind" --verify --threads 3 >> new.jsonl
      if ((i<=8 && i%2==0)); then ./baseline "$kind" --verify --threads 3 >> old.jsonl; fi
    done
  done'
cp "$here"/{zk128.py,p11_minor.py,p11_inverse.rs,p11_entries.py} .
scope env RUSTUP_TOOLCHAIN=1.94.1 python3 -B zk128.py --minors
scope python3 -B p11_minor.py cert
scope python3 -B p11_minor.py cert --check
scope python3 -B p11_entries.py cert
for part in D Trace Helper Mask; do cmp "cert/$part.lean" "$here/lean/P11/$part.lean"; done
```

Use the existing record proof cache, retained simulator signers and binaries identified above for `MATRIX_RUNNER`, `POOL`, `NOOP` and `RECORD_VERIFIER`. The native measurements use fresh seeds, so the individual proof digests vary.

For the formal results we ran single-file checks with the Lean 4.32 project and cached dependencies. The [receipts](lean/P11-receipts.tsv) cover 248 imported sources and 28 P11 files, including the [audit](lean/P11/Audit.lean). The source snapshot is `35f2f2c50fd8ff4ee9542137c095a9385494930d`. We checked individual source hashes against those recorded after compilation. Each target exited 0 with zero swaps. The column `axioms_printed` records the union for declarations printed in that file. The value `dependency` marks imported files without their own printed results. The audit of the P11 declarations gave the following counts.

| Axioms | Declarations |
|---|---:|
| None | 14 |
| `propext` | 119 |
| `propext`, `Quot.sound` | 87 |
| `propext`, `Classical.choice`, `Quot.sound` | 140 |

| Focused target | Wall s | Peak RSS bytes |
|---|---:|---:|
| `P11/D.lean` | 83.31 | 4,660,150,272 |
| `P11/Helper.lean` | 26.61 | 4,207,886,336 |
| `P11/Trace.lean` | 8.12 | 3,550,576,640 |
| `P11/Mask.lean` | 5.04 | 3,400,318,976 |
| `P11/Publication.lean` | 2.76 | 3,047,866,368 |
| `P11/Campaign.lean` | 3.45 | 3,084,599,296 |
| `P11/Online.lean` | 2.51 | 3,074,113,536 |
| `P11/Audit.lean` | 2.67 | 3,013,165,056 |

For a focused check, set `FORMAL` to the AspisFormal project and `CACHE` to the absolute directory containing the matching imported objects. From `docs/v2-128/lean` use the following command, substituting the target relative to that directory. The receipt rows are in dependency order.

```bash
root=$PWD
file=P11/Online.lean
mkdir -p "$CACHE/$(dirname "$file")"
(cd "$FORMAL" && LEAN_PATH="$CACHE:${LEAN_PATH:-}" /usr/bin/time -l lake env lean \
  -j1 -M6144 --root="$root" -o "$CACHE/${file%.lean}.olean" "$root/$file")
```

The separate soundness and extraction obligations remain open, including the concrete geometry and codes, the BCH list bound, spend semantics, the SHA-256 collision budget, extraction cost and correspondence between the models and Rust/SBF execution. We have no overall security conclusion above 128 bits.
