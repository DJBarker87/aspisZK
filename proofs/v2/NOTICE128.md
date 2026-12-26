# Privacy of one encrypted invoice notice

For a fixed public invoice, I proved that the distinguishing advantage ε for one [X-Wing notice](NOTICES.md#invoice-and-packet) satisfies `2^130 ε < Q` for every integer work budget `1 ≤ Q ≤ 2^96`, under the [notice assumptions](TRUST-V2.md#encrypted-invoice-notices). At `Q = 2^96` I obtained `2^159 ε < Q`. The wallet still sends 1,176 bytes off chain.

I count bits as [work over advantage](KEYSPROOF.md#5-privacy-bits). In each experiment the payer encrypts a different 40-byte commitment for the same invoice. The observer tries to distinguish the two packets. The advantage is the absolute difference between the probabilities of answering yes in the two experiments. At work `2^96`, a ratio above `2^128` requires advantage below `2^-32`. Requiring advantage below `2^-128` at the same work would require a ratio above `2^224`.

## One public invoice

The observer sees the public invoice, the 1,120-byte encapsulation and the 56-byte authenticated ciphertext. I fix the two candidate commitments before sampling. The observer has no opening oracle, so the experiment discloses no decryption results. I charge preprocessing to Q and allow each reduced test at most `t = Q + 2^48` work, including the cost of running the observer. I follow the [envelope work convention](unlink/Envelope.lean#L349-L361), counting local steps, SHA-256 compression blocks and one unit per X-Wing or cipher call. In Lean the test classes are parameters. I assume the composed tests fit the stated budgets.

I first replace the X-Wing shared secret with an independent uniform 32-byte value, retaining the public header. Conditional on the header I then replace the HKDF output by 44 uniform bytes, and finally replace the encrypted payload by 56 uniform bytes. Both assignments now induce the same distribution. Counting the three comparisons for each assignment gives the following bound, where `B(x) = x(x−1)/2`.

    K = t/2^180 + (t+1)/2^256
    R = (t + B(t+1))/2^256
    A = t/2^256
    ε ≤ 2(K + R + A)

At the upper endpoint K exceeds `2^-84` and R exceeds `2^-65`. Even with K set to zero the HKDF term alone exceeds `2^-128`. For the actual sum I proved

    2^-64 < 2(K + R + A) < 1.000002 × 2^-64.

The lower inequality concerns the estimate alone. For smaller budgets I expanded `t(t+1)` and used `Q² ≤ Q × 2^96`, retaining the constant cost even at Q = 1. In [Packet.lean](notices/Packet.lean) I proved the probability comparison and the work inequalities together (`V2.Notice.perEncryption`). Only tests composed with the encryption and derivation functions need to fit the respective budgets.

## What follows from the component reductions

The exponent 180 comes from the [concrete X-Wing assumption](unlink/Assumptions.lean#L11-L18). The published reductions give two alternative upper bounds on the same single-user IND-CCA advantage. Each leaves a component advantage to estimate. Multiplying the two bounds would require a separate argument.

The [wallet implementation](../../crates/aspis-pq-notes/src/xwing.rs#L321-L333) follows [X-Wing draft 11, sections 5.2–5.4](https://datatracker.ietf.org/doc/html/draft-connolly-cfrg-xwing-kem-11#section-5.2). ML-KEM-768 contributes 1,184 public-key bytes and 1,088 ciphertext bytes. X25519 contributes 32 of each. SHA3-256 hashes the two secrets, the ephemeral and recipient X25519 public keys and the six-byte label in order. The input occupies 134 bytes. The published construction places the fixed label first and samples the component keys independently. For the draft I keep the fixed label at the end in the random-oracle and PRF comparisons. I charge S for replacing the 96-byte SHAKE256 expansion of a uniform 32-byte seed by independent coins in each experiment.

In the classical random-oracle model, [X-Wing, Theorems 1 and 3 and section 7.1](https://doi.org/10.62056/a3qj89n4e) give the following comparison after including the two seed replacements.

    K_DH = 2S + 2Δ + D + (qG + qJ + 2)/2^256

Here Δ is the distance between the honest and reference X25519 exponent distributions, bounded in the paper by `2^-126`. D is the strong Diffie–Hellman advantage in the nominal group with up to twice the number of combiner queries to the decision oracle. The last term covers ciphertext second preimages for ML-KEM, with qG and qJ queries to the 512-bit G and 256-bit J oracles. Second-preimage resistance and recipient anonymity are different properties.

For the other comparison, X-Wing Theorem 2 charges two ML-KEM IND-CCA advantages, two keyed SHA3-256 PRF advantages F and twice the KEM correctness error δK. I substituted the [classical ML-KEM reduction, Theorem 4.2](https://www.cryptrec.go.jp/exreport/cryptrec-ex-3502-2025.pdf#page=25). Definitions 2.5 and 2.8 there measure bias above a half in guessing a bit. The acceptance gap here is twice the bias. Expressing both the K-PKE IND-CPA advantage C and the ML-KEM advantage M as gaps therefore doubles the additive errors.

    M    ≤ 3C + 2(q+1)δP + 2q/2^256
    K_ML = 2S + 2[3C + 2(q+1)δP + 2q/2^256] + 2F + 2δK

Here q counts classical random-oracle queries and δP is the K-PKE correctness parameter. [FIPS 203, table 1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=24) gives a heuristic average decapsulation failure rate of `2^-164.8` for ML-KEM-768. I kept δP separate because the average over honest encapsulations alone does not justify the PKE correctness premise.

In [Notice.lean](notices/Notice.lean) I checked sufficient budgets at `Q = 2^96`. For the DH route, `2S + D ≤ 2^-34` and `qG + qJ ≤ t` suffice with the stated Δ. For the ML route, `2S + 6C + 2F ≤ 2^-34`, `q ≤ t` and both correctness errors at most `2^-164` suffice. Each gives `2^128 ε < Q` if the corresponding KEM comparison holds for the reduced tests. With δP set to `2^-164` and q to t, the amplified correctness term alone in the ML route exceeds the adopted K. Neither reduction justifies increasing the assumed exponent 180. I retained X-Wing because the existing comparison already meets the per-encryption criterion.

## Adaptive observations

For the [adaptive comparison](NOTICES.md#conditional-privacy-bound) I included the seven key-tree comparisons, handle collisions, recipient-key privacy and authentication failures. With `Q = 2^96`, up to `2^20` opening attempts and either one or `2^20` encapsulations, I proved `2^156 ε < Q` from the comparisons on the complete visible trace (`V2.Notice.adaptiveWork`). The two estimates of the upper bound are about `2^-60.99994` and `2^-60.41500` respectively. The observer may adapt later queries to earlier answers, with challenge openings excluded and the same public metadata in both ideal experiments.

To apply the results to a running wallet requires correspondence between the Rust functions and the packet experiment, concrete costs for the composed tests and, for adaptive observations, the comparisons on whole traces including retries and later activity. The payer must authenticate the public invoice. A sender who knows the public key can encrypt a hint, so the wallet confirms ownership against finalised payment history.

## Native wallet measurements

I ran the [native test](notice128/measure.rs) on an Intel Core Ultra 7 155H with Rust 1.94.1 in release mode. The invoice code occupied 2,566 ASCII characters and the mailbox page occupied 37,656 bytes. Each time is the median of eleven batch means after a warm-up.

| Operation | Repetitions per batch | Measured time per operation |
| --- | ---: | ---: |
| Issue an invoice with a fresh handle | 100 | 209.966 µs |
| Parse the invoice and seal a commitment | 100 | 123.144 µs |
| Open a packet with the expanded key in memory | 100 | 115.540 µs |
| Poll 32 packets against eight invoice keys | 3 | 30.103 ms |

Each full poll starts with a copy of the saved state, derives eight keys, tries 256 decapsulations and recovers 32 distinct commitments. These times exclude transport, encrypted storage and the history scan.

## Reproduction

Use the [PIN-6 R13 preparation](NOTICES.md#reproduction) through the R13 overlay in a fresh build directory. From the directory containing `tree`, with V and the scope array as in those instructions, run the following in place of the full wallet build.

```sh
"${scope[@]}" python3 -B "$V/notices/overlay.py" tree
"${scope[@]}" python3 -B "$V/notice128/measure.py" tree
export CARGO_TARGET_DIR="$PWD/target" RAYON_NUM_THREADS=2
cd tree
sha256sum --quiet -c "$V/xclient6/closure-sources6.sha256"
"${scope[@]}" /usr/bin/time -v cargo +1.94.1 test --offline --locked --release -j2 \
  -p v2-browser-wallet --lib notice -- --nocapture --test-threads=1
```

For Lean 4.36.0-rc2 use the [PIN-6 cache variables](KEYS13.md#reproduction) and a new package directory with an empty `lib`. Copy the two sources into `src` and run `bash "$V/keytree13/one.sh" Notice` followed by `bash "$V/keytree13/one.sh" Packet`. The [Lean runs](notices/runs6.tsv), [axiom audit](notices/axioms6.tsv) and [wallet run](notice128/wallet.tsv) record the checked revisions and measurements.
