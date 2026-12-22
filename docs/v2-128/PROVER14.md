# The PIN-5 withdrawal from a recorded prefix

For the withdrawal in [PROVER13](PROVER13.md), I proved in Lean that the translated certificate builder returns the exact 65,372 bytes when given the recorded 64,472-byte prefix. The certificate result needs only the eighteen library contracts in [`Pinned11`](prover11/Contracts11.lean). The prover must also construct that prefix. I have not derived unconditional issuance.

## The two replay questions

There are two calculations to check. During verification we can start with the bytes of a purported proof. In the prover, [`replayCall`](prover9/withdrawal.py) starts with the public statement, recovered trace and master seed, computes the commitments and appends the opening paths. Its result includes the buffer immediately before the call to the certificate builder. The Rust comparison covered both calculations.

Let $R$ denote the translated prover checkpoint `replayCall` with SHA-256, $r_0$ the [recorded fields and buffer](prover12/Recorded12.lean), $B$ its prefix bytes, and $P$ the recorded withdrawal. I proved the following equivalences in [Exact14.lean](prover14/Exact14.lean) and discharged the interior equations in [Withdrawal14.lean](prover14/Withdrawal14.lean), leaving only `Pinned11` as a hypothesis for each equivalence.

* Attempt zero returns $P$ with some ranks if and only if $R$ succeeds with a buffer whose bytes are $B$.
* `Fixture.Issued` holds for $P$ if and only if $R$ succeeds with the entire result $r_0$.

To prove sufficiency of the prefix bytes I applied the certificate equality to the buffer. For necessity I traced a [successful return](prover14/Back14.lean) through the translated branches to the same call of the builder. In [Preserve14.lean](prover14/Preserve14.lean) I proved that the builder checks the input length and preserves the prefix on every successful return. Its two writes cover byte intervals `[64472,64952)` and `[64952,65372)`. For the second equivalence I used the verifier replay condition in [the definition of issuance](compose/Prover.lean). Two successful evaluations of the same padded preparation must have identical return values. This fixes the seven remaining fields of the checkpoint once the buffer is known.

## SHA-256 counter equations

In [PROVER13](PROVER13.md) we checked the first 25 interior noise equations. I included these counters in the first full noise chunk to compare one contiguous table with the original recording. This covers all 13,952 outstanding equations. There are 13,977 equations in the five tables combined.

| Stream | Interior indices, inclusive | Equations | Compression blocks | Chunks |
|---|---|---:|---:|---:|
| Legacy mask | 1 to 2,667 | 2,667 | 2,668 | 11 |
| Trace noise | 1 to 8,244 | 8,244 | 16,488 | 65 |
| Mask column | 1 to 1,022 | 1,022 | 1,022 | 4 |
| First helper | 1 to 1,022 | 1,022 | 1,022 | 4 |
| Second helper | 1 to 1,022 | 1,022 | 1,022 | 4 |
| Total | | 13,977 | 22,222 | 88 |

I used the same [compression lemma](prover13/Compression13.lean) throughout. For the legacy stream I evaluated the shared first block once in `Common14`, separately from the 11 chunks. The [generator](prover14/generate.py) supplies candidate words, padding and digest bytes. In Lean I checked the eight words of each compression with kernel reduction, then proved equality of the digest bytes. I joined adjacent [intervals](prover14/Segment14.lean) and compared the concatenated lists with the original tables, preserving the counter offset at each join.

## Verifier calculation

I started with the recorded prefix and 900 zero bytes. The [transcript generator](prover14/transcript.py) constructs 169 SHA-256 equations, numbered 0 through 168. I checked their inputs against the wire slices, including the initial public statement and digest, the 27 semantic records and the final sampling record. I proved each [record transition](prover14/Steps14.lean) and the [terminal equality](prover14/Certificate14.lean). For the latter I reused the field arithmetic in [the PIN-5 algebra calculation](refine/iff/Pin5Algebra.lean) by [extracting the relevant definitions and proofs](prover14/terminal.py) and matching the concrete encoded words.

I proved the [padded preparation](prover14/Prepared14.lean) with its ten sumcheck challenges, three circle points, two scalar challenges, two folding challenges, 21 distinct query indices and final 32-byte state. In the [query loop](prover14/QueryRun14.lean) the successive counts are 8, 16 and 21. I also checked the 30 batch entries and the [initial claim](prover14/Claim14.lean). The SHA-256 digest of the 40 claim bytes in the [Rust comparison](prover13/expected.txt) is `39fa00f1a45189bede1548c4a77c31d32852672d1a6892d353f22f5b652e28f4`.

I computed all four joint coefficients and both [five-entry line arrays](prover14/Halves14.lean), including the equality test. I used these values with the six certificate rounds and the inverse hints from the earlier calculations. In [`finish_recorded`](prover14/Certificate14.lean) the conclusion is equality of the entire translated return value.

## What follows for the prover

In [Withdrawal14.lean](prover14/Withdrawal14.lean) I proved agreement with SHA-256 on the initial and certificate inputs (`agreed`) and equality of the smaller extended oracle with SHA-256 (`narrow_eq`). With these results and `Pinned11`, I proved that the prover reaches the sumcheck with the payment rows and sums satisfied. At sampling we have 5,619 transcript bytes and a 2,405-byte record. The alternatives at the later checkpoint are success, rejection or a transcript error. I have not excluded the last two.

I proved `verifier_replay`, `prepared` and `certificate` for the recorded input. The existing theorem `V2.Compose.prover_checked` establishes `ProverRefinesModel5`. To apply the withdrawal refinement to these bytes, we need `Fixture.Issued`. In `issuance_of_replay` I obtained issuance, the wire layout, both the attempt and master-seed return values and the refinement together, conditional on $R$ returning $r_0$. In `issuance_iff` I also proved necessity of that remaining equality.

## Outstanding calculation

In [PROVER10](PROVER10.md#which-hash-inputs-occur) we measured 18,873,292 distinct tree inputs outside the selected log. The three trees alone use 6,291,456 leaf salts. With the counter equations we can determine the seed material. We still need to calculate the roots and establish the prefix bytes and fields of the prover call. The earlier Rust run supplied a successful comparison at that checkpoint. I did not use it as a Lean premise. I have no lower bound on the cost of a different proof.

Target not yet established. More than 128 bits of classical security without grinding still requires the concrete hash and shared-log campaign arguments, the remaining PIN-5 refinements and correspondence with the compiled verifier and settlement path. The [prior signed withdrawal](EXTRACT6.md) used 1,264,808 CU for verification and pool settlement in one transaction after proof staging. The budget is 1,300,000 CU. I made no new CU measurement or on-chain change.

## Measurements and audit

I used source revision `edd94f3210f492469e42004718ca5bcd577b6f78` for the final Lean sources, based on `44b2e09288682535acae06dbce99b95d1ec55e42`. All 38 V2-PIN-5 checks passed. I staged 1,241 sources and checked 1,209 cached source hashes and the 243 prerequisite target hashes. I used a fresh object directory and Lean 4.36.0-rc2. After regeneration I compared all 458 target source hashes with the build inputs.

I ran three worker slots, each with a 6 GiB high watermark, an 8 GiB maximum and swap disabled. During development I used one slot for prerequisites and the verifier calculations alongside the counter chunks. The elapsed time from the shared legacy block to the final helper chunk was 2 hours 27 minutes 48 seconds, including preflight and work in that slot. The measured sum for the counter blocks was 6.05 hours, compared with the pilot estimate of 5.23 hours. No counter chunk exceeded twice the predicted time or ran twice. The longest took 321.51 seconds for 256 blocks.

| Successful targets | Count | Sum of wall times in seconds | Maximum process RSS in KiB |
|---|---:|---:|---:|
| Counter chunks and shared block | 89 | 21,768.66 | 6,291,584 |
| Transcript hashes | 11 | 444.62 | 5,208,492 |
| New targets including both preceding rows and the compression lemma | 215 | 23,030.45 | 6,835,028 |
| Prerequisites | 243 | 2,128.59 | 7,232,348 |
| All targets | 458 | 25,159.04 | 7,232,348 |

All [458 final checks](prover14/runs14.tsv) exited with status zero and zero swaps. The [chunk manifest](prover14/chunks.tsv) pairs the module names with block counts and source hashes. In [554 axiom reports](prover14/axioms14.tsv) I found 527 declarations with at most propositional extensionality, classical choice and quotient soundness. These include the counter equalities, `interior`, `answers`, all 169 transcript digests, the terminal equality and the coefficient equalities. The remaining reports include existing external declarations in the translation. The largest set contains 38 names including the three standard axioms. I compared these names with the [existing real-issuance report](prover12/axioms.tsv), allowing for qualification of `Vec`. Those external symbols and the eighteen library contracts governing their behaviour are different counts. I introduced no new axiom.

During development five [earlier checks](prover14/stopped14.tsv) hit the Lean memory limit. For `Data14`, `Regions14` and the isolated `RowData14_0` I replaced repeated indexed reads by [successive four-byte reads](prover14/Words14.lean) and grouped three rows per module. The replacement for `RowData14_0` took 2.48 seconds and 4,949,300 KiB. For `Half14_0` precomputing powers and folded values alone still reached the same limit. I then checked the [individual summands](prover14/numeric.py) separately. The two halves took 4.11 and 4.30 seconds. I also stopped two slow reductions in `Inactive14` and `Affine14`, using a lemma for the zero bytes and a separate argument for each affine draw. I kept the same caps.

| Artefact | SHA-256 |
|---|---|
| Verifier translation | `323ccaadd349a76a41761117a8c6caf779d2ea331595fe5d1160915d8f02828d` |
| Prover translation | `6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8` |
| Recorded prefix | `e5bca544354568840f3a7b3f792c3ae8f6a4c0f41e6fb85b176059c7c018d695` |
| Padded buffer | `d00713592c836714a6bb5ecef7a422336678ee1bb7cb2f3c258140737aa32f16` |
| Withdrawal | `ae8c6915a176868e987d367896b2c9b6be63c7d7881f67198fb8e7470cb9705f` |
| Chunk manifest | `740bcfafa1a49768b5f823e53cd932d72da76a0970495e72b20262b50a272d08` |
| Final receipts | `ccee85eb5dafd4bfcefb8fa88939beb3484a789f932f6d60eab18e03fe02e158` |
| Axiom reports | `2c393bed940c980859ad0e3e3bf7038fff2f43a34104ca1287aa569971f44b34` |

## Reproduction

Use a fresh absolute destination `FRESH` on BUILD_HOST with the translation and read-only cache variables in [PROVER9](PROVER9.md#reproduction). Reserve three scopes before starting. The [staging script](prover14/stage.sh) calls the frozen PIN-5 procedure with `--with-prover5` and checks each generator. For a fresh run the [worker script](prover14/workers.py) builds the finished verifier modules in one slot. During development I tested them individually in that slot. The last command compares the declarations and their assumptions independently of the timings.

```bash
set -euo pipefail
bash docs/v2-128/pin_check5.sh .
P=$PWD/docs/v2-128/prover14
bash "$P/stage.sh" "$FRESH"
cd "$FRESH/work"
cmp chunks.tsv "$P/chunks.tsv"
awk 'NR>1 {print $6"  src/"$1".lean"}' "$P/runs14.tsv" | sha256sum --quiet -c -
bash prepare.sh
python3 -B workers.py
bash finish.sh
diff -u "$P/axioms14.tsv" axioms14.tsv
```
