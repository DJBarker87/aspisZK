# Reading the two PIN-5 spends

I proved in Lean that the witnesses I read from the two recorded prover traces satisfy the B3 spend relation and agree field by field with the inputs to the honest prover. The replay includes the private columns committed by the prover. Anyone with just the two public proofs and the 2,517 entries of the exchange log has less information.

## What I recorded

In a copy of the [PIN-5](V2-PIN-5.md) native chain harness I recorded the 27 columns of 1,024 coefficients passed to the first commitment, including the hiding noise. I took the columns and the root from the same attempt after the rank checks. Separately I recorded the arguments at each call to the prover. These are the synthetic test inputs used for the chain. The comparison with those inputs takes place after extraction.

For each accepted offer I match the first commitment against the copy challenge in the exchange log and the 32 bytes starting at offset 16 of the proof. The two challenges occur at positions 0 and 190. For every query I evaluate the columns at the four points of the fibre and compare the results with the base words of the first opened leaf. I checked all 4,536 words in Lean and independently in Python. For the Lean calculation I spaced the 32-bit coefficients 80 bits apart and multiplied by the reversed basis weights. Each of the four central coefficients sums 256 products. With \(p=2^{31}-1\), the bound \(256(2^{32}-1)9p < 2^{80}\) leaves room for each sum. The Python calculation uses separate scalar products.

I then undo the coefficient permutation and read the spend fields from the rows. The [extractor](b3replay/LinkedExtract.lean) takes no witness or AIR validity certificate. In [the negative checks](extract5/Checks.lean) I proved that deleting the withdrawal record prevents its extraction, and that changing a single bit in the constant coefficient of the first transfer column invalidates extraction even with the original root.

## What I proved

In [chainExtraction](extract5/Chain.lean) I proved both equalities with the prover inputs and both spend predicates, including the Poseidon2 calculations for the owner, nullifier, D1 salts, note commitments and 24 levels of the membership path. The transfer spends 1,000 and creates outputs of 600 and 363 after a fee of 37. The withdrawal spends that change, withdraws 250 and leaves 76 after another fee of 37. The change salt agrees with the next input salt and the change commitment is the second commitment in the next input pair. The second position is vacant in the first input pair and occupied in the second.

I used the [B3 equations](b3replay/Pin5Air.lean) for the row constraints, helper sums and copy links, and proved the row layout for the B3 base relation. Both accepted replays use 138 links and 213 active rows. The checks on the concrete spends are direct. They do not require a derivation of every AIR constraint from those openings.

On a public exchange log without private records I use the [byte solver](histext/Batch.lean). I proved extraction and spend validity conditional on a clean lift of that log and the authenticated paths and solution required by the decoder. The [dense decoder](lean436/P5/Dense.lean) selects 256 good fibres. Each fixture opens 21, or 84 evaluations per column. Agreement at those points alone does not determine 1,024 coefficients. I have neither derived the remaining openings from the public replay nor proved in Lean that the private recording procedure computes the full salted Merkle root. The recorded columns supply that extra information for the two honest runs.

## The campaign bound

In [wired_pin5_joint3](b3replay/Joint3Wired.lean) I require [agreement](extract5/Campaign.lean) at every recovery observation and every view in the support of either dialogue law, for every key vector. Both the ordinary submission on the view without labels and the extended submission must equal the replayed pair. The ledger and its failure event use the entries read from those submissions. The menu still supplies the privacy experiment.

I obtained a routing gap of zero, strictly below one, by assuming the exact routing law. This still requires a model satisfying that law. I have not constructed a campaign satisfying all the premises. In particular, two used views with different public traces would contradict the fixed replay premise. A zero routing gap alone gives no strict upper bound below one for the sum of the error terms.

For each of the eight reductions I require an execution record whose batch charge equals the [instrumented solver cost](joint3/MeteredExt.lean) on its simulation log and observed submissions. The simulation log is distinct from the public view. I bounded this charge by the extended reserve for every tape. The existence of these records, the auxiliary budget for work outside the solver including reading the private capture, and the extra allowance of 50 for the node reduction remain assumptions. These operation counts are separate from Solana compute units.

Target not yet established. More than 128 bits of classical security without grinding still requires a shared-log campaign argument, the routing, ledger, collision and cost premises, and a binding analysis beyond the generic 128-bit birthday scale of SHA-256. The [PIN-5 obligations](V2-PIN-5.md) also include refinement of prover, verifier and pool and the link to compiled execution and settlement. I measured two transactions within 1,300,000 CU after staging. A uniform bound for all payments remains open.

## Measurements and reproduction

I used the unchanged verifier and pool binaries in signed LiteSVM. Each payment included verification and pool settlement in one transaction. All 29 original chain files agreed byte for byte with the [saved fixtures](b3replay/chain-fixtures/).

| Payment | CU measured | Mutations rejected | Replay state | Proof SHA-256 prefix | Column file SHA-256 prefix |
| --- | ---: | ---: | --- | --- | --- |
| Transfer | 1,252,748 | 672 of 672 | unchanged | `8434fcae46833692` | `efa8a08388040df0` |
| Withdrawal | 1,264,808 | 672 of 672 | unchanged | `ae8c6915a176868e` | `bc2f7af0eb868094` |

The source revision on `v2-128-extract5` is `4d48addc90c`. From the repository root run `bash docs/v2-128/pin_check5.sh .` first. From `docs/v2-128` run `python3 -B extract5/generate.py --check` to compare the generated Lean sources with the recordings. Each column file consists of the 32-byte C1 root followed by the 27 columns in little-endian 32-bit words.

To repeat the recording, use a disposable copy of the PIN-5 native chain harness on base `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, the existing release cache and a retained LiteSVM signer in `SIM_SIGNER`. The [overlay](extract5/capture.py) checks the three source digests before editing. With the copied tree in `harness` and the pinned binaries in `elf`, I used the following commands on the build host.

```sh
python3 -B extract5/capture.py harness
export CARGO_TARGET_DIR="$PWD/target"
capped_run() {
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 "$@"
}
capped_run cargo +1.94.1 build --release --offline --locked -j3 \
  --manifest-path harness/stage/proofs/emission/r1-cost-probe/Cargo.toml \
  --features r1p-check,aspis-r1-cost-probe/aspis,aspis-r1-cost-probe/deterministic-test-seed,aspis-r1-cost-probe/program-build \
  --bin v2_pin5_chain_fixtures
capped_run target/release/v2_pin5_chain_fixtures elf/aspis_pool.so \
  elf/aspis_r1_cost_probe_program.so elf/spl_noop.so captured
```

The release build took 41.08 s with peak RSS 551,992 KiB and the signed run took 11.17 s with peak RSS 70,380 KiB. Both exited with status zero and recorded zero swaps.

I checked individual files with Lean 4.36.0-rc2 using the PIN-5 dependency cache and a separate output directory first on `LEAN_PATH`. For each target in dependency order I ran `capped_run lake env lean -j1 -M7000 -DElab.async=false -o "$output" "$source"`. The [measurements](extract5/lean.tsv) cover 39 successful single-file checks with a peak of 5,314,396 KiB and zero swaps. All 77 [axiom reports](extract5/axioms.tsv) use at most `propext`, `Classical.choice` and `Quot.sound`. The earlier [referee probe](REFEREE-B3REPLAY.md) concerns the previous signatures and belongs with that revision.
