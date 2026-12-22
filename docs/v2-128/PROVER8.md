# The recorded PIN-5 withdrawal

I proved in Lean that the model encoder returns the 65,372 bytes of the [recorded withdrawal](b3replay/chain-fixtures/step3_withdrawal_C1_to_C2.proof.bin) on a concrete log. The equality has no hypotheses. To apply it to a payment made by the translated prover, I still need to prove that the prover succeeds on this input and produces those same bytes.

## From the recording to the encoder

I retained the 1,115 calls that supply the encoder with its transcript and tree data. I compared each input and reply at its position in the expanded [recording](extract6/withdrawal.roq), using a [streaming comparison](prover8/audit.py) outside Lean. I obtained 18,937,114 calls in 3,289,815,025 bytes, with the same SHA-256 digest as in the [original measurement](extract6/logs.tsv). The concrete [log](prover8/log.py) in Lean contains the selected calls. The comparison with the full stream is a separate computational check.

I derived the query order from three transcript replies. The first 21 indices are distinct. For each tree I followed the selected descendants upwards, sorting the missing children at each level into [encoder order](prover8/Order8.lean). The three lists contain 330, 330 and 290 digests. Each has 544 bytes of zero padding. Together with the header, the first root, 28 sumcheck frames, five folding frames and 21 openings of 928 bytes each, they account for the first 64,472 bytes. Six certificate frames add 480 bytes and the 105 geometry words add 420.

I proved equality for each part against [literal bytes](prover8/wire.py) from the withdrawal, then joined the equalities. I also decoded the literals in Python and compared them with the file. I computed the file digest outside Lean.

## From the statement to the mask

I extended the [library specifications](prover8/Contracts8.lean) with ordered hashing of slices and short-circuit search. In `crates/aspis-prover/src/lib.rs:95–102` the prover feeds successive slices to SHA-256 directly. I specified the same concatenation rule as for `solana_program::hash::hashv` and proved agreement with the fast kernel on those bytes. For search I carried the updated iterator and predicate through each unsuccessful step and stopped at the first match. I proved the existential characterisation for the [bounded ranges](prover8/Range8.lean) used here. The fifteen library contracts and the fast kernel contract have a joint pure Lean implementation.

I proved equality of the [translated statement](prover8/Statement8.lean) to the 2,037 public bytes and proved the required inequalities for the nonce, entropy and leaf. I checked 205 SHA-256 compression blocks in Lean for the public and private inputs, seed derivations and boundary draws. For the interior draws I checked the field bounds on 13,977 recorded replies in 219 groups. In Python I checked the order of the counters and recomputed the digests in the first 14,006 calls.

Given the [interior digest equations](prover8/Link8.lean), I proved success of the 21,345 mask reads, the 8,246 noise draws and the three columns of 1,024 draws each. The [mask construction](prover8/Build8.lean) also uses the [two counts](prover8/Geometry8.lean) for the legacy layout in `crates/aspis-statement/src/pool_v1/pair_forest_hiding.rs:48–49`. There are 3,773 free cells and 810 inactive rows among 1,024 rows. Reserving one inactive row to balance the others gives 3,773 + 10 × 1,024 + 4 × 1,024 + 4 × 809 = 21,345 words. Under these premises I proved that the builder returns the material and consumes the reserved nonce.

## Evaluation and replay

For both payment variants I checked the [right child and pair adjustments](prover8/Leaf8.lean) in lanes 22 and 23 against the model at blocks 4 and 33. The ordinary node constant is `0x41531005` and the pair constant is `0x41531006`. I also checked both B3 occupancy contributions passed to the shared accumulator at row 1,017. Given the seven Poseidon, 24 payment and two copy coefficients and the corresponding helper and activity values, I proved that the [translated Horner loops and final arithmetic](prover8/Terminal8.lean) return the model terminal value.

I proved that the [padded input](prover8/Replay8.lean) is uniquely determined by the prefix and 900 zero bytes. Given the recorded query order and the library specification for the error test, I proved that the translated hint routine returns the 420 recorded bytes. I specialised the [replay conditions](prover8/replay.py) to those two vectors.

## What remains

The [Compose input](prover8/Plugin8.lean) has exactly the requested type. Its three fields concern the conditional attempt, the conditional withdrawal and the stopping rule. The [withdrawal specialisation](prover8/End8.lean) still admits rejection and transcript failure. On success it gives issuance, the layout, the length and the return of the translated host driver at attempt zero.

For a withdrawal whose only hypotheses are the library contracts, I still need to establish the interior digest equations in Lean and derive both layout counts from the translated enumerations. The terminal prefix must validate the inputs and produce the model selectors, Poseidon, packed payment and copy values. I need to reach sumcheck with the required column permutation, vanishing row residuals and zero helper sums, then reach replay with the recorded prefix and query order. At replay I need the prepared verifier state and challenges, checked geometry, weights, slices, projection, joint base, line sums and both relation rounds. Finally I need to exclude both errors and identify the successful prover output with the encoder bytes.

Target not yet established. More than 128 bits of classical security without grinding still requires a combined argument covering the prover, concrete hash assumptions and verification with settlement. The [earlier signed measurement](EXTRACT6.md) was 1,264,808 CU for verification and pool settlement in one transaction after staging, within 1,300,000 CU. I changed no on-chain code and made no new CU measurement.

## Where this comes from

I used [V2-PIN-5](V2-PIN-5.md) and commit `9ae759e374c` on `v2-128-prover8`. The checkout lacked the Compose directory, so I used `docs/v2-128/compose/Prover.lean` from `ffee04ee8186` on the archive branch. I compiled `V2.Prover8.ProverRefinesModel5 : V2.Compose.ProverRefinesModel5` against that file. For `V2.Prover8.Witness.encode` and the joint library instance, Lean reported only `propext`, `Classical.choice` and `Quot.sound`. The length used only `propext`. The [376 axiom reports](prover8/axioms.tsv) list the external declarations for the translated results.

| Object | SHA-256 |
|---|---|
| Staged source manifest | `adff5ed31d1867267059f1797f53ceec02a01ca7375a4b3aaf37f6e6f438e0ae` |
| Compose prover interface | `30544a75768a13093531fab552158edcc2910b63c05cb5bd4bc152ea3d54add8` |
| Expanded recording | `3390ca106a6b09b688bada10864bde38229022af9ce34c84092823c3f9922283` |
| Withdrawal | `ae8c6915a176868e987d367896b2c9b6be63c7d7881f67198fb8e7470cb9705f` |

All 38 pin checks passed. I used Lean 4.36.0-rc2 with a fresh object directory and checked PIN-5 dependencies. The [73 single-file runs](prover8/runs.tsv) all exited with status zero, took 1,359.35 seconds in total and reached a maximum of 7,206,628 KiB RSS with zero swaps. Each scope had a 6 GiB high watermark, an 8 GiB limit and no swap. I regenerated and checked all 73 source hashes separately. I did not repeat the compilation sequence.

Four earlier attempts reached the Lean memory limit. I kept the cap fixed and changed the proofs.

| Target | Earlier seconds | Earlier peak KiB | Replacement | Successful seconds | Successful peak KiB |
|---|---:|---:|---|---:|---:|
| Record8 | 55.68 | 7,169,376 | One compression step at a time | 147.27 | 4,688,160 |
| Draw8 | 19.14 | 7,168,556 | A generic lemma for the first accepted draw | 2.57 | 4,773,036 |
| WireBase8 | 18.65 | 7,170,556 | Equality for each divisor before flattening | 3.22 | 4,836,400 |
| Wire8 | 66.22 | 7,168,868 | Addition of the three proved lengths | 57.67 | 5,203,360 |

I measured 224.92 seconds for the two files checking 205 compression blocks. At that rate I estimate about 7.6 hours for 24,888 interior blocks. I did not start that campaign. The optimised Rust comparison compiled in 0.36 seconds at 153,576 KiB peak RSS and ran in 10.77 seconds at 13,880 KiB. Both exited with status zero and no swaps.

For the [single-file checks](prover8/check.sh), export `PIN5_BASE`, `AENEAS_LEAN`, `BCHLINK_LIB` and `LEAN_BIN_DIR` as in the [previous setup](prover-refine5/check.sh). The Compose file can also be supplied in `COMPOSE_PROVER`. Use a new staging directory for each invocation, including a source-only check with `--sources`. For the [stream comparison](prover8/audit.sh), export `RELEASE_DEPS` pointing to the cached release dependencies with sha2 0.10.9.

```bash
set -e
bash docs/v2-128/pin_check5.sh .
cd docs/v2-128
V2=$PWD
python3 -B port5b/stage.py --compiled-only --with-prover5 \
  --pin5-verifier-dir "$VERIFIER_RAW" --pin5-prover-dir "$PROVER_RAW" "$FRESH"
(cd "$FRESH" && bash "$V2/prover8/check.sh")
mkdir "$AUDIT"
python3 -B prover8/audit.py "$AUDIT"
python3 -B prover8/audit.py "$AUDIT" --check
cp extract6/withdrawal.roq "$AUDIT/"
(cd "$AUDIT" && bash "$V2/prover8/audit.sh")
```
