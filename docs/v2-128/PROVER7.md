# The linked PIN-5 withdrawal

I reconstructed the 65,372 bytes of the [withdrawal](b3replay/chain-fixtures/step3_withdrawal_C1_to_C2.proof.bin) from the [recording](extract6/withdrawal.roq) and checked them against the payment that followed the transfer in the same pool. In Lean I proved the stopping rule for the translated driver and specialised the [single attempt](prover-refine5/Prover5End.lean) to this withdrawal. The specialisation remains conditional. In particular, two external functions in the pinned translation have no specification among the fourteen allowed contracts.

## From the recording to the proof

I expanded the three trees using the [codec](extract6/codec.rs) and checked the SHA-256 digest of the complete stream against the [original record](extract6/logs.tsv). For the first two trees I recovered the coefficients from the first 256 leaves of each, authenticated their paths, and inverted the S2 permutation. I set the free cells to zero in the input because the prover overwrites them. This gives a representative of the input trace. The overwritten values cannot be recovered from the resulting commitments.

In [Python](prover7/withdrawal.py) I checked the first 14,006 hash calls in order, starting with the public statement and a master seed of 32 bytes each equal to one. I checked the first 21,345 masked words from 2,669 expansion blocks, the 8,246 noise draws and the 3,072 quintic draws. I compared the balanced mask with the first tree and the inactive helper values with the second. I obtained one for both the occupancy bit and the second-slot selector. Lane 22 was one on input row 64 and zero on output row 528, with the pair compression constant in lane 23 on both rows.

I matched 190 transcript calls and all 210 opening values. At the recorded sumcheck point I obtained the terminal value in the transcript. On the Boolean cube all 33,792 residuals and the four helper sums vanished, and the total mask agreed with the initial claim. I used the query order to read the leaves from the expanded trees and copied missing child digests from their parents. I obtained 330, 330 and 290 sibling digests before padding. From the prefix with its last 900 bytes replaced by zeroes, I regenerated the 480 certificate bytes and 420 geometry bytes. The complete comparison was a calculation outside Lean.

## What I proved in Lean

For the [statement and input](prover7/fixture.py) I proved payment validity, existence of a 2,037-byte encoding, agreement on the variant and append index, well-formedness of the input columns and the six pair values above. Given the specified reversal of 32-bit words, both table constructors return values satisfying their invariants. I used the translated public encoding in the [seed derivation](prover7/Seeds7.lean). For every domain I proved the fixture digest equation, and for nonzero field entropy I proved the mask seed and running-counter block equations.

The [noise calculation](prover7/Recovered7.lean) uses the same successful draws on two inputs. In the first 1,023 rows, each free cell receives the same draw and every other cell retains its input. The negative inactive sum therefore gives the same last row. I proved that the resulting 24 state columns agree with the model. By [inverting a successful return](prover7/checkpoint.py) at the start of helper construction, I discharged the separate trace hypothesis from the material and draw premises already present in the single-attempt theorem.

For arbitrary column values and every evaluation point I proved that the three translated opening expressions give the model openings, including the carry in the successor and the two complemented bits. I used the PIN-5 payment relation, including its pair constraints, in the [terminal expression](prover7/Evaluation7.lean). The S2 permutation of the mask coefficients, vanishing row constraints and zero helper sums suffice for the sumcheck conditions at a reached call.

I gave all [fourteen contracts](prover7/Contracts7.lean) a joint pure Lean implementation. This proves satisfiability of the specifications. Identifying the external Rust operations with that implementation would be a further claim. For the [eight attempts](prover7/Retry7.lean) I proved equality with the model stopping function on the sequence of translated calls. Only rejection advances to the next index. A successful return includes the index, and the equation preserves errors and divergence without requiring success in the unused suffix.

In [attempt_layout](prover7/End7.lean) I applied `prove_f5w24_attempt_refines_wire_of_valid` with this trace, the two tables and the pure SHA-256 digest. Its possible outcomes are rejection, transcript failure and success with a proof of length 65,372. In [encode_of_layout](prover7/Wire7.lean) I proved equality to `Wire.encode` given agreement on the query order, frames, openings, certificate and the child digests missing at each level. Only these children enter the sibling lists, and the query order fixes the geometry hints.

## What remains

The [host digest](prover7/Host7.lean) comes from `crates/aspis-prover/src/lib.rs:95`. In the staged prover translation, `FunsExternal.lean:237` declares it separately from the fast kernel at line 317. The driver calls it through `Funs.lean:25383`. I proved that interpreting this function as divergent makes the withdrawal driver diverge before its first draw, even under the fourteen contracts. The generic attempt allows a pure digest instance. The driver fixes the host implementation.

Even with the pure digest, the legacy mask builder enumerates relation-free cells. I proved in [material_needs_any](prover7/Iterator7.lean) that success entails a return from `Iterator.any` on the range from 0 to 30, excluding 30, with arguments (1008, 912, 0). The induction follows the first column up to the first row after the 57 Poseidon blocks, irrespective of the cells already accumulated. The external declaration is in `AspisV2/FunsExternal.lean:116`, called at `AspisV2Prover/Funs.lean:5286` from the translation of `crates/aspis-statement/src/pool_v1/fee_conservation.rs:74`. The thirteen standard-library contracts leave this call unconstrained. Assigning divergence to it would preclude successful mask construction. These observations concern the external declarations in Lean and are consistent with the recorded Rust success.

The remaining arithmetic obligations are equality of the translated public bytes to the recording, nonzero secrets, successful construction of the legacy mask material, the noise sequence and all three successful column draws. I still need to prove the translated terminal evaluator agrees with the model on canonical inputs, reach the sumcheck call with the required column permutation and Boolean identities, and prove the padded verifier replay. The recorded transcript and tree data must then be related to the successful translated attempt and the model log. I have no Lean non-vacuity example of that success.

Target not yet established. More than 128 bits of classical security without grinding requires a combined argument for the prover, the concrete hash assumptions and the verifier with settlement. The [earlier signed measurement](EXTRACT6.md) for this withdrawal was 1,264,808 CU for verification and pool settlement in one transaction after staging, within 1,300,000 CU. I changed no on-chain code and made no new CU measurement.

## Where this comes from

The Lean sources and generators are at `e84da1cf977` on `v2-128-prover7`. I used [V2-PIN-5](V2-PIN-5.md) with the [pinned translations](pin5/pin5-lean.sha256). The [source hashes and measurements](prover7/runs.tsv) identify each single-file check. The [axioms](prover7/axioms.tsv) include the exact theorem names and every external declaration reported by Lean. I used Lean 4.36.0-rc2 and a fresh object directory, with the checked PIN-5 base libraries on the search path.

| Input or output | SHA-256 |
|---|---|
| Staged source manifest | `adff5ed31d1867267059f1797f53ceec02a01ca7375a4b3aaf37f6e6f438e0ae` |
| Statement | `b547173079cf496291d996b6fc7d08e73d9c7561e7d32b709783d9b7f3d4b4dd` |
| Expanded recording | `3390ca106a6b09b688bada10864bde38229022af9ce34c84092823c3f9922283` |
| Reconstructed proof | `ae8c6915a176868e987d367896b2c9b6be63c7d7881f67198fb8e7470cb9705f` |

I ran the pin check at the repository root and passed all 38 checks. The staging command uses fresh output and the two raw emission directories. I generated `Withdrawal7.lean` and `Checkpoint7.lean` with `fixture.py` and `checkpoint.py`, ran both with `--check`, and compiled each target with `lake env lean -j1 -M7000 -DElab.async=false`. The [check script](prover7/check.sh) collects the generation, source checks and individual compilation commands in dependency order. It takes the same library and toolchain environment as [the previous check](prover-refine5/check.sh).

```bash
bash docs/v2-128/pin_check5.sh .
cd docs/v2-128
python3 -B port5b/stage.py --compiled-only --with-prover5 \
  --pin5-verifier-dir "$VERIFIER_RAW" --pin5-prover-dir "$PROVER_RAW" \
  "$FRESH" --tar "$ARCHIVE"
V2=$PWD
(cd "$FRESH" && bash "$V2/prover7/check.sh")
```

I compiled the codec against the cached release build of sha2 0.10.9. Each command ran in a separate scope. The codec build, expansion and reconstruction exited with status zero in 0.35, 11.90 and 14.38 seconds, with peak resident sizes of 150,596, 13,720 and 3,234,364 KiB respectively and no swaps.

```bash
scope=(systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0)
deps=$RELEASE_DEPS
sha=$(grep -l '/sha2-0.10.9/src/lib.rs' "$deps"/sha2-*.d | sed -n '1p')
sha=${sha##*/}
"${scope[@]}" rustc +1.94.1 --edition=2021 -O -C overflow-checks=yes \
  -L dependency="$deps" --extern "sha2=$deps/lib${sha%.d}.rlib" \
  "$V2/extract6/codec.rs" -o codec
"${scope[@]}" ./codec "$V2/extract6/withdrawal.roq" withdrawal.ro
"${scope[@]}" python3 -B "$V2/prover7/withdrawal.py" withdrawal.ro
```
