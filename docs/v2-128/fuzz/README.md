# Aspis V2 fuzz targets (`docs/v2-128/fuzz/`)

Standalone deterministic mutation and differential fuzz harnesses for Aspis V2-PIN-5R (relocated workspace crates at repository root, with fallback support for legacy overlay trees containing `source/`):

- `fuzz_field_fg`: differential fuzzer for quintic (`F = M31[X]/(X^5 - X - 6)`) and decic (`G = F[Y]/(Y^2 + 1)`) arithmetic, inversion, circle-point map, dot kernels, canonical byte decoding, and transcript samplers against an independent schoolbook `i128` polynomial reference.
- `fuzz_wire_w24`: mutation and structure-aware fuzzer for the 65,372-byte `ASPIS5F5` width-24 proof wire format (`parse_shape_f5`, `canonical_scan_f5`, `row_shape_f5`, `parse_record_f5`, `decode_f_slice`, `wide_round_f5`, `checked_geometry_f5`, `read_state_f5`, `PreparedF5W24::from_proof`, and `verify_unobserved`) cross-checked against an independent mirror of the 41-frame sequential reader in `docs/v2-128/lean/P9/Wire.lean`.
- `fuzz_pool_w24`: mutation and structure-aware fuzzing of `AS2I`, `AS2D` v2 (64-byte header, derived salt, explicit `lane_id < 8` and `expected_leaf_index < 2^20`, 0..=512 B encrypted-note payload, legacy v1 rejection), `AS2C`, and `ASQ2` instruction-data codecs, round-trips, `PairForestTerminalRequest24`, `PaymentPublic24`, v3 lane/checkpoint decoders (`ASPF24L1`, `ASPF24C3`), and top-level `aspis_pool::processor::process_instruction` dispatch with adversarial account vectors.
- `fuzz_retdata_w24`: mutation fuzzing of `ASR24V01` return-data parsing (`PairForestTerminalResult24::decode`), binding-hash and sequence-overflow checks mirroring `verify_return_data_w24`, `IncrementalMerkleTree24::{decode, validate, append_one}`, and lane derivation helpers.
- `fuzz_b3_pair_leaf`: differential and invariant fuzzer for `V2-PIN-5` Option B3 pair-leaf compression (`PAIR_LEAF_COMPRESSION_TWEAK = 0x4153_1006`, explicit second-slot occupancy bit in lane 22, zero-commitment acceptance with `delta = 0`, domain separation from `merkle_node_compress_24`), `PairLeafWitness24`, Faerie Gold D1 parallel output-salt squeezes (`0x4153_0007`, `0x4153_0008`), `AS2D` v2 `derive_deposit_salt_24` (`0x4153_0006`), zero-value change commitments, and `IncrementalMerkleTree24::append_one`.

All five targets compile with `opt-level = 3` and `overflow-checks = true` under Rust `1.94.1`, and run inside capped `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` scopes. Historical `V2-PIN-2` JSON reports remain in `results/`; `V2-PIN-5R` reports live in `results-pin5r/`.

## Running

```bash
V2_TREE=/path/to/v2-pin-5r-repo-root \
WORK_DIR=/path/to/scratch-fuzz-dir \
CORPUS_DIR=/path/to/wire-fixtures \
OUT_DIR=/path/to/scratch-fuzz-dir/results-pin5r \
EXECS=10000000 \
MAX_SECS=1800 \
bash docs/v2-128/fuzz/run_fuzz.sh
```
