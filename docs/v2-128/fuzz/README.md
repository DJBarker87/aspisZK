# Aspis V2 fuzz harnesses

This directory holds four standalone optimised Rust fuzz targets for Aspis V2. None of them modify the target V2 source tree or any V1 file. Instead, `run_fuzz.sh` generates a thin Cargo manifest inside a scratch directory pointing path dependencies at `V2_TREE/source/{crates,programs}`. Re-running all four targets against a future pin (such as `V2-PIN-3`) requires changing only `V2_TREE` and `CORPUS_DIR`.

## Targets

- `fuzz_field_fg`: differential fuzzing of quintic `F = M31[X]/(X^5 - X - 6)` and decic `G = F[Y]/(Y^2 + 1)` arithmetic against an independent schoolbook `i128` reference, plus canonical byte decoding, field inverses, circle-point membership, dot-product kernels, and nonzero gamma samplers.
- `fuzz_wire_w24`: mutation and structure-aware fuzzing of the 65,372-byte width-24 proof wire format (`parse_shape_f5`, `canonical_scan_f5`, `row_shape_f5`, `parse_record_f5`, `decode_f_slice`, `wide_round_f5`, `checked_geometry_f5`, `read_state_f5`, `PreparedF5W24::from_proof`, and `verify_unobserved`) cross-checked against an independent mirror of the 41-frame sequential reader in `docs/v2-128/lean/P9/Wire.lean`.
- `fuzz_pool_w24`: mutation and structure-aware fuzzing of `AS2I`, `AS2D` (0..=512 B encrypted-note payload), `AS2C`, and `ASQ2` instruction-data codecs, round-trips, `PairForestTerminalRequest24`, `PaymentPublic24`, lane/checkpoint decoders, and top-level `aspis_pool::processor::process_instruction` dispatch with adversarial account vectors.
- `fuzz_retdata_w24`: mutation fuzzing of `ASR24V01` return-data parsing (`PairForestTerminalResult24::decode`), binding-hash and sequence-overflow checks mirroring `verify_return_data_w24`, `IncrementalMerkleTree24::{decode, validate, append_one}`, and lane derivation helpers.

All four targets compile with `opt-level = 3` and `overflow-checks = true` under Rust `1.94.1`, and run inside capped `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` scopes.

## Running

```bash
V2_TREE=/path/to/reconstructed-v2-tree \
WORK_DIR=/path/to/scratch-fuzz-dir \
CORPUS_DIR=/path/to/wire-fixtures \
EXECS=10000000 \
MAX_SECS=1800 \
bash docs/v2-128/fuzz/run_fuzz.sh
```
