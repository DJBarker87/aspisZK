# WrapD Charon + Aeneas Translation Receipts (2026-12-07)

- **Source commit**: `cf78a80c7ce892a0ef0187e4b1ecf644d1e76844` (`archive wip/demo-wallet-wrap`, branch `codex/demo-wallet-wrap-20261206`)
- **Host / scope**: `BUILD_USER@BUILD_HOST`, fresh empty work dir `$W = project-offloads/codex-pv-wrapd-emit-20261207`, admitted via `STREAMB_CAP_G=8 ~/streamb-slots/turn.sh`, `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `TasksMax=256`, clean `git archive` checkout (0 overlay files).
- **Pinned translator binaries**: `nightly-2026-09-17` (`rustc 1.100.0-nightly 923c95cdf`), `charon 454586e9` (`57aa2359bb3e...`), `charon-driver` (`6a6552bce70d...`), `aeneas 0d21a9ec` (`230ee9f0c490...`).

## Emission Comparison & Timings (first emission, wallet commit `cf78a80c7ce`)

| Run | Target (`llbc target_information`) | Tool | Exit | Wall | Peak RSS (KiB) | Cgroup Peak (B) | Swap | OOM | LLBC `has_errors` | LLBC SHA-256 (16) |
|---|---|---|---:|---:|---:|---:|---:|---:|---|---|
| Flag form (`recipe/emit.sh`) | `x86_64-unknown-linux-gnu` (`ptr=8`) + `--cfg=target_arch="wasm32"` | Charon | 0 | 3:02.05 | 726,768 | 1,053,315,072 | 0 | 0 | `False` | `6d9a9fb5f70d6414` |
| Flag form (`recipe/emit.sh`) | — | Aeneas | 0 | 0:00.76 | 128,128 | (same scope) | 0 | 0 | — | — |
| Real wasm32 (`recipe/emit_wasm32.sh`) | `wasm32-unknown-unknown` (`ptr=4`, `binary_format=Wasm`) + `-Z build-std=std,panic_unwind` | Charon | 0 | 3:31.57 | 931,780 | 1,317,244,928 | 0 | 0 | `False` | `4bfbd025d7b92350` |
| Real wasm32 (`recipe/emit_wasm32.sh`) | — | Aeneas | 0 | 0:00.78 | 128,128 | (same scope) | 0 | 0 | — | — |

## Emitted File Checksums (`diff -ru out-flag/raw/WrapD out-wasm32/raw/WrapD` = empty, 100% byte-identical)

| File | Bytes | Flag Form SHA-256 | Real `wasm32` SHA-256 | Identical? |
|---|---:|---|---|---|
| `WrapD/Funs.lean` | 13,702 | `ec0423f84b0fc6554e802454f59a025584f7afd892ac2d101b9902d909bb06ca` | `ec0423f84b0fc6554e802454f59a025584f7afd892ac2d101b9902d909bb06ca` | YES |
| `WrapD/Types.lean` | 11,288 | `2222aef3163fdce9cb573d11b34a945007d6ec2f2e4df7882365120a882284e8` | `2222aef3163fdce9cb573d11b34a945007d6ec2f2e4df7882365120a882284e8` | YES |
| `WrapD/FunsExternal_Template.lean` | 8,539 | `4f9386cf29ba194b3c9c2a6a2a0b206b8f5888a5c755a6f23e64385e4347a61a` | `4f9386cf29ba194b3c9c2a6a2a0b206b8f5888a5c755a6f23e64385e4347a61a` | YES |
| `WrapD/TypesExternal_Template.lean` | 5,920 | `ad259075860978f8a741c79ed8b3cf555cab7f22cd318ff4d7ce1f6327aae3fe` | `ad259075860978f8a741c79ed8b3cf555cab7f22cd318ff4d7ce1f6327aae3fe` | YES |

- **No atomic / no progress / no sink**: `grep -inE 'atomic|progress|sink' WrapD/{Funs,Types,FunsExternal_Template,TypesExternal_Template}.lean` → `0` hits.
- **Deterministic `<SOURCE_TREE>` prefix**: all crate `Source:` doc-comments use `<SOURCE_TREE>/...` (0 host user/path leaks).
- **`Cargo.lock` integrity**: `crates/aspis-wallet/Cargo.lock` verified byte-identical before and after both Charon runs.

## Re-run at the unified tree (commit `332138433a2`, 7 December 2026)

The package in `proofs/extracted/page-wrapper/WrapD/` was regenerated in place from `332138433a2` with the same recipe (`emit.sh` and `emit_wasm32.sh` in this folder, unmodified, no overlay). Reason: the committed files came from the earlier wallet commit, and 14 generated `Source:` comment lines (line numbers in `prover.rs`, and the path of `z9e.rs`) differ at the unified tree, so a fresh run would not have reproduced them byte for byte.

- **Source**: clean `git archive` of `332138433a2` as `SRC_DIR`, same pinned translator binaries (the scripts check their sha256), `Cargo.lock` unchanged during both runs.
- **Flag form** (`emit.sh`): exit 0, wall 3:06.54, peak RSS 726,516 KiB, swap 0. **Real `wasm32`** (`emit_wasm32.sh`): exit 0, wall 3:41.03, peak RSS 932,076 KiB, swap 0. Both under `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`. Both LLBC `has_errors=False`.
- **Flag form and real `wasm32` output are byte-identical** in all 4 emitted files (the LLBC files differ, the Lean files do not).
- **Against the previously committed package**: 0 code differences; 14 changed lines, every one a `Source:` line inside a `/- ... -/` comment (`Funs` 4, `Types` 5, `FunsExternal_Template` 4, `TypesExternal_Template` 1).
- `FunsExternal.lean` and `TypesExternal.lean` (hand-wired, not emitted) are unchanged.

| File | Bytes | SHA-256 now | SHA-256 before |
|---|---:|---|---|
| `WrapD/Funs.lean` | 13,702 | `7e63b1769e9a0b9b46884957ef064462f25a1e075b91db1bee6108b0ab3d2639` | `ec0423f84b0fc6554e802454f59a025584f7afd892ac2d101b9902d909bb06ca` |
| `WrapD/Types.lean` | 11,288 | `8de5ef112f1db334dd6fc4453ad8084ae2ce1a0a5dada71295f20ed18a038470` | `2222aef3163fdce9cb573d11b34a945007d6ec2f2e4df7882365120a882284e8` |
| `WrapD/FunsExternal_Template.lean` | 8,539 | `8af64c6f5477f193f340b42438d91cf683bbcc5a3184563717bb7fa985486a13` | `4f9386cf29ba194b3c9c2a6a2a0b206b8f5888a5c755a6f23e64385e4347a61a` |
| `WrapD/TypesExternal_Template.lean` | 5,911 | `3518df7caeee675dab29e31cc74716e8e5839e84232cef96ad6b84adda12c3d7` | `ad259075860978f8a741c79ed8b3cf555cab7f22cd318ff4d7ce1f6327aae3fe` |

The compiled objects of `WrapD.Types`, `WrapD.Funs` and everything that imports them were built from the earlier bytes; the release rebuild recompiles them (list in `build/proofs/selection/UNIFIED-CHANGES.md`). Nothing was recompiled for this change.
