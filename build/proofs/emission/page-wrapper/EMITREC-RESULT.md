overlay no (0 files inserted/patched/overlaid in aspis-wallet tree), recipe complete in the branch yes (repaired under evidence/wrap-emission-20261206/recipe/), fresh-clone emission byte-identical no raw / yes normalized (differs ONLY in 45 Source: doc-comment path-prefix lines; 0 code differences)

# GM-EmitRec: WrapAspis Translation Reproducibility Audit & Repair

## 1. Exact Input (`$W_ORIG/src` vs clean `280434a9ef7b05f70822228eb99cf8a09c19cb4e`)
- Branch / commit: `archive` `wip/demo-wallet-wrap` at `280434a9ef7b05f70822228eb99cf8a09c19cb4e`.
- Crate / flags: `crates/aspis-wallet/Cargo.toml` (standalone `[workspace]`), `--locked --offline --release --lib --jobs 1 --features release-quick`, `--rustc-arg=--cfg=target_arch="wasm32"`, `--rustc-arg=-Aexplicit_builtin_cfgs_in_flags`.
- File-by-file diff of all 4,319 files in `$W_ORIG/src` (`project-offloads/codex-pv-gm-wrapper2-20261206/src`) against clean `280434a9ef7`:
  - **Inserted / generated / overlaid files**: `0` (no synthetic extraction-roots module, no patched `lib.rs`, no temp manifest, no copied tools crate).
  - **Modified files**: `1` — `demo-solflare-browser/Cargo.lock` (`d16ad59ed51d` vs `8eff29f61e83`), outside `crates/aspis-wallet`'s standalone workspace and unused by Charon.
  - **Omitted directories**: `$W_ORIG/src` was a subset checkout (`Cargo.toml`, `Cargo.lock`, `crates/`, `demo-solflare-browser/`, `programs/`, `xtask/`, `audit/poseidon-pair-probe/`, `docs/research/v8-r0-zk-20261009/`), omitting unrelated `docs/`, `evidence/`, etc. Every file in `crates/` and `programs/` was byte-identical to `280434a9ef7`.

## 2. Exact Commands & Prior Gap (Now Repaired)
- Prior state in branch: `evidence/wrap-emission-20261206/RECEIPTS.md` recorded the base Charon/Aeneas commands, env, and hashes, but **omitted the 17 `--opaque` type arguments** and **omitted the driving script** (`run_emit.py` existed only on `BUILD_USER@BUILD_HOST`).
- Pinned toolchain (`$OFFLOADS/codex-pc-prov-p4x-20261110/PCWH_T004_out/bin`, `RUSTUP_TOOLCHAIN=nightly-2026-09-17`, `rustc 1.100.0-nightly (923c95cdf 2026-09-16)`):
  - Charon `454586e9b770231e66d2062993e632dfc06463e2`: `charon` `57aa2359...`, `charon-driver` `6a6552bc...`
  - Aeneas `0d21a9ec7bbbb110110cacc14464a47fd71c8705`: `aeneas` `230ee9f0...`
  - Minirust `c0b555e5b15accc6c1366b1d911a1bfd49c3d9d0`
- Repaired files added under `evidence/wrap-emission-20261206/recipe/`: `emit.sh` (all paths via env vars, verifies binary hashes and `Cargo.lock`, includes all 17 `--opaque` + 3 `--include` + 5 `--start-from` args), `TOOLCHAIN.txt`, `OVERLAY.md`.

## 3. Hand-Wired Files Audit (`WrapAspis/{TypesExternal,FunsExternal}.lean`)
- `TypesExternal.lean` (59 lines, fills 14/14 template holes):
  - **2 opaque type axioms (ASSUMED)**: `core.sync.atomic.private.Align4` (L19-20), `core.sync.atomic.Atomic` (L22-23).
  - **1 cross-disambiguator `abbrev` (ASSUMED same `getrandom 0.3.4`)**: `getrandom_2.error.Error := getrandom_1.error.Error` (L25-26).
  - **11 pure `abbrev` re-exports** to `ProverAspis.*` (L28-59).
- `FunsExternal.lean` (293 lines, fills 16/16 template holes):
  - **4 opaque function axioms (ASSUMED)**: `core.sync.atomic.AtomicU32Align4U32.{load, fetch_add, store, new}` (L155-181).
  - **2 direct imports** from `ProverAspis.FunsExternal` (L185-187): `aspis_prover.host_hashv`, `OsEntropy::fill` (opaque axioms in `ProverAspis`).
  - **10 forwarding `def`s** to `ProverAspis.*` (L189-293) via structural bijections in `WrapAspis.Bridge` (L24-151).
  - **Substantive assumptions beyond pure re-export**:
    1. `WrapAspis.Bridge.toProverDigest` (L115-120) synthesizes `digest_into := fun self parts _ => dg.digest self parts` because Charon pruned unused `digest_into` from `WrapAspis.aspis_core.digest.Digest32`; matches Rust default `crates/aspis-core/src/digest.rs:13-15` (neither `ProgressDigest` nor `HostSha256` overrides it), but assumes any quantified `H` uses the default.
    2. Cross-emission identity: assumes prover/statement/core crates at `280434a9ef7` match `ProverAspis` (`client-quick` / `pin-20261202-v2`).

## 4. Fresh-Clone Proof on `BUILD_USER@BUILD_HOST`
- New empty work dir: `$OFFLOADS/codex-pv-gm-emitrec-20261206` (clean `280434a9ef7` tree + `recipe/emit.sh`, nothing else from `$OFFLOADS` except `PCWH_T004_out/bin`).
- Scope: `STREAMB_CAP_G=8 ~/streamb-slots/turn.sh`, `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `TasksMax=256`.
- Receipts: overall exit `0`, wall `4:11.61`, peak RSS `726,988 KiB`, cgroup peak `1,015,898,112 B`, swap `0`, `oom=0` (`charon`: exit `0`, `4:09.77`, `726,988 KiB`, swap `0`; `aeneas`: exit `0`, `0:01.67`, `146,432 KiB`, swap `0`; `LLBC_HAS_ERRORS=False`, `LLBC_SHA256=ba9ca0b53ae7`).
- Comparison vs committed `evidence/wrap-emission-20261206/WrapAspis/*.lean`:
  - Raw byte-identical: **no** — `Funs.lean` (5 lines), `Types.lean` (17 lines), `FunsExternal_Template.lean` (12 lines), `TypesExternal_Template.lean` (11 lines) differ ONLY in `Source:` doc-comment prefixes (`<SOURCE_TREE>/...` vs `<HOME>/project-offloads/codex-pv-gm-wrapper2-20261206/src/...`, caused by reversed `--remap-path-prefix` flag order in the original host `run_emit.py`, fixed in `recipe/emit.sh`).
  - After normalizing that doc-comment prefix: **100% byte-identical** across all 4 files (0 code, type, function, attribute, or line-number differences).
