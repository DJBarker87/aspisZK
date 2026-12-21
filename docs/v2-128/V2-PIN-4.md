> **Pin status (21 Dec 2026): V2-PIN-4 CANDIDATE (not promoted; owner decides at 07:00 UTC).** `V2-PIN-4` implements Option D1 (`B1_packed`) of [SALT-OPTIONS.md](SALT-OPTIONS.md) on top of frozen `V2-PIN-3` ([V2-PIN-3.md](V2-PIN-3.md), [PIN3-FIX.md](PIN3-FIX.md)): recipient and change salts are derived from parallel two-block domain-separated Poseidon2-24 squeezes in Blocks `29` and `32` (`s = T[10..14] || T[0..6]`), removing `RECIPIENT_SALT_OFFSET_24` and reducing `S2_INACTIVE_MASKS` from `14` to `13`. It pins the candidate verifier SBF v3 ELF (`ac8ac849...`, `1,777,096` bytes), the unchanged Pool SBF v3 ELF (`f1eb3289...`, `505,312` bytes, byte-identical to `V2-PIN-3`), and all three strict Aeneas Lean extractions (`AspisV2/Funs.lean` `ece31aa1...`, `AspisV2Prover/Funs.lean` `24c8e54d...`, and `AspisV2Pool/Funs.lean` `d9243c1d...`, byte-identical to `V2-PIN-3`). All frozen `V2-PIN-1` (`170` files), `V2-PIN-2` (`26` files), and `V2-PIN-3` (`pin3/*` and `v2-pin3-evidence/*`, `32` files) manifests and scripts remain untouched (`FAERIE-V2.md` is updated to document Option D1).

# Aspis V2-PIN-4 candidate: Option D1 parallel salt squeezes, measurements, invalidation map and artefact pin

This candidate pins the Aspis V2 Circle STARK payment verifier (`programs/r1-cost-probe`), width-24 Pool (`programs/aspis-pool`) and host prover (`crates/aspis-r1-cost-probe`) under Option D1 (`B1_packed`) of [SALT-OPTIONS.md](SALT-OPTIONS.md) and the updated specification in [FAERIE-V2.md](FAERIE-V2.md). Every modified source file reconstructs deterministically from pinned base Git commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` through [pin4/prepare_v2_pin4.sh](pin4/prepare_v2_pin4.sh) (unified verifier and Pool tree) and [pin4/prepare_v2_pin4_prover.sh](pin4/prepare_v2_pin4_prover.sh) (prover tree), layering [pin4/faerie_v2_pin4.py](pin4/faerie_v2_pin4.py) directly on top of `pin3/prepare_v2_pin3*.sh`. Both SBF v3 ELFs rebuild byte-identically from a clean target directory (`ac8ac8494451d6fe5b600a7bb4bb6d621ebc33f183c1667576cd6b981e525fc0` for the verifier and `f1eb3289fa208abe5e587cad3df4109bcd1fa1959c87d2cf4f0dce578fa5db4f` for the Pool). `V2-PIN-4` leaves `programs/aspis-pool/`, `pair_forest_accounts.rs`, and `f5w24_types.rs` untouched, so both the Pool SBF v3 ELF and all four `AspisV2Pool` Aeneas Lean modules match frozen `V2-PIN-3` byte-for-byte.

Target not yet established. The objective is more than `128` bits of classical attack-work security without grinding and at most `1,300,000` compute units (CU) for verification and pool settlement in one Solana transaction after proof staging. In the exact-field model of [PROOF128.md](PROOF128.md) every STARK and interactive oracle proof term exceeds `128` bits and their sum gives `133.546341` bits per submission without grinding, SHA-256 binding sits at the generic `2^128` birthday scale, the single-proof statistical distance bound recomputed in [pin4/zk128_pin4.py](pin4/zk128_pin4.py) remains below `2^(-130.9998)` at `Q <= 2^96` external random-oracle queries, and the rational campaign privacy bound certified in [pin4/rank_cert_pin4.py](pin4/rank_cert_pin4.py) at `n = k = p = 2^20`, `Q = 2^96` remains `130.242762` bits. Establishing the contract for the compiled on-chain path still requires re-proving verifier acceptance refinement (`AspisV2/Funs.lean` `ece31aa1...`), re-proving prover refinement (`AspisV2Prover/Funs.lean` `24c8e54d...`), regenerating the Lean `215`-active-row rank certificates and re-porting the invalidated `model/`, `model4/`, `priv3/`, and `funds5p/` modules listed in Section 7, formally establishing the salt-uniqueness reduction under the named standard assumptions `SaltFamilyCR_24` and `NullifierHashCR_24`, proving a multi-submission campaign soundness bound over shared hash logs, enforcing cross-call entropy freshness in production wallets, and proving correspondence across the Solana runtime, SBF compiler, and settlement boundary.

Throughout this document we label quantities as **measured** (observed directly from compiler, extractor, Lean, host benchmark, wallet, or signed LiteSVM execution on `BUILD_HOST`), **estimated** (derived from measured CU slopes), or **proved** (established by direct source inspection, exact `GF(2^31 - 1)` elimination and right-inverse checks, exact rational arithmetic, or existing theorem citations).

## 1. Summary of `V2-PIN-4` changes relative to `V2-PIN-3`

`V2-PIN-4` closes the recipient-side change-salt recovery leak in `V2-PIN-3` without altering proof length (`65,372` bytes), sumcheck degree (`27`), `THETA_LANES_W24 = 33`, `COLS = 30`, `AS2D` v2 deposit derivation, the Pool program, or the single-transaction verification-plus-settlement contract.

1. **Parallel two-block domain-separated output-salt squeezes (Option D1).** From the nullifier sponge final state `S = derive_nullifier_state_24(nk, s_in)` at Block `26` row `427`, Block `29` (`Always`) computes `T_chg = permute24(S + [DOMAIN_CHANGE_SALT, 0^23])` with `DOMAIN_CHANGE_SALT = M31(0x4153_0007)` and Block `32` (`PrivateTransfer` only; dummy zero permutation on withdrawal) computes `T_rec = permute24(S + [DOMAIN_RECIPIENT_SALT, 0^23])` with `DOMAIN_RECIPIENT_SALT = M31(0x4153_0008)`. Both output salts extract the ten rate lanes `T[10..14] || T[0..6]`, removing `RECIPIENT_SALT_OFFSET_24` and all additive offset arithmetic.
2. **Copy schedule, patterns and terminal equations.** The compiled width-24 copy schedule moves from `139` to `141` links (`282` endpoints, tags `0x4400_0000..0x4400_008c`), drops Patterns `13` (`14..18`) and `14` (`18..24`) by reusing Patterns `5` (`10..14`) and `6` (`0..6`) (`COPY_PATTERNS_24_COUNT`: `16 -> 14`, with Pattern `13` = `[9]` for the two row-`1019` sentinel links), increases copy-active rows from `211` to `215` (`+4`: rows `464, 475, 512, 523`; `|H| = 809`), keeps `N_GL = 32` and `N_GPL = 51`, and shrinks `S2_INACTIVE_MASKS` from `14` to `13` unique masks (`f5w24_weights.rs`). `f5w24_terminal.rs::add_schedule_lanes_24` removes Block `29` (always) and Block `32` (on private transfer) from the zero-initial dummy selector `fixed`, zeroes their absorb rows, and subtracts `DOMAIN_CHANGE_SALT` / `DOMAIN_RECIPIENT_SALT` on absorb lane `0` without adding any packed semantic lane.
3. **Domain separation and adapter bindings.** `f5w24_format.rs` updates `MAGIC` from `ASPIS5FG` to `ASPIS5F4` and `DOMAIN_TAG` from `v2-f5h-a2t-gaff-b21-q21-fg` (`26` bytes) to `v2-f5h-a2t-gaff-b21-q21-fg4` (`27` bytes; fits inside the `96`-byte transcript header buffer). `r1_pool_adapter_w24.rs` updates `PROFILE_BINDING` to `a76c58256431fa209afaf1d748f76935b4ad511eb6be68618e31d5b9d802ac54` and `RELEASE_BINDING` to `24b80457b2130ec778fa249cd176b78b9fe32cb776c243f3041492a8973191e5`.
4. **Unchanged Pool program.** Neither `programs/aspis-pool/` nor `pair_forest_accounts.rs` nor `f5w24_types.rs` is edited, and every Pool-imported item in `poseidon24.rs` sits above the Option D1 output-salt functions. Consequently `aspis_pool.so` (`f1eb3289...`) and the entire `AspisV2Pool` extraction (`d9243c1d...`) remain byte-identical to `V2-PIN-3`.

## 2. Pinned toolchains, overlay chain and artefact hashes

[pin4/prepare_v2_pin4.sh](pin4/prepare_v2_pin4.sh) reconstructs the unified verifier and Pool tree from base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` by running `pin3/prepare_v2_pin3.sh` followed by `pin4/faerie_v2_pin4.py --mode verifier-pool`, verified against [pin4/pin4-sources.sha256](pin4/pin4-sources.sha256) (`8` modified files). [pin4/prepare_v2_pin4_prover.sh](pin4/prepare_v2_pin4_prover.sh) runs `pin3/prepare_v2_pin3_prover.sh` followed by `pin4/faerie_v2_pin4.py --mode prover`, verified against [pin4/pin4-prover-sources.sha256](pin4/pin4-prover-sources.sha256) (`7` modified files).

All compiler, translator and Lean tool versions match `V2-PIN-1`, `V2-PIN-2`, and `V2-PIN-3` identically ([pin4/versions.txt](pin4/versions.txt) and `extract/tools.sha256`): host Rust `1.94.1`, Charon Rust `nightly-2026-09-17` (`rustc 1.100.0-nightly 923c95cdf`), Solana `cargo-build-sbf 2.3.0` (`--tools-version v1.57 --arch v3`), Charon `0.1.315`, Aeneas `0d21a9ec7bbbb110110cacc14464a47fd71c8705` (`Aeneas.olean` `1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608`), Lean `4.36.0-rc2` (`b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`) and Mathlib `9d581dfff2e41de989072ea63abf3daf69311520`.

| Artefact | Size or count | SHA-256 | Status |
|---|---|---|---|
| **Verifier SBF v3 ELF (`aspis_r1_cost_probe_program.so`)** | `1,777,096` bytes (`-19,000` B vs `V2-PIN-3`, `0` stack diagnostics, clean rebuild byte-identical) | `ac8ac8494451d6fe5b600a7bb4bb6d621ebc33f183c1667576cd6b981e525fc0` | **CANDIDATE (`V2-PIN-4`)** |
| **Pool SBF v3 ELF (`aspis_pool.so`)** | `505,312` bytes (`--features v7-pair-forest-one-tx-candidate,r1-split-checkpoint`, `0` diagnostics) | `f1eb3289fa208abe5e587cad3df4109bcd1fa1959c87d2cf4f0dce578fa5db4f` | **BYTE-IDENTICAL to `V2-PIN-3`** |
| Rejected prior Verifier ELFs (`V2-PIN-3`, pre-D1, `V2-PIN-1/2`) | `1,796,096` / `1,796,032` / `1,751,744` B | `682fb573...` / `98a4206a...` / `86bd5702...` | **REJECTED by `pin_check4.sh`** |
| Unified verifier/Pool source tree (`AspisV2Pin4` / `AspisV2PoolPin4`) | `850` files | `6f16522bf9ed5cee04cefc7a1de3c964ac653f3e41ff51ba19b42073ca2e8bc7` | **PINNED (`V2-PIN-4`)** |
| Prover source tree (`AspisV2ProverPin4`) | `856` files | `fd948169240098dac9d2f19c997586bf533f9a06fd0dcc2c8e23848e8a52a19e` | **PINNED (`V2-PIN-4`)** |
| Verifier normalised LLBC (`AspisV2`) | `1,560` decls (`-2` vs `V2-PIN-3`, `has_errors = false`) | `979a4b1239f30b749a65845c74311d0581c9de5d507c16626f3804055bc773ad` | **PINNED (`V2-PIN-4`)** |
| Prover normalised LLBC (`AspisV2Prover`) | `1,012` decls (`-5` vs `V2-PIN-3`, `has_errors = false`) | `bf9833e912cb9274ce5dda3aff34fe18666bab0b8d8d8ebe3ff080ade5643a6f` | **PINNED (`V2-PIN-4`)** |
| Pool normalised LLBC (`AspisV2Pool`) | `1,263` decls (`has_errors = false`) | `39784f6faa8cc32d03c2c5ac1f59f973bdac27963088522d1c5b9a12543b41b4` | **BYTE-IDENTICAL to `V2-PIN-3`** |
| `AspisV2/Funs.lean` / `Types.lean` | `0` Aeneas errors, `0` Lean errors, `0` `sorry`/`axiom`/`opaque` | `ece31aa1dabcbffbe76ab0d0c71d6b5d830b418220e7f7018aa9623fa4efc345` / `b4a3a898a620c03dd0c6356477b3896eb58d5735852664dc5458c461bf81e35b` | **PINNED (`V2-PIN-4`)** |
| `AspisV2/{Funs,Types}External_Template.lean` | `0` Lean errors (`6` `Aspis` boundaries) | `55183fd49641edf1f4a36ee6ec2d7c0548d9fb0b4ceffaf8b793ae3399c96181` / `0319aaf1b8ec5368ebb24de525da05a86fb966e625acd8eb0d9086592c6c8910` | **BYTE-IDENTICAL to `V2-PIN-1..3`** |
| `AspisV2Prover/Funs.lean` / `Types.lean` | `0` Aeneas errors, `0` Lean errors, `0` `sorry`/`axiom`/`opaque` | `24c8e54d353c2e7e00a85a01483d20f5649b6cf78c7fa3b72bf777cd3b6d8a62` / `2be76e5d5c1471dc33688a5d6cce1b21fd8c58cf56f233456d384b2f758d8e73` | **PINNED (`V2-PIN-4`)** |
| `AspisV2Prover/{Funs,Types}External_Template.lean` | `0` Lean errors (`3` `Aspis` boundaries) | `1a966f92c9c22d27405300a8d9ebf04f93675df4bba909cf2702f917f91cf849` / `42943cc4254bd00249c0633ae5a207084c28c2cf24ddd699294c4f712f33633c` | **BYTE-IDENTICAL to `V2-PIN-3`** |
| `AspisV2Pool/Funs.lean` / `Types.lean` | `0` Aeneas errors, `0` Lean errors, `0` `sorry`/`axiom`/`opaque` | `d9243c1dbb4f67a72006484001a8dbcadd8703699c7f9f5c365ab216f0993df7` / `a62b7fca6646c26071567ba1cc005f2f18b94a0bd6d6bdbb2e74d3a5130098f3` | **BYTE-IDENTICAL to `V2-PIN-3`** |
| `AspisV2Pool/{Funs,Types}External_Template.lean` | `0` Lean errors (`9` `Aspis` boundaries) | `ec2903ec8c2f5a234c9293dd86a10b345f49b9b4c280b5f6e19b15d146305717` / `35a52c2ffa51af11791d917a487cb85fa2097fc10ac9af09e4a0d7e062b6f6f4` | **BYTE-IDENTICAL to `V2-PIN-2/3`** |
| Native proof fixtures (`v2_record_fixture`, `65,372` B, `672/672` mutations) | `withdrawal` / `transfer` | `c22a6f19235bf312bda2959573bc6eb48c255593a2fe83f201c7494d4dedf734` / `e0d9cd607778af282426f0e37842780fdb65f682f42664d3b4f0571ec5faebad` | **PINNED ([pin4/pin4-fixtures.tsv](pin4/pin4-fixtures.tsv))** |

## 3. Strict Charon, Aeneas and Lean `4.36.0-rc2` extractions (all three targets)

We ran [pin4/emit_v2_pin4.sh](pin4/emit_v2_pin4.sh) on `BUILD_HOST` for all three targets (`verifier`, `prover`, `pool`) from fresh trees reconstructed from base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, with every step inside its own `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` cgroup (`-j3`, zero swap, `ASPIS_TOOL_HASHES=check`). Every target compiled through Charon (`has_errors = false`), Aeneas (`-abort-on-error`, `0` errors), and Lean `4.36.0-rc2` (`0` errors across all four modules, `0` `sorry`, `0` `axiom`, `0` `opaque`). Full receipts appear in [pin4/pin4-extract-runs.tsv](pin4/pin4-extract-runs.tsv), [pin4/pin4-verifier-boundaries.txt](pin4/pin4-verifier-boundaries.txt), [pin4/pin4-prover-boundaries.txt](pin4/pin4-prover-boundaries.txt), and [pin4/pin4-pool-boundaries.txt](pin4/pin4-pool-boundaries.txt).

| Target (`namespace`) | Charon wall (s) / RSS (KiB) | Aeneas wall (s) / RSS (KiB) | Lean `Funs.lean` wall (s) / RSS (KiB) | Exit / Swaps | `Aspis` boundaries |
|---|---|---|---|---|---|
| `verifier` (`AspisV2`) | `57.84` / `694,524` (`1,560` decls) | `532.13` / `4,527,832` | `83.47` / `4,235,528` | `0` / `0` | `6` (byte-identical to `V2-PIN-1..3`) |
| `prover` (`AspisV2Prover`) | `79.12` / `829,632` (`1,012` decls) | `528.35` / `3,963,460` | `52.43` / `3,521,632` | `0` / `0` | `3` (byte-identical to `V2-PIN-3`) |
| `pool` (`AspisV2Pool`) | `85.33` / `823,712` (`1,263` decls) | `322.10` / `4,061,004` | `22.77` / `2,465,744` | `0` / `0` | `9` (byte-identical to `V2-PIN-2/3`) |

## 4. Exact `GF(2^31 - 1)` masking rank certificates, privacy figure and host prover timing

1. **Exact Gaussian elimination and source-layout verification (**proved** by [pin4/zk128_pin4.py](pin4/zk128_pin4.py), `0.33` s, `123,696` KiB RSS, [v2_pin4_rank_certificate.json](v2-pin4-evidence/v2_pin4_rank_certificate.json)).** Direct inspection of the reconstructed `V2-PIN-4` source confirms `141` copy links (`282` endpoints), `14` patterns, `215` active rows, `809` inactive rows (`|H| = 809`, down `4` from `813`), `|B| = 220` common free base rows, `|S| = 744` spare `D` columns, `S2_INACTIVE_MASKS = 13` (down `1` from `14`), `8,246` relation-free base draws at `row < 1023`, and `8,273` total free base cells including row `1023`. Compiled Rust elimination over `GF(2^31 - 1)` certifies full rank on all three minors (`trace = 119/119`, `helper = 209/209`, `D = 319/319`).
2. **Exact right-inverse certificates (`PIN3-RANK` method) and campaign privacy bound (**proved** by [pin4/rank_cert_pin4.py](pin4/rank_cert_pin4.py), [pin4/pin4-matrices.txt](pin4/pin4-matrices.txt), [v2_pin4_rank_right_inverse_certificate.json](v2-pin4-evidence/v2_pin4_rank_right_inverse_certificate.json)).** Reusing `p11_minor.py` and `p11_inverse.rs` from `PIN3-RANK.md`, we computed explicit right inverses `R` over `GF(2^31 - 1)` for all four `PIN3-RANK` matrices and verified all `167,884` entries of `A * R = I mod (2^31 - 1)`:
   - `Mask` (`92 x 744`, certified rank **`91`**): `8,281` entries verified, matrix SHA-256 `4a35bf2e48645e65ea954216933862d5072ddc66585f587fafc0ce538cddbdf3`, certificate SHA-256 `dd1a6c3a9126b2053783df54f80baab54d2d3ae781ebd43d2321a13b79cb4c67`;
   - `D` (`416 x 744`, certified rank **`319`**): `101,761` entries verified, matrix SHA-256 `2ab9393f495c84aff2817e096e1c05fd6fb3b315be6c75d3d47baec7dd012c33`, certificate SHA-256 `e3603db8147fed63d5995d30768b66e9c3f8c5ce5907a2cfa5ad6decb8f1ad7a`;
   - `Helper` (`254 x 809`, certified rank **`209`**): `43,681` entries verified, matrix SHA-256 `fc2fbd6f2ad6c4906022cb9dc7aa97c150a4d2a09e7842b20a738e6fe74c9244`, certificate SHA-256 `e18eeae50e3364fefcea7352a5aa2996964506bb8c9525addf5052b257e34f10`;
   - `Trace` (`119 x 220`, certified rank **`119`**): `14,161` entries verified, matrix SHA-256 `d3773494d736f6593772e0225e72b7b9941a8f293b46c62092ff7df1a9889005`, certificate SHA-256 `207e5b539560996a9d3c850dd50bb75480fc49c4dff3044b5ff4083f59eac1ac` (byte-identical to `V2-PIN-3`).
   - **Privacy figure (**proved**):** Live field samples drop from `2,647` to `2,639`, total oracle calls stay `151,520,000`, single-proof statistical distance at `Q <= 2^96` remains **`130.999813` bits** (exact sampler; `106.504953` bits fresh seed), and the exact rational campaign privacy bound at `n = k = p = 2^20`, `Q = 2^96`, `free = 8,246` remains **`130.242761971634553` bits** (`620900 / 10^45 < D < 620901 / 10^45`, reduced fraction SHA-256 `9c08a45f5ad48fec5534ad40c6c75afbe2b0fd07e68cf3d9a5aefcf7a0ebd201`, identical to `V2-PIN-3`).
3. **Host prover timing (**measured** on `BUILD_HOST`, three interleaved trials per variant in capped `6G/8G` scopes, [v2_pin4_prover_timing.json](v2-pin4-evidence/v2_pin4_prover_timing.json)).** Comparing `v2_record_fixture` back-to-back against frozen `V2-PIN-3` on the same host:
   - `withdrawal`: median `5,964.08` ms (`V2-PIN-3`) vs `5,925.94` ms (`V2-PIN-4`), delta **`-0.64%`** (`prove_ms` median `5,029.36` ms);
   - `transfer`: median `6,005.83` ms (`V2-PIN-3`) vs `5,960.62` ms (`V2-PIN-4`), delta **`-0.75%`** (`prove_ms` median `5,046.83` ms).

## 5. Signed LiteSVM lifecycle, negative, mutation and worst-case CU measurements

All runtime suites ran in LiteSVM on `BUILD_HOST` with signature verification enabled, verification and settlement in one Solana transaction after proof staging, the strict `1,299,999`-CU budget, Pool ELF `f1eb3289...` and verifier ELF `ac8ac849...` inside `6G/8G` zero-swap scopes. Every proof is `65,372` bytes. No deployments or network transactions were performed.

### Peak CU by instruction type (**measured**, every instruction in one transaction below `1,300,000` CU)

| Instruction | Scope | Peak CU (measured) | Headroom below `1,300,000` | Source evidence |
|---|---|---:|---:|---|
| `AS2I` (initialise) | SPL all `10` PDAs prefunded, `decimals = 13` (genesis SPL `105,587`) | `135,031` | `+1,164,969` | [v2_pin4_worst_lifecycle_probes.json](v2-pin4-evidence/v2_pin4_worst_lifecycle_probes.json) |
| `AS2D` v2 (deposit) | SPL page rollover `127 -> 128` prefunded, `0` B and `512` B payload (genesis SPL `755,300`) | `762,843` | `+537,157` | [v2_pin4_worst_lifecycle_probes.json](v2-pin4-evidence/v2_pin4_worst_lifecycle_probes.json) |
| `AS2C` (checkpoint) | Prefunded checkpoint PDA, all `8` lanes at `2^20`, `seq = u64::MAX - 1` (genesis SPL `269,981`) | `272,224` | `+1,027,776` | [v2_pin4_worst_lifecycle_probes.json](v2-pin4-evidence/v2_pin4_worst_lifecycle_probes.json) |
| `ASQ2` (genesis matrix) | `SPL-withdrawal-fee37` from fresh genesis pool (empty proof cache) | `1,277,623` | `+22,377` | [v2_pin4_lifecycle_matrix.json](v2-pin4-evidence/v2_pin4_lifecycle_matrix.json) |
| `ASQ2` (worst-case search) | `pool_rol127_wc_max_odd_prefunded` (`[347, 347, 307]` siblings, `1,061` parents) | **`1,285,958`** | **`+14,042`** (`+14,041` below `1,299,999`) | [v2_worst_cu_pin4.json](v2-pin4-evidence/v2_worst_cu_pin4.json) |

### End-to-end genesis lifecycle and eight-payment matrix (**measured**, empty proof cache)

[pin4/v2_pin4_lifecycle_matrix.rs](pin4/v2_pin4_lifecycle_matrix.rs) (`38.41` s wall, `71,116` KiB RSS, `0` swaps, [v2_pin4_lifecycle_matrix.json](v2-pin4-evidence/v2_pin4_lifecycle_matrix.json)) creates both a native SOL pool (`AS2I = 93,090` CU, `9` `AS2D` v2 peak `750,542` CU, `AS2C_0 = 265,502` CU, `AS2C_1 = 267,028` CU) and an SPL pool (`AS2I = 105,587` CU, `9` `AS2D` v2 peak `755,300` CU, `AS2C_0 = 269,981` CU, `AS2C_1 = 267,058` CU) from empty accounts and settles all eight freshly proved `ASQ2` payments with verified `888`-byte `ASR24V01` return data, exact deltas, and replay rejection (`replay_unchanged = true`).

| Genesis payment case | Measured CU | Headroom below `1,300,000` | Tx bytes | Proof SHA-256 prefix | Return-data SHA-256 prefix |
|---|---:|---:|---:|---|---|
| `SPL-transfer-fee0` | `1,252,908` | `+47,092` | `1,461` | `da5adedcd65a` | `dab9f2d98909` |
| `SPL-transfer-fee37` | `1,264,248` | `+35,752` | `1,626` | `efcbc270cfeb` | `9ec453748d32` |
| `SPL-withdrawal-fee0` | `1,263,110` | `+36,890` | `1,626` | `dbc0e9b7d464` | `5f056decfbc0` |
| **`SPL-withdrawal-fee37`** | **`1,277,623`** | **`+22,377`** | **`1,659`** | `1231c7258f90` | `ad7cda7ffb96` |
| `SOL-transfer-fee0` | `1,254,503` | `+45,497` | `1,461` | `30a19ecadc77` | `4ba0f019b43d` |
| `SOL-transfer-fee37` | `1,256,242` | `+43,758` | `1,527` | `b207536b0269` | `8339a925f861` |
| `SOL-withdrawal-fee0` | `1,254,125` | `+45,875` | `1,527` | `e7d04641bd3f` | `d3dd528a8369` |
| `SOL-withdrawal-fee37` | `1,258,678` | `+41,322` | `1,560` | `df725169a326` | `0ea7ce5429e0` |

### Differential, fixture, negative, probe and mutation suites (**measured**)

1. **`f5h_diff` (`0.12` s, `2,640` KiB RSS, `0` swaps).** Passed all width-24 Poseidon2 KAT, quad AIR, dual-copy, inactive-balance, `1,024`-row vanishing and `H1`/`H2` checks, plus Option D1 negative tests covering recipient-chosen salt, duplicate output salt, legacy `V2-PIN-3` capacity+offset salt, single-cell perturbations on all `18` active salt, domain-absorb and sentinel cells (`427[0..24]`, `464[0]`, `512[0]`, `476[0]`, `524[0]`, `475[10,0]`, `523[10,0]`, `492[10]`, `508[0]`, `444[10]`, `460[0]`, `1019[0..4]`), and zero-lane-9 commitment rejection on spent and output sides.
2. **`v2_record_fixture` (`5.65` s withdrawal, `6.20` s transfer, `42,584` KiB RSS, `0` swaps).** Both `withdrawal` (`c22a6f19...`) and `transfer` (`e0d9cd60...`) passed on attempt `0` (`65,372` bytes, `round_ranks = [271, 1, 271]`, `joint_ranks = [319, 320, 510, 510]`, `base_trace_guard = 27x119`) with **`672/672` mutations rejected** on each.
3. **`f5w24_matrix` (`43.04` s, `66,484` KiB RSS, `0` swaps, [v2_pin4_f5w24_matrix.json](v2-pin4-evidence/v2_pin4_f5w24_matrix.json)).** All `8/8` cases passed below `1,299,999` CU (`SPL-transfer-fee0` `1,253,546`, `SPL-transfer-fee37` `1,266,247`, `SPL-withdrawal-fee0` `1,266,517`, `SPL-withdrawal-fee37` `1,278,629`, `SOL-transfer-fee0` `1,253,211`, `SOL-transfer-fee37` `1,250,880`, `SOL-withdrawal-fee0` `1,256,117`, `SOL-withdrawal-fee37` `1,257,044`; all `replay_unchanged = true`).
4. **`v2_pin4_negative` (`173/173` passed: `155` negative, `18` positive, `41.85` s, `41,204` KiB RSS, `0` swaps, [v2_pin4_negative.json](v2-pin4-evidence/v2_pin4_negative.json)).** Retains all `164` `V2-PIN-3` checks, adds `8` Option D1 negative tests (each confirming rejection and `state_unchanged = true`: Block `29` wrong domain tag, Block `32` wrong domain tag, broken Block `29` carry link `133`, broken Block `32` carry link `134`, legacy `V2-PIN-3` capacity+offset salt trace, nonzero Block `32` on withdrawal, `V2-PIN-3` `PROFILE_BINDING`/`RELEASE_BINDING` rejected on `ASQ2`, and `V2-PIN-3` proof magic `ASPIS5FG` rejected on `ASQ2`), and adds an on-chain `PrivateTransfer` positive control against the compiled `V2-PIN-4` verifier ELF (`asq2_d1_derived_salt_transfer_ok`, settling at `1,254,595` CU with verified fee payout, lane advance, and B1 marker creation).
5. **`v2_record_negative` (`61/61` passed, `20.91` s, `51,476` KiB RSS, `0` swaps, [v2_record_negative_pin4.json](v2-pin4-evidence/v2_record_negative_pin4.json)).** `55` negative rejections state unchanged; `6` positive controls peaking at `1,279,635` CU (`pool_rollover_boundary_ok`).
6. **`v2_pin4_probes worst` (`10/10` passed, `0.15` s, `31,424` KiB RSS, [v2_pin4_worst_lifecycle_probes.json](v2-pin4-evidence/v2_pin4_worst_lifecycle_probes.json)).** Identical CU to `V2-PIN-3` because `aspis_pool.so` is byte-identical (`AS2I = 135,031`, `AS2D = 762,843`, `AS2C = 272,224`).
7. **`run_mutations_pin4.py` (`57/57` mutants killed, `808.67` s, `538,328` KiB RSS, `0` swaps, [v2_pin4_mutations.json](v2-pin4-evidence/v2_pin4_mutations.json)).** Kills all `51` `V2-PIN-3` Pool mutants (`M01..M19` `19/19`, `R01..R15` `15/15`, `L01..L03` `3/3`, `FG01..FG14` `14/14`) plus `6/6` Option D1 verifier mutants, every one killed by its targeted test (`matched_expected = true` on all `6/6`): `D1V01_magic_accept_pin3` (accepts legacy `ASPIS5FG` magic in `f5w24_format.rs`, killed by `asq2_d1_pin3_magic_proof_rejected`), `D1V02_adapter_accept_pin3_bindings` (accepts both `V2-PIN-4` and `V2-PIN-3` `PROFILE_BINDING`/`RELEASE_BINDING` at both the request and registry-entry checks in `r1_pool_adapter_w24.rs`, killed by `asq2_d1_pin3_profile_release_binding_rejected`), `D1V03_terminal_drop_block29_change_salt_domain` (drops `DOMAIN_CHANGE_SALT` on Block `29` only in `f5w24_terminal.rs`, killed by `asq2_f1_first_spend_b1_marker_ok`), `D1V04_terminal_keep_block29_fixed` (keeps Block `29` inside `fixed` on withdrawal in `f5w24_terminal.rs`, killed by `asq2_f1_first_spend_b1_marker_ok`), `D1V05_terminal_drop_block32_recipient_salt_domain` (drops `DOMAIN_RECIPIENT_SALT` on Block `32` only in `f5w24_terminal.rs`, killed by the on-chain `PrivateTransfer` test `asq2_d1_derived_salt_transfer_ok`), and `D1V06_terminal_omit_block32_fixed_withdrawal` (omits `sel.high[32]` from `fixed` on withdrawal in `f5w24_terminal.rs`, killed by `asq2_f1_first_spend_b1_marker_ok`).

### Worst-case `ASQ2` CU search (`v2_worst_cu`, `1,500,000` trials/case, **measured** and **estimated** ceiling)

All `11/11` cases passed below `1,299,999` CU (`70.90` s, `68,120` KiB RSS, `0` swaps, [v2_worst_cu_pin4.json](v2-pin4-evidence/v2_worst_cu_pin4.json)). Deleting `RECIPIENT_SALT_OFFSET_24`, dropping two copy patterns (`16 -> 14`), and reducing `S2_INACTIVE_MASKS` (`14 -> 13`) saves `3,042` to `3,401` CU on every worst-case path relative to `V2-PIN-3`.

| Case (`SPL-withdrawal-fee37`, `65,372`-byte proof) | Parents / odd / swaps | `V2-PIN-3` CU | `V2-PIN-4` CU (measured) | Delta vs `V2-PIN-3` | Headroom below `1,299,999` |
|---|---:|---:|---:|---:|---:|
| `adapter_spl5_fixture` | `1,046 / 459 / 115` | `1,209,465` | `1,212,506` | `+3,041` | `+87,493` |
| `adapter_spl5_wc_min_odd` (`[347,347,307]`) | `1,061 / 439 / 123` | `1,217,020` | `1,213,730` | `-3,290` | `+86,269` |
| `adapter_spl5_wc_max_odd` (`[347,347,307]`) | `1,061 / 561 / 72` | `1,217,841` | `1,214,799` | `-3,042` | `+85,200` |
| `pool_spl5_fixture_normal` | `1,046 / 459 / 115` | `1,275,588` | `1,278,629` | `+3,041` | `+21,370` |
| `pool_spl5_wc_min_odd_normal` (`[347,347,307]`) | `1,061 / 439 / 123` | `1,283,143` | `1,279,853` | `-3,290` | `+20,146` |
| `pool_spl5_wc_max_odd_normal` (`[347,347,307]`) | `1,061 / 561 / 72` | `1,283,964` | `1,280,922` | `-3,042` | `+19,077` |
| `pool_spl5_wc_max_odd_prefunded` (`[347,347,307]`) | `1,061 / 561 / 72` | `1,287,900` | `1,284,858` | `-3,042` | `+15,141` |
| `pool_gen0_wc_max_odd_normal` (`0 -> 1` genesis) | `1,061 / 542 / 115` | `1,285,029` | `1,281,645` | `-3,384` | `+18,354` |
| `pool_gen0_wc_max_odd_prefunded` (`0 -> 1` + prefund) | `1,061 / 542 / 115` | `1,288,965` | `1,285,581` | `-3,384` | `+14,418` |
| `pool_rol127_wc_max_odd_normal` (`127 -> 128` rollover) | `1,061 / 544 / 96` | `1,285,423` | `1,282,022` | `-3,401` | `+17,977` |
| **`pool_rol127_wc_max_odd_prefunded` (heaviest path)** | **`1,061 / 544 / 96`** | **`1,289,359`** | **`1,285,958`** | **`-3,401`** | **`+14,041`** |

Applying the conservative analytical allowances from [V2-PIN.md](V2-PIN.md) (`455 * 9.5 = 4,323` CU for unreachable odd siblings, `<= 400` CU for Shell-sort movement, and `<= 1,300` CU for five extra SHA-256 query-scan blocks) gives an **estimated** analytical worst-case ceiling of **`1,291,981` CU** (`+8,018` CU headroom below `1,299,999` CU, compared with `+4,579` CU under `V2-PIN-3`).

## 6. Wallet, relayer and Faerie Gold attack suites (`docs/v2-128/wallet/`)

We updated `7` wallet source and test files under `docs/v2-128/wallet/` (`prepare_v2_wallet.sh`, `src/note_format_v2.rs`, `src/local_payment_v2.rs`, `service/src/bin/relayer_v2.rs`, `service/src/bin/setup_v2.rs`, `v2_wallet_e2e.py`, `v2_wallet_adversarial.py`) to chain `pin4/faerie_v2_pin4.py --mode prover`, derive salts via Option D1 `derive_output_salts_24` (with `NOTE_FORMAT_VERSION = "v2-pin4"`), pin the `V2-PIN-4` `PROFILE_BINDING` / `RELEASE_BINDING` and verifier ELF `ac8ac849...`, and test in `wallet/src/note_format_v2.rs::pin4_deposit_and_output_salts_follow_option_d1` that `chg_salt` and `rec_salt` match `extract_packed_salt_24(&derive_salt_state_from_nullifier_state_24(&nf_st, DOMAIN_*))`, differ from raw capacity `S[14..24]` and from each other, and do not satisfy the legacy `V2-PIN-3` `RECIPIENT_SALT_OFFSET_24` relation (`rec_salt != raw_cap + LEGACY_PIN3_OFFSET` and `rec_salt - chg_salt != LEGACY_PIN3_OFFSET`). No `ASNE` v2, `ASC8` v2, or `AS2D` v2 wire format changed.

All builds ran on `BUILD_HOST` with `rustc 1.94.1`, `wasm-bindgen 0.2.130`, `--offline`, release optimisation, `-j3`, `MemoryHigh=6G` / `MemoryMax=8G` / `MemorySwapMax=0`, and `RUSTFLAGS` path remapping (path-string audit confirmed `0` `/home/`, `0` `BUILD_USER`, and `0` workspace strings across all five newly built artefacts):

- `v2_browser_wallet_bg.wasm`: `1,702,366` bytes (`-202,217` B vs `V2-PIN-3`), SHA-256 `ee1c2931de6724d30886b8400ec1e4d146b35c8c0889f1bdae160838f47ebe9d` (`68.93` s, `601,648` KiB RSS, `0` swaps).
- `v2_browser_wallet.js`: `47,191` bytes, SHA-256 `c04898f7ec024f40fc0a233f606ea748a2dace749f0ec84f32a5038a962383d7`.
- `relayer_v2`: `2,177,912` bytes, SHA-256 `23070eac37c0746356b8be2f869e36307dfd6dbb436d7ca2e062c2810f2eaad8`.
- `cosigner_v2`: `1,169,136` bytes, SHA-256 `1d3e9401a73644d45033884b68bf1c2a518219af67370b4a9ecb5c12d2612b3d`.
- `setup_v2`: `1,097,592` bytes, SHA-256 `aea52a1e66d2d81cd14b61753e9d1f0e8a006908224cb260c8e6a5725c36ace1`.

| Wallet suite (**measured**, `6G/8G`, `0` swaps, LiteSVM `sigverify = true`) | Result | Wall (s) | Peak RSS (KiB) |
|---|---|---:|---:|
| Node unit suite (`dupnf`, `ordinary`, `poll-status`) | `14/14` PASS | — | — |
| `v2-browser-wallet --lib` (`cargo test --release --offline -j3`) | `13/13` PASS (Option D1 parallel squeeze & zero-`cm[9]` tests) | `82.83` | `542,256` |
| `v2-wallet-service --bin relayer_v2` (`cargo test --release --offline -j3`) | `12/12` PASS (`AS2D` v2, stale leaf, zero-`cm[9]`, legacy v1, `lane_id = 8`) | `47.48` | `458,604` |
| `v2_wallet_e2e.py` (split relayer + cosigner, Chrome WASM, [v2-wallet-e2e-evidence.json](wallet/v2-wallet-e2e-evidence.json)) | PASS (peak `1,272,215` CU on SPL withdraw fee37, `40/40` receipts clean, `176/176` txs clean, `0` leaks, `hasV1 = false`, SOL `4,084` / SPL `634` reconciled) | `231.64` | `97,168` |
| `v2_wallet_adversarial.py` (`D1`–`D9`, `W6`, Faerie Gold attacks, [v2-wallet-adversarial-evidence.json](wallet/v2-wallet-adversarial-evidence.json)) | PASS (`ADV-1a` `1,254,067` CU, `ADV-2a` `1,258,123` CU, `ADV-4a..4d` `HTTP 400`, `ADV-5b` legacy v1 rejected, `ADV-7b/7c` clean, `0` leaks, `0` attacker lamports gained) | `271.81` | `99,580` |
| `test_relayer_hardening.py` (`W1`–`W3`, `W6`, Chrome proofs) | PASS (`1,254,662` CU, `0` orphan lamports after `SIGKILL`, `[200, 409]` concurrent dup) | `31.85` | `97,240` |
| `test_r1_r6.py` (isolated fresh-sponsor `R1`, `R2`, `R4`, `R6`) | PASS (`[200, 429x3]`, `[200, 429x2]`, `0o700`, `413`/`400`) | `15.45` | `37,852` |

## 7. File-by-file invalidation assessment of `V2-PIN-3` Lean proofs

Every Lean file, staging script, manifest, binary fixture, and historical `V2-PIN-2` package under `docs/v2-128/` is classified below by direct source inspection, import grepping, and declaration-level diffing of the frozen `V2-PIN-3` and `V2-PIN-4` Aeneas Lean emissions (`AspisV2Pool` `4/4` files byte-identical with `0` changes; `AspisV2/Types.lean` and `AspisV2Prover/Types.lean` `0` substantive changes; `AspisV2/Funs.lean` `+5` added, `-7` removed, substantive modifications concentrated in `f5w24_copy`, `f5w24_terminal`, `f5w24_format`, `f5w24_weights`, `poseidon24`, and `r1_pool_adapter_w24`; `AspisV2Prover/Funs.lean` `+5` added, `-12` removed, substantive modifications in the same modules plus `ACTIVE_ROW_MASKS_24`, `build_copy_helper_f5w24*`, `ranks_joint_g`, and `S2_INACTIVE_MASKS`). Three findings govern the classification: (1) because `AspisV2Pool` (`d9243c1d...`) is byte-identical to `V2-PIN-3`, Pool-only `V2-PIN-3` proofs carry over unchanged; (2) in `lean436/Pin3/`, although `|B| = 220`, `|S| = 744`, and `draws = 8,246` are unchanged, `Mask` (`92 x 744`) and `D` (`416 x 744`) include the inactive-row indicator vector `I`, which changes on newly active rows `464, 475, 512, 523`, so `Priv/P11/Mask.lean` and `Priv/P11/D.lean` must be regenerated alongside `Priv/P11/Helper.lean` (exact right inverses for all four are already certified in [v2_pin4_rank_right_inverse_certificate.json](v2-pin4-evidence/v2_pin4_rank_right_inverse_certificate.json)), while `Priv/P11/Trace.lean` carries over byte-identically; (3) because Option D1 replaces dummy zero Blocks `29` and `32` with non-zero Poseidon2 squeezes, the `V2-PIN-3` projection `Valid (Pin3.relation s D) w -> Valid (Payment.relation s D) w` (`model/Bridge/Projection.lean::prior`) fails under `V2-PIN-4`, requiring re-porting of all `model/Bridge/` and `model4/` files that depend on `Payment.relation`, `Payment.fixed`, or `Pin3.prior`.

### 7.1 `docs/v2-128/funds5p/` (`FUNDS5P` — Pool & PIN-3 verifier CPI)

| File | Status under `V2-PIN-4` | Reason |
|---|---|---|
| `funds5p/PrepVault.lean` | **Carries over unchanged** | Imports only `funds5.{Bound,Credit}` and `AspisV2Pool` (`d9243c1d...`), which is byte-identical to `V2-PIN-3`. |
| `funds5p/PayoutWitness.lean` | **Relink only** | Pool `value_to_base_units_v1` proofs over `d9243c1d...` are unchanged; imports `funds5p.Pin3Bridge`, so recompile once `Pin3Bridge` is ported. |
| `funds5p/Pin3Bridge.lean` | **Re-port** | Imports `model.Bridge.Batch` / `Spend` (`139`-link predicate -> `141`-link Option D1 predicate); Pool `verify_return_data_w24` half (`d9243c1d...`) is unchanged. |
| `funds5p/Pin3VerifierCpi.lean` | **Re-port** | Imports `AspisV2.Funs` (`fe9969cc...` -> `ece31aa1...`) and unfolds `V2-PIN-3` `PROFILE_BINDING` / `RELEASE_BINDING`; Pool `StaleDepositLeafIndex` section (`d9243c1d...`) carries over unchanged. |
| `funds5p/prepare.py` | **Re-port** | Pins frozen `V2-PIN-3` verifier `AspisV2` raw hashes (`Types.lean` `644ae3ce...`, `Funs.lean` `fe9969cc...` -> `b4a3a898...`, `ece31aa1...`); its `AspisV2Pool` hashes (`a62b7fca...`, `d9243c1d...`) carry over unchanged. |

### 7.2 `docs/v2-128/lean436/Pin3/` (`PIN3-RANK` — masking ranks & campaign privacy)

| File(s) | Status under `V2-PIN-4` | Reason |
|---|---|---|
| `lean436/Pin3/Campaign.lean.in`, `generated/Pin3/Campaign.lean`, `High.lean`, `Ranks.lean`, `Upper.lean`, `generated/Priv/P11/Trace.lean` | **Carry over unchanged** | `draws = 8,246`, `|B| = 220`, `Trace` (`119 x 220`, `d3773494...`), and the `130.242762`-bit rational campaign privacy bound (`9c08a45f...`) are identical to `V2-PIN-3`. |
| `lean436/Pin3/Layout.lean.in`, `generated/Pin3/Layout.lean`, `generated/Priv/P11/{Mask,Helper,D}.lean`, `generated/Priv/P12/{WeightsTable,Certificates}.lean`, `matrices.txt`, `generate.py` | **Regenerate** | Four rows (`464, 475, 512, 523`) become active (`211 -> 215`, `|H| = 813 -> 809`, `S2_INACTIVE_MASKS = 14 -> 13`), changing `Layout`, `WeightsTable`, and the `Mask`, `Helper`, and `D` right-inverse certificates (already computed in `pin4/pin4-matrices.txt` and `v2_pin4_rank_right_inverse_certificate.json`). |
| `lean436/Pin3/{build.py,receipts.py,sources.sha256}` | **Regenerate / Update** | `sources.sha256` pins `V2-PIN-3` digests of `src/Pin3/Layout.lean` and generated `Priv/P11/{Mask,Helper,D}.lean` / `Priv/P12/*`; `build.py` and `receipts.py` stage and record the regenerated build outputs and axiom receipts. |

### 7.3 `docs/v2-128/priv3/` (`PRIV3` — campaign privacy conjunct)

| File(s) | Status under `V2-PIN-4` | Reason |
|---|---|---|
| `priv3/Secure.lean`, plus generated `Counter.lean`, `RunningPrivacy.lean`, `CampaignView.lean`, `Adaptivity.lean`, `UniformLaws.lean`, `Aborts.lean` | **Relink only** | `draws = 8,246`, `rolling 8246`, and `pin3PrivacyBound` are unchanged; recompile once `Layout`, `Payment`, `Links`, and `Checks` are updated. |
| `priv3/Payment.lean`, `priv3/Links.lean`, `priv3/Checks.lean`, `priv3/layout3.py`, `priv3/extend.py`, `priv3/witness.py` | **Re-port** | Update active-row mask (`+464, 475, 512, 523`, `211 -> 215`), link schedule (`139 -> 141`, zero offsets, `live: 2647 -> 2639`), and remove `recoverChange` from `Checks.lean` (replacing it with the two-block squeeze equations). |
| `priv3/{generate.py,campaign3.py}` | **Re-port** | `campaign3.py` hardcodes line slices of `model/Hypotheses.lean` and `model/Bridge/Simulation.lean` alongside `Pin3` namespace rewrites and `campaign/transfer.py --pin3`; `generate.py` stages the regenerated `priv3` modules. |

### 7.4 `docs/v2-128/model/` (`BRIDGE` & `V2Model` — spend extraction & Faerie Gold uniqueness)

| File(s) | Status under `V2-PIN-4` | Reason |
|---|---|---|
| `model/Bridge/{Book,Copy,Ordered,Tables,Total}.lean` | **Relink only** | Generic over the schedule and link list; at most `120` simultaneously enabled links give comparison degree `2,880 <= 3,192` and pole-plus-numerator degree `522 <= 532`, strictly inside the certified `Degree`/`Schedule` bounds. |
| `model/Bridge/{Batch,Blocks,Degree,Ledger,Notes,Simulation}.lean` | **Re-port** | Under `V2-PIN-3`, Blocks `29` and `32` remained zero dummy blocks so `Projection.lean::prior` projected `Pin3.relation` witnesses directly onto `V2-PIN-2`'s `Payment.relation`. Under Option D1, `Valid (Pin4.relation s D) w -> Valid (Payment.relation s D) w` is false: `Blocks.lean` and `Notes.lean` take `Valid (Payment.relation s D) a`, `Batch.lean` (lines `98, 178–182`), `Ledger.lean` (lines `74–84`), and `Simulation.lean` (lines `112–121`) transport witnesses via `Payment.Pin3.prior` / `Payment.relation`, and `Degree.lean` (lines `18–22`) defines `paymentD3` by branching only on row `1019` and delegating all other rows to `Payment.Degree.paymentD`. |
| `model/Bounds.lean`, `model/Hypotheses.lean`, `model/NoDuplicateNotes.lean`, `model/NonVacuity.lean`, `model/Pin3Witness.lean`, `model/SpendRelation.lean`, `model/V2Model.lean`, `model/Referee/{BridgeProbe,ModelProbe,ModelProbe2}.lean` | **Re-port** | Update `changeSalt`/`recipientSalt` and `SaltFamilyCR_24` from capacity+offset to Block `29`/`32` squeezes, and update concrete witnesses (`Pin3Witness`, `NonVacuity`, probes). |
| `model/Bridge/{Air,Capacity,Cells,Entry,Extract,Fixture,LogUp,NonVacuity,Projection,Schedule,Spend,Terminal}.lean` | **Re-port** | Update `139 -> 141` links, remove `offset` from `Air`/`LogUp`/`Extract`/`Terminal`, update Block `29`/`32` domain-absorb constraints in `Terminal`, replace `Capacity.lean` with parallel-squeeze extraction, remove `Projection.lean::prior`, and regenerate `Fixture.lean` for `ASPIS5F4`. |

### 7.5 `docs/v2-128/model4/` and `docs/v2-128/replay/` (`MODEL4` — prover-to-model trace bridge & replay manifests)

| File(s) | Status under `V2-PIN-4` | Reason |
|---|---|---|
| `model4/{Amounts,Blocks,Chronology,Client,Digests,Ledger,Normal,Offer,Packet,Recorded,Valid,WireAudit}.lean` | **Carry over unchanged / relink** | Independent of `ASPIS5FG`, `139` links, `Blob 2142`, Blocks `29`/`32` dummy-block assumptions, and `RECIPIENT_SALT_OFFSET_24`. |
| `model4/{Probe,Source}.lean` | **Relink only** | Import `model4.Translated` and `model4.Wire` respectively; no direct `V2-PIN-3` constants. |
| `model4/{FirstRow.lean.inc,Shape.lean,Tail.lean}` | **Re-port** | `FirstRow.lean.inc` hardcodes `2563` and `rowBudget 2595` for the 73-byte `V2-PIN-3` header (`initialKey : Blob 2142`, vs `2143` under `V2-PIN-4`'s 27-byte `DOMAIN_TAG`, requiring `2562` / `rowBudget 2594`); `Shape.lean` hardcodes `width`, `initCheck`, and `padCheck` assuming Blocks `29` and `32` are dummy zero blocks; `Tail.lean` unfolds `Pin3.payment` assuming only row `1019` differs from `Payment.payment`. |
| `model4/{Checks,Helper,Translated,Wire}.lean`, `model4/{profile4,fixture,certificate,selection}.py` | **Re-port** | `Wire.lean` and `profile4.py` pin `ASPIS5FG` and `...-fg` (`2142` -> `2143` header length); `Helper.lean` imports `FGProver.Funs` (`54792cd6...` -> `24c8e54d...`) and references `partialRow_139` and `recipient_salt_offsets_24`; `Checks.lean` line `75` references `Pin3.offset`; `Translated.lean` and `fixture.py` / `certificate.py` pin `139` links and `211` active rows. |
| `model4/{emission.py,packet.py,verifier.py,verify_stage.py}` and binary fixtures `model4/{withdrawal.bin,queries.bin,trace.bin}` | **Re-port / Regenerate** | `emission.py` pins `V2-PIN-3` `FGProver` digests (`64554cee...` etc.); `packet.py` hardcodes `Blob 2142`; `verifier.py` reads `pin3/pin3-lean.sha256`; `verify_stage.py` validates against `replay/SELECTION-MODEL4.tsv`; `{withdrawal,queries,trace}.bin` are `V2-PIN-3` binary proof/query/trace fixtures. |
| `docs/v2-128/replay/{build_manifest.py,SELECTION-MODEL4.tsv,HEADLINES.tsv}` | **Re-port / Regenerate** | `build_manifest.py` invokes `campaign/transfer.py --pin3` and stages `PIN-3` files; `SELECTION-MODEL4.tsv` records `V2-PIN-3` `model4` module digests; `HEADLINES.tsv` lists `PIN-3` theorem entries. |

### 7.6 Soundness (`PROOF128.md`), `funds5`, and `V2-PIN-2` refinement suites

| Package / artefact | Status under `V2-PIN-4` | Reason |
|---|---|---|
| `docs/v2-128/lean436/{P4..P10,Sound,ZK,Cost*,Geom*}` (`PROOF128.md`) | **Carries over unchanged** | `COLS = 30`, degree `27`, `THETA_LANES_W24 = 33`, `N = 2^21`, `q = 21`, `65,372` B proof, and `133.546341`-bit submission bound are unchanged (`120 * 24 = 2,880 <= 3,192`, `522 <= 532`). |
| `docs/v2-128/funds5/` | **Targeted pre-D1 `V2-PIN-3` Pool (`e8d69bd3...`); superseded by `funds5p/`** | `funds5/prepare.py` targeted the pre-D1 `V2-PIN-3` Pool (`e8d69bd3...`), not `V2-PIN-2`, and was already ported to the frozen `V2-PIN-3` Pool (`d9243c1d...`) by `funds5p/prepare.py`. Because `AspisV2Pool` (`d9243c1d...`) is byte-identical in `V2-PIN-4`, the Pool-only part (`funds5p/PrepVault.lean` and the Pool halves of `PayoutWitness`/`Pin3Bridge`/`Pin3VerifierCpi`) carries over unchanged to `V2-PIN-4`. |
| `docs/v2-128/{refine,prover-refine*,funds,funds2,funds3,funds4,bchlink,campaign,multirho,prefix,redirect,redirect2,referee-funds}` | **Already target `V2-PIN-2`; port directly to `V2-PIN-4`** | All reference `V2-PIN-2` artefacts (`AspisV2` `d43f8547...`, `133` links, `207` active rows, or `8,250` draws) and none was ported to `V2-PIN-3`. Porting verifier refinement directly to `AspisV2/Funs.lean` (`ece31aa1...`) is simpler than porting to `V2-PIN-3` because Option D1 drops two copy patterns (`16 -> 14`) and all `RECIPIENT_SALT_OFFSET_24` arithmetic. |

## 8. Fast verification (`pin_check4.sh`)

Run [pin_check4.sh](pin_check4.sh) to verify a worktree (and optionally build-host or local outputs) against the `V2-PIN-4` candidate without rebuilding. It checks the pinned base commit, `v2-pin1.sha256` (`170` files), `v2-pin2.sha256` (`26` files), the `32` untouched `pin3/*` and `v2-pin3-evidence/*` entries of `v2-pin3.sha256`, `v2-pin4.sha256`, both SBF v3 ELFs (`ac8ac849...` and unchanged Pool `f1eb3289...`), all three reconstructed source trees, all three normalised LLBCs, all twelve emitted `.lean` module hashes, zero `sorry`/`axiom`/`opaque` across all three boundary files, toolchain commits, fixture hashes, exact rank and right-inverse certificates, and evidence gates. It explicitly fails if a caller supplies any `V2-PIN-3` (`682fb573...`, `fe9969cc...`, `54792cd6...`), pre-D1 candidate (`98a4206a...`, `8b3c6b63...`), `V2-PIN-2` (`86bd5702...`, `af42551c...`), or `V2-PIN-1` (`86bd5702...`, `a0f5175f...`) artefact.

```bash
# Check local worktree against V2-PIN-4 candidate
bash docs/v2-128/pin_check4.sh .

# Also verify build-host ELFs, three Aeneas emissions, tools and Aeneas.olean
bash docs/v2-128/pin_check4.sh . \
  --host BUILD_USER@BUILD_HOST \
  --verifier-emit /path/to/emit/verifier \
  --prover-emit /path/to/emit/prover \
  --pool-emit /path/to/emit/pool \
  --elf /path/to/elf/aspis_r1_cost_probe_program.so \
  --pool-elf /path/to/elf/aspis_pool.so \
  --tools-bin /path/to/tools/bin \
  --aeneas-lean /path/to/aeneas/backends/lean
```
