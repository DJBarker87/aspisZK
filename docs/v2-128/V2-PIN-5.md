> **Pin status (21 Dec 2026): V2-PIN-5 PINNED, V2 pin of record.** The owner chose Option B3 of [SENTINEL.md](SENTINEL.md) on 21 Dec 2026; the second independent referee ([REFEREE-PIN5-2.md](REFEREE-PIN5-2.md)) returned PROMOTE after the REFEREE-PIN5 repairs. V2-PIN-4 is superseded.

# Aspis V2-PIN-5: Option B3 domain-separated pair leaf, Aeneas extractions, wallet update, invalidation map and artefact pin

This pin record freezes the Aspis V2 Circle STARK payment verifier (`programs/r1-cost-probe`), width-24 Pool (`programs/aspis-pool`), and host prover (`crates/aspis-r1-cost-probe`) under Option B3 of [SENTINEL.md](SENTINEL.md) (see also the prototype record in [V2-PIN-5-CANDIDATE.md](V2-PIN-5-CANDIDATE.md)). Every modified source file reconstructs deterministically from pinned base Git commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` through [pin5/prepare_v2_pin5.sh](pin5/prepare_v2_pin5.sh) (unified verifier and Pool tree, `11` modified files verified against [pin5/pin5-sources.sha256](pin5/pin5-sources.sha256)) and [pin5/prepare_v2_pin5_prover.sh](pin5/prepare_v2_pin5_prover.sh) (prover tree, `9` modified files verified against [pin5/pin5-prover-sources.sha256](pin5/pin5-prover-sources.sha256)), layering [pin5/sentinel_v2_pin5.py](pin5/sentinel_v2_pin5.py) directly on top of `pin4/prepare_v2_pin4*.sh`. Both SBF v3 ELFs rebuild byte-identically from a clean target directory (`722567136051d4bf63a3b7e9cb0c4b372953b36a008c7553b29c7050df8f3a19` for the verifier and `48502802b3051d76cdd08fbdfe09f8b60b3e3608550210ca6843060d634d7765` for the Pool).

Target not yet established. The objective is more than `128` bits of classical attack-work security without grinding, together with proof verification and pool settlement in one Solana transaction within `1,300,000` compute units (CU) after proof staging. Under Option B3, every canonical commitment in `M31^10` is accepted unconditionally (`delta = 0`), removing the `cm[9] != 0` refusal floor present in `V2-PIN-4`, and `build_transfer_trace_24` / `build_withdrawal_trace_24` accept `change.value == 0`. In the exact-field model of [PROOF128.md](PROOF128.md) every STARK and interactive oracle proof term exceeds `128` bits and their sum gives `133.546341` bits per submission without grinding; SHA-256 binding sits at the generic `2^128` birthday scale; the single-proof statistical distance bound in [pin5/zk128_pin5.py](pin5/zk128_pin5.py) remains `130.999813` bits at `Q = 2^96` external random-oracle queries; and the exact rational campaign privacy bound certified in [pin5/rank_cert_pin5.py](pin5/rank_cert_pin5.py) at `n = k = p_pub = 2^20`, `Q = 2^96` with refusal charged (`delta = 0`) is `130.242761971634553` bits. Establishing the contract for the compiled on-chain path still requires re-proving verifier, prover, and Pool refinement against the new `V2-PIN-5` Aeneas extractions (`323ccaad...`, `6dd16b61...`, `5b6689ea...`), regenerating the `213`-active-row Lean rank certificates and porting the invalidated packages catalogued in Section 7, replacing `NoEmptyCommitment` with witnessed-child `PairLeafCR` and `PairLeafZeroPreimage`, proving a multi-submission campaign soundness bound over shared hash logs, and proving correspondence across the Solana runtime, SBF compiler, and settlement boundary.

Throughout this document we label quantities as **measured** (observed directly from compiler, extractor, Lean, host prover, wallet, or signed LiteSVM execution on `BUILD_HOST`), **estimated** (derived from analytical CU allowances), or **proved** (established by direct source inspection, exact `GF(2^31 - 1)` elimination and right-inverse verification, or exact rational arithmetic).

## 1. Summary of `V2-PIN-5` changes relative to `V2-PIN-4`

Option B3 keeps proof length (`65,372` bytes), sumcheck degree (`27`), `THETA_LANES_W24 = 33`, `COLS = 30`, `AS2D` v2 deposit salt derivation, Option D1 parallel output-salt squeezes (Blocks `29` and `32`), and the single-transaction verification-plus-settlement contract unchanged, while removing the empty-leaf zero sentinel:

1. **Domain-separated pair-leaf compression (`poseidon24.rs`, `pair_forest_w24.rs`).** Adds `PAIR_LEAF_COMPRESSION_TWEAK = M31(0x4153_1006)` (`MERKLE_NODE_COMPRESSION_V3_TWEAK + 1`) and `pair_leaf_compress_24(first, second, second_occupied)` setting `st[22] = second_occupied in {0, 1}` and `st[23] = PAIR_LEAF_COMPRESSION_TWEAK`. Single-output leaves (`AS2D` deposits and `Withdrawal` Block `33`) set `second = [0; 10]` and `second_occupied = 0`; two-output leaves (`PrivateTransfer` Block `33`) set `second = change_commitment` and `second_occupied = 1`. Internal Merkle nodes retain `st[22] = 0` and `st[23] = 0x4153_1005`, and `PAIR_EMPTY_ROOTS_24` is unchanged.
2. **Deletion of all `cm[9] == 0` sentinel rejections (`f5w24_types.rs`, `f5w24_trace.rs`, `pair_forest_w24.rs`).** Removes `cm[9] == M31::ZERO` checks from `PaymentPublic24::validate`, `PairLeafWitness24::{single_output, two_outputs}`, `build_common_24`, and `compute_deposit_append_w24` while retaining canonical `< P` checks on every limb.
3. **Simplified AIR occupancy and copy schedule (`f5w24_copy.rs`, `f5w24_terminal.rs`, `f5w24_weights.rs`, `f5w24_rank.rs`).** Removes rows `1018` (`OUTPUT_OCCUPANCY_ROW_24`) and `1019` (`SENTINEL_ROW_24`) from the active constraint set, collapses row `1017` (`INPUT_OCCUPANCY_ROW_24`) to two degree-2 residuals (`z[0] * (z[0] - 1) = 0` and `z[1] * (1 - z[0]) = 0`), and adds one copy link `InputLeafOccupancy` from row `1017` col `0` to Block `4` init lane `22`. The schedule shrinks from `141` to `138` links (`276` endpoints), from `14` to `12` patterns, from `215` to `213` active rows (`|H| = 811`), from `32` to `29` `N_GL`, from `51` to `45` `N_GPL`, and from `13` to `12` `S2_INACTIVE_MASKS`. `B63_FREE` is preserved unchanged (`|B| = 220`, `|S| = 744`, `8,246` free base draws at `row < 1023`).
4. **Fail-closed format and verifier isolation (`pair_forest_accounts.rs`, `f5w24_types.rs`, `f5w24_format.rs`, `r1_pool_adapter_w24.rs`).** In `pair_forest_accounts.rs`, bumps `POOL_V1_PAIR_FOREST_MASTER_VERSION` (`ASM8`), `POOL_V1_PAIR_FOREST_LANE_VERSION`, and `POOL_V1_PAIR_FOREST_CHECKPOINT_VERSION` from `3` to `4` (all three equal `4#u8` in `AspisV2Pool/Funs.lean`). In `f5w24_types.rs`, bumps `LANE_ACCOUNT_24_VERSION` (`ASPF24L1`), `CHECKPOINT_ACCOUNT_24_VERSION`, and `ROOT_PAGE_24_VERSION` from `2` to `3`, and `MAGIC_CHECKPOINT_24` from `ASPF24C2` to `ASPF24C3`. Bumps proof `MAGIC ASPIS5F4 -> ASPIS5F5`, `DOMAIN_TAG ...-fg4 -> ...-fg5`, `PROFILE_BINDING = db47c8a23d291b4f0e321af82fe566eee79868e5791355e653787952970519ef`, and `RELEASE_BINDING = 847c81e2b6aac3b14f5058b7b977f444431462a4c2ae07c58762e85376f13b14`. Pre-PIN-5 Pool accounts, registry entries, and proof headers fail closed.

## 2. Pinned toolchains, overlay chain and artefact hashes

All compiler, translator, and Lean tool versions match `V2-PIN-1` through `V2-PIN-4` identically ([pin5/versions.txt](pin5/versions.txt) and `extract/tools.sha256`): host Rust `1.94.1`, Charon Rust `nightly-2026-09-17` (`rustc 1.100.0-nightly 923c95cdf`), Solana `cargo-build-sbf 2.3.0` (`--tools-version v1.57 --arch v3`), Charon `0.1.315`, Aeneas `0d21a9ec7bbbb110110cacc14464a47fd71c8705` (`Aeneas.olean` `1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608`), Lean `4.36.0-rc2` (`b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`), and Mathlib `9d581dfff2e41de989072ea63abf3daf69311520`.

| Artefact | Size or count | SHA-256 | Status |
|---|---|---|---|
| **Verifier SBF v3 ELF (`aspis_r1_cost_probe_program.so`)** | `1,761,064` bytes (`-16,032` B vs `V2-PIN-4`, `0` new stack diags, clean rebuild byte-identical) | `722567136051d4bf63a3b7e9cb0c4b372953b36a008c7553b29c7050df8f3a19` | **PINNED (`V2-PIN-5`)** |
| **Pool SBF v3 ELF (`aspis_pool.so`)** | `505,272` bytes (`-40` B vs `V2-PIN-4`, `0` new stack diags, clean rebuild byte-identical) | `48502802b3051d76cdd08fbdfe09f8b60b3e3608550210ca6843060d634d7765` | **PINNED (`V2-PIN-5`)** |
| Superseded Verifier ELFs (`V2-PIN-4`, `V2-PIN-3`, pre-D1, `V2-PIN-1/2`) | `1,777,096` / `1,796,096` / `1,796,032` / `1,751,744` B | `ac8ac849...` / `682fb573...` / `98a4206a...` / `86bd5702...` | **REJECTED by `pin_check5.sh`** |
| Superseded Pool ELFs (`V2-PIN-3/4`, pre-D1, `V2-PIN-2`, `V2-PIN-1`) | `505,312` B (PIN-3/4) | `f1eb3289...` / `8b3c6b63...` / `af42551c...` / `a0f5175f...` | **REJECTED by `pin_check5.sh`** |
| Unified verifier/Pool source tree (`AspisV2Pin5` / `AspisV2PoolPin5`) | `850` files | `c1e5d9f31a9d50dbe9b6a8698a6f08d8021fb4064d24a2e008410af62a20e1f5` | **PINNED (`V2-PIN-5`)** |
| Prover source tree (`AspisV2ProverPin5`) | `856` files | `2cbea34bfec1d5c079ecf9f556b80b9e1082def514fba24ad5dec53c4735a42c` | **PINNED (`V2-PIN-5`)** |
| Verifier normalised LLBC (`AspisV2`) | `1,555` decls (`-5` vs `V2-PIN-4`, `has_errors = false`) | `359128264a90b0ac5381bfa050bcae3e6d5f36da8c8c5ec5a40c6811613b7ae9` | **PINNED (`V2-PIN-5`)** |
| Prover normalised LLBC (`AspisV2Prover`) | `1,008` decls (`-4` vs `V2-PIN-4`, `has_errors = false`) | `3f8757167e5bee7bae35805a055c75b1d025e25f3863a36fa6af4a1a9b6f3b1e` | **PINNED (`V2-PIN-5`)** |
| Pool normalised LLBC (`AspisV2Pool`) | `1,262` decls (`-1` vs `V2-PIN-4`, `has_errors = false`) | `53e5dec26cdcacc5ed186c446abbd4441f6223e99c93de779414ced101f36352` | **PINNED (`V2-PIN-5`)** |
| `AspisV2/Funs.lean` / `Types.lean` | `0` Aeneas errors, `0` Lean errors, `0` `sorry`/`axiom`/`opaque` | `323ccaadd349a76a41761117a8c6caf779d2ea331595fe5d1160915d8f02828d` / `7db8c82121895934b7d630f577accd18ff6ee42b09f02d13e2b0e7b67c39fb61` | **PINNED (`V2-PIN-5`)** |
| `AspisV2/{Funs,Types}External_Template.lean` | `0` Lean errors (`6` `Aspis` boundaries) | `55183fd49641edf1f4a36ee6ec2d7c0548d9fb0b4ceffaf8b793ae3399c96181` / `0319aaf1b8ec5368ebb24de525da05a86fb966e625acd8eb0d9086592c6c8910` | **BYTE-IDENTICAL to `V2-PIN-1..4`** |
| `AspisV2Prover/Funs.lean` / `Types.lean` | `0` Aeneas errors, `0` Lean errors, `0` `sorry`/`axiom`/`opaque` (14 comment lines shifted `-2` vs `c53454ce...`) | `6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8` / `00040b7f2cbe7e177edb67e1c04bb3f0179045e17b1316f69f7e999b8d465d38` | **PINNED (`V2-PIN-5`)** |
| `AspisV2Prover/{Funs,Types}External_Template.lean` | `0` Lean errors (`3` `Aspis` boundaries) | `1a966f92c9c22d27405300a8d9ebf04f93675df4bba909cf2702f917f91cf849` / `42943cc4254bd00249c0633ae5a207084c28c2cf24ddd699294c4f712f33633c` | **BYTE-IDENTICAL to `V2-PIN-3..4`** |
| `AspisV2Pool/Funs.lean` / `Types.lean` | `0` Aeneas errors, `0` Lean errors, `0` `sorry`/`axiom`/`opaque` | `5b6689ead0d7c3e70e4094a5fadca643a78f9921d0e019051d190fc678056d08` / `7521fd8491933a9d6297f8d4f1d8d402de67b0614a8e01ca44920d418dd44178` | **PINNED (`V2-PIN-5`)** |
| `AspisV2Pool/{Funs,Types}External_Template.lean` | `0` Lean errors (`9` `Aspis` boundaries) | `ec2903ec8c2f5a234c9293dd86a10b345f49b9b4c280b5f6e19b15d146305717` / `35a52c2ffa51af11791d917a487cb85fa2097fc10ac9af09e4a0d7e062b6f6f4` | **BYTE-IDENTICAL to `V2-PIN-2..4`** |
| Native proof fixtures (`v2_record_fixture`, `65,372` B, `672/672` mutations) | `withdrawal` / `transfer` | `b48fa2992d9f26ca055f6f171e41a23ebc63368ad7f478f259a9440f713f07f9` / `9f67d85f981563486676b212abd29fe06ef4878fef4a48cf320c7723b454e67b` | **PINNED ([pin5/pin5-fixtures.tsv](pin5/pin5-fixtures.tsv))** |

## 3. Strict Charon, Aeneas and Lean `4.36.0-rc2` extractions (all three targets)

We ran [pin5/emit_v2_pin5.sh](pin5/emit_v2_pin5.sh) on `BUILD_HOST` for all three targets (`verifier`, `prover`, `pool`) from fresh trees reconstructed from base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, with every step inside its own `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` cgroup (`-j3`, zero swap, `ASPIS_TOOL_HASHES=check`). Every target compiled through Charon (`has_errors = false`), Aeneas (`-abort-on-error`, `0` errors), and Lean `4.36.0-rc2` (`0` errors across all four modules, `0` `sorry`, `0` `axiom`, `0` `opaque`). Full receipts appear in [pin5/pin5-extract-runs.tsv](pin5/pin5-extract-runs.tsv), [pin5/pin5-verifier-boundaries.txt](pin5/pin5-verifier-boundaries.txt), [pin5/pin5-prover-boundaries.txt](pin5/pin5-prover-boundaries.txt), and [pin5/pin5-pool-boundaries.txt](pin5/pin5-pool-boundaries.txt). All three boundary files are byte-identical to `V2-PIN-4`.

| Target (`namespace`) | Charon wall (s) / RSS (KiB) | Aeneas wall (s) / RSS (KiB) | Lean `Funs.lean` wall (s) / RSS (KiB) | Exit / Swaps | `Aspis` boundaries |
|---|---|---|---|---|---|
| `verifier` (`AspisV2`) | `54.03` / `753,312` (`1,555` decls) | `476.33` / `5,499,764` | `78.01` / `4,215,476` | `0` / `0` | `6` (byte-identical to `V2-PIN-1..4`) |
| `prover` (`AspisV2Prover`) | `52.79` / `745,688` (`1,008` decls) | `457.88` / `4,004,616` | `59.42` / `3,441,684` | `0` / `0` | `3` (byte-identical to `V2-PIN-3..4`) |
| `pool` (`AspisV2Pool`) | `63.96` / `809,408` (`1,262` decls) | `285.40` / `4,124,968` | `30.97` / `2,435,024` | `0` / `0` | `9` (byte-identical to `V2-PIN-2..4`) |

## 4. Exact `GF(2^31 - 1)` masking rank certificates and privacy figure (**proved**)

Both [pin5/zk128_pin5.py](pin5/zk128_pin5.py) ([v2_pin5_zk128.json](v2-pin5-evidence/v2_pin5_zk128.json)) and [pin5/rank_cert_pin5.py](pin5/rank_cert_pin5.py) ([pin5/pin5-matrices.txt](pin5/pin5-matrices.txt), [v2_pin5_rank_right_inverse_certificate.json](v2-pin5-evidence/v2_pin5_rank_right_inverse_certificate.json)) verify the `213`-active-row Option B3 schedule (`138` copy links, `276` endpoints, `12` patterns, `|H| = 811`, `|B| = 220`, `|S| = 744`, `S2_INACTIVE_MASKS = 12`, `8,246` free base draws at `row < 1023`, `8,273` total free base cells, `2,643` live field samples, `legacy = 21,345` from `pair_forest_hiding.rs:48-49`, `151,520,000` oracle calls):

- `Mask` (`92 x 744`, rank `91`): `8,281` entries verified, matrix SHA-256 `83fc9f5e64f2b01bedc3d7318930959f38e8399595cb2e70a6d91166408972e9`, certificate SHA-256 `dd1a6c3a9126b2053783df54f80baab54d2d3ae781ebd43d2321a13b79cb4c67`.
- `D` (`416 x 744`, rank `319`): `101,761` entries verified, matrix SHA-256 `22b6a06c82eaef93b531767ae0fc3022550ba5eb33522be72ecf2150a582bb25`, certificate SHA-256 `3b567e7fe3414a0015e423c29753ad8c6f5bfc9424ad7f9aacfb858058cd1de0`.
- `Helper` (`254 x 811`, rank `209`): `43,681` entries verified, matrix SHA-256 `06f707e6c242d8ee761c311abf933cb1b0c52488713d8525d227e8c93427278b`, certificate SHA-256 `6a07dd52e2928aa8cc96fe21bdfdc932ca9d77f166fcc6f83ca4b67a7a6f591c`.
- `Trace` (`119 x 220`, rank `119`, byte-identical to `V2-PIN-3`/`V2-PIN-4`): `14,161` entries verified, matrix SHA-256 `d3773494d736f6593772e0225e72b7b9941a8f293b46c62092ff7df1a9889005`, certificate SHA-256 `207e5b539560996a9d3c850dd50bb75480fc49c4dff3044b5ff4083f59eac1ac`.
- **Privacy figure (`delta = 0`):** single-proof exact-sampler statistical distance at `Q = 2^96` is `130.999813` bits; the exact rational campaign privacy bound at `n = k = p_pub = 2^20`, `Q = 2^96`, `free = 8,246`, `delta = 0` is `130.242761971634553` bits (`620900 / 10^45 < D(2^20, 2^96) + 0 < 620901 / 10^45`, fraction SHA-256 `9c08a45f5ad48fec5534ad40c6c75afbe2b0fd07e68cf3d9a5aefcf7a0ebd201`).

## 5. Signed LiteSVM CU, matrix, linked-chain, negative and mutation results (**measured**)

All runtime suites ran in LiteSVM on `BUILD_HOST` with signature verification enabled, verification and settlement in one Solana transaction after proof staging, strict `1,299,999`-CU budget, Pool ELF `48502802...`, and verifier ELF `72256713...`. Detailed per-case tables appear in [V2-PIN-5-CANDIDATE.md](V2-PIN-5-CANDIDATE.md) Section 4.

| Suite | Result | Peak CU (measured) | Headroom below `1,299,999` | Evidence JSON |
|---|---|---:|---:|---|
| `v2_pin5_worst_lifecycle_probes` | `10/10` PASS | `762,865` (`AS2D` rollover; `AS2I` `135,031`, `AS2C` `272,224`) | `+537,134` | [v2_pin5_worst_lifecycle_probes.json](v2-pin5-evidence/v2_pin5_worst_lifecycle_probes.json) |
| `v2_pin5_lifecycle_matrix` | `8/8` PASS (empty cache, `65,372` B, `replay_unchanged = true`) | `1,262,606` (`SPL-withdrawal-fee37`) | `+37,393` | [v2_pin5_lifecycle_matrix.json](v2-pin5-evidence/v2_pin5_lifecycle_matrix.json) |
| `f5w24_matrix` | `8/8` PASS (`65,372` B, `replay_unchanged = true`) | `1,265,331` (`SPL-withdrawal-fee37`) | `+34,668` | [v2_pin5_f5w24_matrix.json](v2-pin5-evidence/v2_pin5_f5w24_matrix.json) |
| `v2_pin5_chain_fixtures` | PASS (`occ = 0` transfer then `selected_second = true, occ = 1` withdrawal) | `1,264,808` (`AS2D` `750,856`, transfer `1,252,748`, withdraw `1,264,808`) | `+35,191` | [v2_pin5_chain_summary.json](v2-pin5-evidence/v2_pin5_chain_summary.json) |
| `v2_worst_cu` (`1,500,000` trials/case) | `11/11` PASS (`[347,347,307]` sibs, `1,061` parents) | `1,274,148` (`pool_rol127_wc_max_odd_prefunded`) | `+25,851` | [v2_worst_cu_pin5.json](v2-pin5-evidence/v2_worst_cu_pin5.json) |
| `v2_record_negative` | `61/61` PASS (`55` negative state unchanged, `6` positive) | `1,269,267` | `+30,732` | [v2_record_negative_pin5.json](v2-pin5-evidence/v2_record_negative_pin5.json) |
| `v2_pin5_negative` | `188/188` PASS (`167` negative, `21` positive, incl. real-verifier `PrivateTransfer` & zero-value change) | — | — | [v2_pin5_negative.json](v2-pin5-evidence/v2_pin5_negative.json) |
| `run_mutations_pin5.py` | `70/70` killed (`M` `19/19`, `R` `15/15`, `L` `3/3`, `FG` `11/11`, `B3P` `6/6`, `B3V` `7/7`, `REF_M` `11/11`, `forged` `3/3`) | — | — | [v2_pin5_mutations.json](v2-pin5-evidence/v2_pin5_mutations.json) |

Applying the conservative analytical allowances from [V2-PIN.md](V2-PIN.md) (`455 * 9.5 = 4,323` CU unreachable odd siblings, `<= 400` CU Shell-sort movement, `<= 1,300` CU query-scan blocks) gives an **estimated** worst-case ceiling of `1,280,171` CU (`+19,828` CU headroom below `1,299,999`).

## 6. Wallet and relayer update (`docs/v2-128/wallet/`)

Updated `docs/v2-128/wallet/` to Option B3 (`V2-PIN-5`) by chaining `pin5/sentinel_v2_pin5.py --mode prover` and `patch_pool_w24` in `prepare_v2_wallet.sh`, bumping `NOTE_FORMAT_VERSION` to `"v2-pin5"`, updating `DEFAULT_PROFILE` / `DEFAULT_RELEASE` / `PROFILE` / `RELEASE` to `db47c8a2...` / `847c81e2...`, updating `demo_server_v2.py` to `ASM8` version `4` and `ASPF24L1` version `3`, removing every `cm[9] == 0` sentinel refusal and `flow_deposit` retry loop (`src/note_format_v2.rs`, `src/browser_flow_v2.rs`, `src/local_payment_v2.rs`, `service/src/lib.rs`, `service/src/bin/setup_v2.rs`, `service/src/bin/relayer_v2.rs`), and replacing `hash_to_digest24` (and `setup_v2.rs`'s `Rng::digest24`) with unbiased 31-bit rejection sampling (rejecting `P = 2^31 - 1`, no modular fold, no limb-9 clamp) as specified in [SENTINEL.md](SENTINEL.md) Section 2.1. Pair-leaf hashing uses `PairLeafWitness24::leaf_digest()` (`pair_leaf_compress_24` with explicit occupancy bit), separated from internal `merkle_node_compress_24` nodes.

Wallet build artefacts (`rustc 1.94.1`, `wasm-bindgen 0.2.130`, `--offline`, release optimisation, `-j3`, `MemoryHigh=6G` / `MemoryMax=8G` / `MemorySwapMax=0`, `0` `/home/`, `0` user, and `0` workspace strings across all five artefacts):

- `v2_browser_wallet_bg.wasm`: `1,883,879` bytes, SHA-256 `7b774f572f01d442c82d70b74087ba52382760be7365d6e3acd0dc36415a8211` (`59.85` s, `634,980` KiB RSS, `0` swaps).
- `v2_browser_wallet.js`: `47,323` bytes, SHA-256 `4bb559e5bbdeba255ab69b59d9a2c94e29d203480bdc1e2fd352e2a8bb9a4a3a`.
- `relayer_v2`: `2,211,768` bytes, SHA-256 `4c80ade443a222b24be4c483785132a30eff8cfe3ec9863e689f99e89a67a64f`.
- `cosigner_v2`: `1,207,832` bytes, SHA-256 `6d493ee1630344ccb64aa10e9d61c63d53ee7b3f4cc2f58001198d657363d3c3`.
- `setup_v2`: `1,096,800` bytes, SHA-256 `fa6234cef5d2e30456191d9a09e8cf87accb0f56863feccedb95d01ac637`.

| Wallet suite (**measured**, `6G/8G`, `0` swaps, LiteSVM `sigverify = true`) | Result | Wall (s) | Peak RSS (KiB) |
|---|---|---:|---:|
| Node unit suite (`deposit-reconcile`, `dupnf`, `ordinary`, `poll-status`) | `18/18` PASS | `0.24` | — |
| `v2-browser-wallet --lib` (`cargo +1.94.1 test --release --offline -j3`) | `15/15` PASS (unbiased `hash_to_digest24`, Option B3 zero-`cm[9]` & pair-leaf occupancy, `root_and_path_24`) | `68.43` | `545,636` |
| `v2-wallet-service --bin relayer_v2` (`cargo +1.94.1 test --release --offline -j3`) | `13/13` PASS (`AS2D` v2, stale leaf, zero-`cm[9]` accepted, legacy v1, `lane_id = 8`) | `36.86` | `457,572` |
| `v2_wallet_e2e.py` (split relayer + cosigner, Chrome WASM, [v2-wallet-e2e-evidence.json](wallet/v2-wallet-e2e-evidence.json)) | PASS (peak `1,261,769` CU on SPL withdraw fee37, `40/40` receipts clean, `176/176` txs clean, `0` leaks, `hasV1 = false`, SOL `4,084` / SPL `634` reconciled, fresh rescan `[800, 763, 650, 563]` in `1.32` s) | `125.97` | `98,932` |
| `v2_wallet_adversarial.py` (`D1`–`D9`, `W6`, Faerie Gold attacks, [v2-wallet-adversarial-evidence.json](wallet/v2-wallet-adversarial-evidence.json)) | PASS (`ADV-1a` `1,244,578` CU, `ADV-2a` `1,244,322` CU, `ADV-1b` `1,245,952` CU, `ADV-4a..4d` `HTTP 400`, `ADV-5b` legacy v1 rejected, `ADV-7b/7c` clean, `0` leaks, `0` attacker lamports gained) | `142.75` | `100,048` |
| `test_relayer_hardening.py` (`W1`–`W3`, `W6`, Chrome proofs) | PASS (`1,244,723` CU, `0` orphan lamports after `SIGKILL`, `[200, 409]` concurrent dup) | `26.73` | `97,576` |
| `test_r1_r6.py` (isolated fresh-sponsor `R1`, `R2`, `R4`, `R6`) | PASS (`[200, 429x3]`, `[200, 429x2]`, `0o700`, `413`/`400`) | `15.39` | `35,728` |

The SPL pool sequence inside `v2_wallet_e2e.py` executes the linked chain through the browser wallet and relayer: `shield_spl` (`1,000` units, `748,614` CU, single-output leaf `occ = 0`), `transfer_spl_fee37` (`300` units to recipient, `663` change, `37` fee, `1,251,751` CU, appending a two-output pair leaf `occ = 1`), `withdraw_spl_fee37` (`200` units withdrawn from the `663`-unit slot-1 change note, `1,261,769` CU, `426` change, appending `occ = 0`), and `withdraw_spl_fee0` (`100` units withdrawn from the `426`-unit slot-0 change note, `1,252,369` CU). All four transactions settled inside the `1,299,999`-CU budget with `634,000` raw SPL units reconciled.

## 7. Invalidated Lean packages under `V2-PIN-5`

Because Option B3 changes all three extracted Rust targets (`AspisV2/Funs.lean` `ece31aa1... -> 323ccaad...`, `AspisV2Prover/Funs.lean` `24c8e54d... -> 6dd16b61...`, and `AspisV2Pool/Funs.lean` `d9243c1d... -> 5b6689ea...`), shrinks the copy schedule from `141` to `138` links (`215 -> 213` active rows, `14 -> 12` patterns, `S2_INACTIVE_MASKS 13 -> 12`), deletes rows `1018` and `1019`, replaces `merkle_node_compress_24` pair leaves with `pair_leaf_compress_24`, and bumps account/proof magic and bindings, the packages under `docs/v2-128/` are classified as follows:

| Package | Status under `V2-PIN-5` | Reason |
|---|---|---|
| `lean436/{P4..P10,Sound,ZK,Cost*,Geom*}` (`PROOF128.md`) | **Carries over unchanged** | `COLS = 30`, degree `27`, `THETA_LANES_W24 = 33`, `N = 2^21`, `q = 21`, `65,372` B proof, and `133.546341`-bit submission bound are unchanged. |
| `lean436/Pin3/` (`Campaign`, `High`, `Ranks`, `Upper`, `Priv/P11/Trace.lean`) | **Carries over unchanged** | `draws = 8,246`, `|B| = 220`, `Trace` (`119 x 220`, `d3773494...`), and the `130.242762`-bit bound (`9c08a45f...`) are unchanged. |
| `lean436/Pin3/` (`Layout`, `Priv/P11/{Mask,Helper,D}.lean`, `Priv/P12/*`) | **Regenerate** | Rows `1018` and `1019` become inactive (`215 -> 213`, `|H| = 809 -> 811`, `S2_INACTIVE_MASKS 13 -> 12`); right inverses are already certified in `v2_pin5_rank_right_inverse_certificate.json`. |
| `d1inst/` (`10` `.lean` files) | **Invalidated — re-port** | Hardcodes `ASPIS5F4`, `141` links, row `1018`/`1019` sentinel checks (`port.py`, `capture.py`, `Guard.lean`), and `V2-PIN-4` bindings. |
| `d1route/` (`12` `.lean` files) | **Invalidated — simplify / re-port** | Uses `sentinels`, `NoEmptyCommitment`, `sentinelAbort`, and `δ = sentinelAbortMass`; under Option B3 `GoodKey = True` (`delta = 0`), collapsing the abort charge. |
| `d1sound/` (`4` `.lean` files + `port.py`/`layout.py`) | **Invalidated — re-port** | Pins `141` links, `215` active rows, `d1Sentinels`, rows `1018`/`1019` (`Base.lean`), and `V2-PIN-4` `AspisV2`/`AspisV2Prover` externals. |
| `fgred/` (`9` `.lean` files) | **Invalidated — re-port** | Re-port against `V2-PIN-5` bindings and Option B3 pair-leaf compression (`PairLeafCR` + `PairLeafZeroPreimage`). |
| `funds5p/` (`5` `.lean` files + `prepare.py`) | **Invalidated — re-port** | Unlike `V2-PIN-4`, `AspisV2Pool` changed (`d9243c1d... -> 5b6689ea...`) along with `AspisV2` (`ece31aa1... -> 323ccaad...`); `PrepVault`, `PayoutWitness`, `Pin3Bridge`, `Pin3VerifierCpi`, and `prepare.py` must re-target `V2-PIN-5`. |
| `funds5/` (`22` `.lean` files) | **Superseded / invalidated** | Targeted pre-D1 `V2-PIN-3` Pool (`e8d69bd3...`); superseded by re-porting `funds5p/`. |
| `funds/`, `funds2/`, `funds3/`, `funds4/` | **Targeted `V2-PIN-2` — port directly to `V2-PIN-5`** | None targeted `V2-PIN-4`; update `UtxoConservation24.lean` from `NoEmptyCommitment` to `PairLeafCR` + `PairLeafZeroPreimage`. |
| `priv3/` (`4` `.lean` files + generators) | **Invalidated — re-port** | Update active-row mask (`213`), links (`138`), `live = 2,643`, and `Layout`/`Payment`/`Links`/`Checks`. |
| `model/` (`33` `.lean` files) and `model4/` (`30` `.lean` files) | **Invalidated — re-port** | Update `138` links, `12` patterns, `213` active rows, `ASPIS5F5`/`...-fg5`, `pair_leaf_compress_24` in `Blocks`/`Notes`/`Air`/`Terminal`, and `FGProver` (`6dd16b61...`). |
| `refine/`, `prover-refine*`, `bchlink/`, `campaign/`, `multirho/`, `prefix/`, `redirect*`, `unlink/`, `referee-funds/`, `replay/` | **Targeted `V2-PIN-2`/`3`/`4` — re-port to `V2-PIN-5`** | Re-target `AspisV2` (`323ccaad...`), `AspisV2Prover` (`6dd16b61...`), `AspisV2Pool` (`5b6689ea...`), and `V2-PIN-5` bindings/manifests. |

## 8. Fast verification (`pin_check5.sh`)

Run [pin_check5.sh](pin_check5.sh) to verify a worktree (and optionally build-host or local outputs) against `V2-PIN-5` without rebuilding. It checks the pinned base commit, `v2-pin1.sha256`, `v2-pin2.sha256`, the untouched entries of `v2-pin3.sha256`, `v2-pin4.sha256`, `v2-pin5.sha256`, both SBF v3 ELFs (`72256713...` and `48502802...`), all three reconstructed source trees, all three normalised LLBCs, all twelve emitted `.lean` module hashes, zero `sorry`/`axiom`/`opaque` across all three boundary files, toolchain commits, fixture hashes, exact rank and right-inverse certificates, and evidence JSON gates (matrix, linked chain, worst CU `<= 1,299,999`, negatives `188/188`, record negatives `61/61`, mutants `70/70`, `REF_M` `11/11`, forged proofs `3/3`). It explicitly rejects `V2-PIN-4` and `V2-PIN-1..3` ELFs and `Funs.lean` hashes.

```bash
# Check local worktree against V2-PIN-5
bash docs/v2-128/pin_check5.sh .

# Also verify build-host ELFs, three Aeneas emissions, tools and Aeneas.olean
bash docs/v2-128/pin_check5.sh . \
  --host BUILD_USER@BUILD_HOST \
  --verifier-emit /path/to/emit/verifier \
  --prover-emit /path/to/emit/prover \
  --pool-emit /path/to/emit/pool \
  --elf /path/to/elf/aspis_r1_cost_probe_program.so \
  --pool-elf /path/to/elf/aspis_pool.so \
  --tools-bin /path/to/tools/bin \
  --aeneas-lean /path/to/aeneas/backends/lean
```
