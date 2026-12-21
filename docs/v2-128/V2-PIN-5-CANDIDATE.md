> **Pin status (21 Dec 2026): V2-PIN-5-CANDIDATE (NOT promoted; prototype overlay only).** `V2-PIN-5-CANDIDATE` prototypes Option B3 of [SENTINEL.md](SENTINEL.md) (domain-separated pair-leaf compression with an explicit occupancy bit in lane `22`, removing every `cm[9] != 0` empty-leaf sentinel check) on top of `V2-PIN-4` ([V2-PIN-4.md](V2-PIN-4.md)). It pins the candidate verifier SBF v3 ELF (`72256713...`, `1,761,064` bytes, `-16,032` B vs `V2-PIN-4`, `-35,032` B vs `V2-PIN-3`) and candidate Pool SBF v3 ELF (`48502802...`, `505,272` bytes, `-40` B vs `V2-PIN-4`), both verified byte-identical on a clean rebuild. All frozen `V2-PIN-1`, `V2-PIN-2`, `V2-PIN-3`, and `V2-PIN-4` manifests and scripts remain untouched (`pin_check4.sh`: `35/35` passed). Charon/Aeneas extraction, Lean proof porting, and browser wallet updates are deliberately deferred until a lead promotion decision.

# Aspis V2-PIN-5 candidate: Option B3 domain-separated pair leaf, measurements, negative and mutation suites, and invalidation map

This candidate implements Option B3 of [SENTINEL.md](SENTINEL.md) as a reproducible Python source overlay layered on top of `V2-PIN-4` from pinned base Git commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` through [pin5/prepare_v2_pin5.sh](pin5/prepare_v2_pin5.sh) (unified verifier and Pool tree, `11` modified files verified against [pin5/pin5-sources.sha256](pin5/pin5-sources.sha256)) and [pin5/prepare_v2_pin5_prover.sh](pin5/prepare_v2_pin5_prover.sh) (prover tree, `9` modified files verified against [pin5/pin5-prover-sources.sha256](pin5/pin5-prover-sources.sha256)). Both scripts invoke [pin5/sentinel_v2_pin5.py](pin5/sentinel_v2_pin5.py) directly on top of `pin4/prepare_v2_pin4*.sh` without modifying any frozen `V2-PIN-1` through `V2-PIN-4` file.

Target not yet established. The objective is more than `128` bits of classical attack-work security without grinding, together with proof verification and pool settlement in one Solana transaction within `1,300,000` compute units (CU) after proof staging. Under Option B3, every canonical commitment in `M31^10` is accepted unconditionally (`delta = 0` identically), restoring the exact rational campaign privacy bound with refusal charged to **`130.242761971634553` bits** at `n = k = p_pub = 2^20`, `Q = 2^96` ([pin5/rank_cert_pin5.py](pin5/rank_cert_pin5.py)) while lowering worst-case `ASQ2` compute cost to **`1,274,148` CU** (`+25,851` CU headroom below `1,299,999`, saving `11,810` CU relative to `V2-PIN-4`). Establishing the full security contract for the compiled on-chain path still requires Charon/Aeneas extraction of `AspisV2`, `AspisV2Prover`, and `AspisV2Pool`, regenerating the `213`-active-row Lean rank certificates and porting the invalidated Lean modules catalogued in Section 5, updating the browser wallet (`docs/v2-128/wallet/`) to Option B3 leaf compression and unbiased rejection sampling in `hash_to_digest24`, an independent audit, multi-submission campaign soundness over shared hash logs, and correspondence across the Solana runtime, SBF compiler, and settlement boundary.

Throughout this document we label quantities as **measured** (observed directly from compiler, host prover, or signed LiteSVM runs on `BUILD_HOST`), **estimated** (derived from analytical worst-case CU bounds), or **proved** (established by direct source inspection, exact `GF(2^31 - 1)` elimination and right-inverse checks, or exact rational arithmetic).

## 1. Summary of `V2-PIN-5-CANDIDATE` changes relative to `V2-PIN-4`

Option B3 keeps proof length (`65,372` bytes), sumcheck degree (`27`), `THETA_LANES_W24 = 33`, `COLS = 30`, `AS2D` v2 deposit salt derivation, Option D1 parallel output-salt squeezes (Blocks `29` and `32`), and the single-transaction verification-plus-settlement contract unchanged, while simplifying the AIR and Pool:

1. **Domain-separated pair-leaf compression (`poseidon24.rs`, `pair_forest_w24.rs`).** Adds `PAIR_LEAF_COMPRESSION_TWEAK = M31(0x4153_1006)` (`MERKLE_NODE_COMPRESSION_V3_TWEAK + 1`) and `pair_leaf_compress_24(first, second, second_occupied)` setting `st[22] = second_occupied in {0, 1}` and `st[23] = PAIR_LEAF_COMPRESSION_TWEAK`. Single-output leaves (`AS2D` deposits and `Withdrawal` Block `33`) set `second = [0; 10]` and `second_occupied = 0`; two-output leaves (`PrivateTransfer` Block `33`) set `second = change_commitment` and `second_occupied = 1`. Internal Merkle nodes retain `st[22] = 0` and `st[23] = 0x4153_1005`, and `PAIR_EMPTY_ROOTS_24` is unchanged.
2. **Deletion of all `cm[9] == 0` sentinel rejections (`f5w24_types.rs`, `f5w24_trace.rs`, `pair_forest_w24.rs`).** Removes `cm[9] == M31::ZERO` checks from `PaymentPublic24::validate`, `PairLeafWitness24::{single_output, two_outputs}`, `build_common_24`, and `compute_deposit_append_w24` while preserving canonical `< P` checks on every limb.
3. **Simplified AIR occupancy and copy schedule (`f5w24_copy.rs`, `f5w24_terminal.rs`, `f5w24_weights.rs`, `f5w24_rank.rs`).** Deletes rows `1018` (`OUTPUT_OCCUPANCY_ROW_24`) and `1019` (`SENTINEL_ROW_24`) from the active constraint set, reducing row `1017` (`INPUT_OCCUPANCY_ROW_24`) to two degree-2 residuals (`z[0]*(z[0] - 1) = 0` and `z[1]*(1 - z[0]) = 0`) and adding a single copy link `InputLeafOccupancy` from row `1017` col `0` to Block `4` init lane `22`. The compiled schedule shrinks from `141` to **`138` links** (`276` endpoints), from `14` to **`12` patterns** (dropping `w2`, `lz12`, `lz9`; adding `lz22` as Pattern `11`), from `215` to **`213` active rows** (`|H| = 811`), from `32` to **`29` `N_GL`**, from `51` to **`45` `N_GPL`**, and from `13` to **`12` `S2_INACTIVE_MASKS`**. `B63_FREE` is preserved unchanged (`|B| = 220`, `|S| = 744`, `8,246` free base draws at `row < 1023`).
4. **Fail-closed format and verifier isolation (`pair_forest_accounts.rs`, `f5w24_types.rs`, `f5w24_format.rs`, `r1_pool_adapter_w24.rs`).** Bumps master/lane/checkpoint format versions `3 -> 4`, `LANE_ACCOUNT_24_VERSION 2 -> 3`, `MAGIC_CHECKPOINT_24 ASPF24C2 -> ASPF24C3`, `CHECKPOINT_ACCOUNT_24_VERSION 2 -> 3`, `ROOT_PAGE_24_VERSION 2 -> 3`, proof `MAGIC ASPIS5F4 -> ASPIS5F5`, `DOMAIN_TAG ...-fg4 -> ...-fg5`, `PROFILE_BINDING = db47c8a23d291b4f0e321af82fe566eee79868e5791355e653787952970519ef`, and `RELEASE_BINDING = 847c81e2b6aac3b14f5058b7b977f444431462a4c2ae07c58762e85376f13b14`. Pre-PIN-5 Pool accounts, registry entries, and proof headers fail closed.

## 2. Candidate artefacts and reproducible clean rebuilds (**measured**)

All builds ran on `BUILD_HOST` using Solana `cargo-build-sbf 2.3.0` (`--tools-version v1.57 --arch v3 --offline --locked -j 3`) and host Rust `1.94.1` inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` cgroups with zero swap. Both SBF v3 ELFs rebuilt byte-identically from a clean target directory.

| Artefact | Size / count | Clean rebuild wall (s) / RSS (KiB) / swaps | SHA-256 | Status |
|---|---|---|---|---|
| **Verifier SBF v3 ELF (`aspis_r1_cost_probe_program.so`)** | `1,761,064` B (`-16,032` B vs `V2-PIN-4`, `-35,032` B vs `V2-PIN-3`, `0` new stack diags) | `39.48` / `636,152` / `0` | `722567136051d4bf63a3b7e9cb0c4b372953b36a008c7553b29c7050df8f3a19` | **CANDIDATE (`V2-PIN-5`, byte-identical clean rebuild)** |
| **Pool SBF v3 ELF (`aspis_pool.so`)** | `505,272` B (`-40` B vs `V2-PIN-4`, `0` new stack diags) | `41.85` / `640,608` / `0` | `48502802b3051d76cdd08fbdfe09f8b60b3e3608550210ca6843060d634d7765` | **CANDIDATE (`V2-PIN-5`, byte-identical clean rebuild)** |
| Native proof fixtures (`v2_record_fixture`, `65,372` B, `672/672` mutations) | `withdrawal` / `transfer` | `5.80` / `42,404` / `0` and `5.90` / `42,580` / `0` | `b48fa2992d9f26ca055f6f171e41a23ebc63368ad7f478f259a9440f713f07f9` / `9f67d85f981563486676b212abd29fe06ef4878fef4a48cf320c7723b454e67b` | **CANDIDATE** |
| Source manifests | `11` verifier-pool files / `9` prover files | — | [pin5/pin5-sources.sha256](pin5/pin5-sources.sha256) / [pin5/pin5-prover-sources.sha256](pin5/pin5-prover-sources.sha256) | **VERIFIED** |

## 3. Exact `GF(2^31 - 1)` rank certificates and privacy accounting (**proved**)

Both [pin5/zk128_pin5.py](pin5/zk128_pin5.py) (`--source --minors`, [v2_pin5_zk128.json](v2-pin5-evidence/v2_pin5_zk128.json)) and [pin5/rank_cert_pin5.py](pin5/rank_cert_pin5.py) ([pin5/pin5-matrices.txt](pin5/pin5-matrices.txt), [v2_pin5_rank_right_inverse_certificate.json](v2-pin5-evidence/v2_pin5_rank_right_inverse_certificate.json)) pass against the reconstructed `V2-PIN-5-CANDIDATE` verifier-pool and prover trees:

- Layout verified from source: `138` copy links (`276` endpoints), `12` patterns, `213` active rows, `|H| = 811` inactive rows, `|B| = 220` common free rows, `|S| = 744` spare `D` columns, `S2_INACTIVE_MASKS = 12`, `8,246` free base draws (`row < 1023`), `8,273` total free base cells, `2,643` live field samples, `151,520,128 < 2^28` oracle calls.
- Exact `GF(2^31 - 1)` right-inverse certificates (`167,884` entries of `A * R = I mod p` verified): `Mask` (`92 x 744`, rank **`91`**, cert `dd1a6c3a9126...`), `D` (`416 x 744`, rank **`319`**, cert `3b567e7fe341...`), `Helper` (`254 x 811`, rank **`209`**, cert `6a07dd52e292...`), `Trace` (`119 x 220`, rank **`119`**, cert `207e5b539560...`, byte-identical to `V2-PIN-3`/`V2-PIN-4`).
- Privacy with refusal charged (`delta = 0`): single-proof exact sampler **`130.999813` bits** at `Q = 2^96`; campaign bound at `n = k = p_pub = 2^20`, `Q = 2^96` **`130.242761971634553` bits** (`620900 / 10^45 < D(2^20, 2^96) + 0 < 620901 / 10^45`, fraction SHA-256 `9c08a45f...`).

## 4. Signed LiteSVM CU, matrix, linked-chain, negative and mutation results (**measured**)

All runtime suites ran in LiteSVM on `BUILD_HOST` with signature verification enabled, verification and settlement in one Solana transaction after proof staging, strict `1,299,999`-CU budget, Pool ELF `48502802...` and verifier ELF `72256713...`, inside `6G/8G` zero-swap scopes. Every proof is `65,372` bytes. No deployments or network transactions were performed.

### 4.1 Peak CU by instruction type (**measured**)

| Instruction | Scope | `V2-PIN-4` CU | `V2-PIN-5` CU (measured) | Delta vs `V2-PIN-4` | Headroom below `1,300,000` | Source evidence |
|---|---|---:|---:|---:|---:|---|
| `AS2I` | SPL all `10` PDAs prefunded (genesis `105,587`) | `135,031` | `135,031` | `0` | `+1,164,969` | [v2_pin5_worst_lifecycle_probes.json](v2-pin5-evidence/v2_pin5_worst_lifecycle_probes.json) |
| `AS2D` v2 | SPL rollover `127 -> 128` prefunded, `0` B and `512` B payload (genesis `755,362`) | `762,843` | `762,865` | `+22` | `+537,135` | [v2_pin5_worst_lifecycle_probes.json](v2-pin5-evidence/v2_pin5_worst_lifecycle_probes.json) |
| `AS2C` | Prefunded checkpoint PDA, `8` lanes at `2^20`, `seq = u64::MAX - 1` (genesis `270,004`) | `272,224` | `272,224` | `0` | `+1,027,776` | [v2_pin5_worst_lifecycle_probes.json](v2-pin5-evidence/v2_pin5_worst_lifecycle_probes.json) |
| `ASQ2` (genesis matrix) | `SPL-withdrawal-fee37` from fresh empty pool | `1,277,623` | `1,262,606` | **`-15,017`** | **`+37,394`** | [v2_pin5_lifecycle_matrix.json](v2-pin5-evidence/v2_pin5_lifecycle_matrix.json) |
| `ASQ2` (8-payment matrix) | `SPL-withdrawal-fee37` (`f5w24_matrix`) | `1,278,629` | `1,265,331` | **`-13,298`** | **`+34,669`** | [v2_pin5_f5w24_matrix.json](v2-pin5-evidence/v2_pin5_f5w24_matrix.json) |
| `ASQ2` (worst-case search) | `pool_rol127_wc_max_odd_prefunded` (`1,500,000` trials, `[347,347,307]` sibs, `1,061` parents) | `1,285,958` | **`1,274,148`** | **`-11,810`** | **`+25,852`** (`+25,851` below `1,299,999`) | [v2_worst_cu_pin5.json](v2-pin5-evidence/v2_worst_cu_pin5.json) |

### 4.2 Eight-payment genesis lifecycle matrix and `f5w24_matrix` (**measured**, empty proof cache)

[pin5/v2_pin5_lifecycle_matrix.rs](pin5/v2_pin5_lifecycle_matrix.rs) (`37.73` s, `70,764` KiB RSS, `0` swaps, [v2_pin5_lifecycle_matrix.json](v2-pin5-evidence/v2_pin5_lifecycle_matrix.json)) bootstraps both native SOL (`AS2I = 93,090`, `9` `AS2D` peak `750,573`, `AS2C_0 = 265,490`, `AS2C_1 = 267,051`) and SPL (`AS2I = 105,587`, `9` `AS2D` peak `755,362`, `AS2C_0 = 270,004`, `AS2C_1 = 267,015`) pools from empty accounts and settles all eight freshly proved `ASQ2` payments (`attempt = 0`, `joint_ranks = [319, 320, 510, 510]`, `888`-byte `ASR24V01` return data, `replay_unchanged = true`). [v2_pin5_f5w24_matrix.json](v2-pin5-evidence/v2_pin5_f5w24_matrix.json) (`38.28` s, `66,172` KiB RSS, `0` swaps) confirms all `8/8` cases on the standalone matrix harness as well.

| Payment case | Genesis CU (measured) | `f5w24_matrix` CU (measured) | Genesis headroom below `1,300,000` | Tx bytes | Genesis proof SHA-256 prefix | Genesis return-data SHA-256 prefix |
|---|---:|---:|---:|---:|---|---|
| `SPL-transfer-fee0` | `1,243,327` | `1,240,329` | `+56,673` | `1,461` | `a0935bae26a7` | `af0cc94c6ef3` |
| `SPL-transfer-fee37` | `1,254,475` | `1,253,618` | `+45,525` | `1,626` | `1372f20d1c03` | `b1a6fcefed6b` |
| `SPL-withdrawal-fee0` | `1,254,409` | `1,255,443` | `+45,591` | `1,626` | `59530f5e4861` | `7db4a243c96f` |
| **`SPL-withdrawal-fee37`** | **`1,262,606`** | **`1,265,331`** | **`+37,394`** | **`1,659`** | `ab9e89961ff3` | `0903a08493dc` |
| `SOL-transfer-fee0` | `1,241,375` | `1,239,718` | `+58,625` | `1,461` | `2b2335fcccca` | `132b32d4662f` |
| `SOL-transfer-fee37` | `1,244,041` | `1,244,002` | `+55,959` | `1,527` | `d609ff227a6c` | `74d2ae282dfd` |
| `SOL-withdrawal-fee0` | `1,243,798` | `1,239,081` | `+56,202` | `1,527` | `a10650bd05af` | `affb26e91283` |
| `SOL-withdrawal-fee37` | `1,241,679` | `1,247,765` | `+58,321` | `1,560` | `a1bdc22a2631` | `f66eaf91a1f0` |

### 4.3 Linked two-spend chain (`v2_pin5_chain_fixtures`, **measured**)

[pin5/v2_pin5_chain_fixtures.rs](pin5/v2_pin5_chain_fixtures.rs) (`12.93` s, `70,368` KiB RSS, `0` swaps, [v2_pin5_chain_summary.json](v2-pin5-evidence/v2_pin5_chain_summary.json)) exercises both occupancy polarities end-to-end inside one SPL pool (`AS2I = 105,587` CU, `AS2C_0 = 270,008`, `AS2C_1 = 267,024`, `AS2C_2 = 265,552`):

1. **Step 1 (`AS2D` deposit `A = 1,000`):** `750,856` CU (`620` tx bytes), creating a single-output leaf (`occ = 0`).
2. **Step 2 (`ASQ2` transfer `A -> R(600) + C1(363) + fee(37)`):** `1,252,748` CU (`+47,252` headroom), spending slot `0` (`selected_second = false`, `occ = 0`), appending a two-output pair leaf (`occ = 1`) at lane `2` index `1`, proof `8434fcae4683...`, `672/672` mutations rejected, `replay_unchanged = true`.
3. **Step 3 (`ASQ2` withdrawal `C1(363) -> dest(250) + C2(76) + fee(37)`):** `1,264,808` CU (`+35,192` headroom), spending slot `1` of the Step-2 pair leaf (`selected_second = true`, `occ = 1`), appending a single-output leaf (`occ = 0`) at lane `3` index `1`, proof `ae8c6915a176...`, `672/672` mutations rejected, `replay_unchanged = true`.

### 4.4 Worst-case `ASQ2` search (`v2_worst_cu`, `1,500,000` trials/case, **measured** and **estimated** ceiling)

All `11/11` cases passed below `1,299,999` CU (`76.82` s, `65,892` KiB RSS, `0` swaps, [v2_worst_cu_pin5.json](v2-pin5-evidence/v2_worst_cu_pin5.json)).

| Case (`SPL-withdrawal-fee37`, `65,372`-byte proof) | Parents / odd / swaps | `V2-PIN-4` CU | `V2-PIN-5` CU (measured) | Delta vs `V2-PIN-4` | Headroom below `1,299,999` |
|---|---:|---:|---:|---:|---:|
| `adapter_spl5_fixture` | `1,025 / 488 / 92` | `1,212,506` | `1,199,188` | `-13,318` | `+100,811` |
| `adapter_spl5_wc_min_odd` (`[347,347,307]`) | `1,061 / 455 / 107` | `1,213,730` | `1,202,106` | `-11,624` | `+97,893` |
| `adapter_spl5_wc_max_odd` (`[347,347,307]`) | `1,061 / 573 / 89` | `1,214,799` | `1,203,261` | `-11,538` | `+96,738` |
| `pool_spl5_fixture_normal` | `1,025 / 488 / 92` | `1,278,629` | `1,265,331` | `-13,298` | `+34,668` |
| `pool_spl5_wc_min_odd_normal` (`[347,347,307]`) | `1,061 / 455 / 107` | `1,279,853` | `1,268,249` | `-11,604` | `+31,750` |
| `pool_spl5_wc_max_odd_normal` (`[347,347,307]`) | `1,061 / 573 / 89` | `1,280,922` | `1,269,404` | `-11,518` | `+30,595` |
| `pool_spl5_wc_max_odd_prefunded` (`[347,347,307]`) | `1,061 / 573 / 89` | `1,284,858` | `1,273,340` | `-11,518` | `+26,659` |
| `pool_gen0_wc_max_odd_normal` (`0 -> 1` genesis) | `1,061 / 524 / 112` | `1,281,645` | `1,269,635` | `-12,010` | `+30,364` |
| `pool_gen0_wc_max_odd_prefunded` (`0 -> 1` + prefund) | `1,061 / 524 / 112` | `1,285,581` | `1,273,571` | `-12,010` | `+26,428` |
| `pool_rol127_wc_max_odd_normal` (`127 -> 128` rollover) | `1,061 / 530 / 116` | `1,282,022` | `1,270,212` | `-11,810` | `+29,787` |
| **`pool_rol127_wc_max_odd_prefunded` (heaviest path)** | **`1,061 / 530 / 116`** | **`1,285,958`** | **`1,274,148`** | **`-11,810`** | **`+25,851`** |

Applying the conservative analytical allowances of [V2-PIN.md](V2-PIN.md) (`455 * 9.5 = 4,323` CU for unreachable odd siblings, `<= 400` CU for Shell-sort movement, and `<= 1,300` CU for five extra SHA-256 query-scan blocks) yields an **estimated** analytical worst-case ceiling of **`1,280,171` CU** (`+19,828` CU headroom below `1,299,999` CU, compared with `+8,018` CU under `V2-PIN-4`).

### 4.5 Differential, negative and single-check mutation suites (**measured**)

1. **`f5h_diff` (`0.14` s, `2,640` KiB RSS, `0` swaps).** Passed Plonky3 KAT, `21`-level empty roots, Poseidon24 quad AIR, dual-copy shared-selector vs literal, `1,024`-row vanishing, `H1`/`H2` zero sums, `6/6` trace perturbations, all Option D1 salt perturbations, all Option B3 pair-leaf/occupancy perturbations (`64[22]`, `64[23]`, `528[22]`, `528[23]`, `1017[0]`, `1017[1]`, withdrawal Block `33` occ/right/tweak), and positive acceptance of both the real `cm[9] == 0` preimage and `[0; 10]`.
2. **`v2_record_fixture` (`5.80` s withdrawal, `5.90` s transfer, `42,580` KiB RSS, `0` swaps).** `prove_ms = 4,958.55` ms (`withdrawal`) and `5,058.79` ms (`transfer`), `attempt = 0`, `joint_ranks = [319, 320, 510, 510]`, `base_trace_guard = 27x119`, **`672/672` mutations rejected** on each.
3. **`v2_record_negative` (`61/61` passed, `19.40` s, `51,488` KiB RSS, `0` swaps, [v2_record_negative_pin5.json](v2-pin5-evidence/v2_record_negative_pin5.json)).** `55` negative rejections with state unchanged and `6` positive controls peaking at `1,269,267` CU (`pool_marker_prefunded_succeeds`).
4. **`v2_pin5_negative` (`185/185` passed: `167` negative, `18` positive, `71.73` s, `77,532` KiB RSS, `0` swaps, [v2_pin5_negative.json](v2-pin5-evidence/v2_pin5_negative.json)).** Retains every inherited Pool and verifier check, adds live on-chain `AS2D` acceptance of the real `cm[9] == 0` SPL deposit preimage (`as2d_b3_zero_lane9_commitment_accepted`, verifying exact `pair_leaf_compress_24(&z_cm, &[0; 10], false)` root and frontier), verifies `PaymentPublic24::validate` accepts `cm[9] == 0` and `[0; 10]` (so unproved zero-`cm[9]` commitments reach real verifier CPI rather than Pool sentinel rejection), tests forged-trace AIR and prover rejection on Block `4`/`33` legacy tweak, transfer `occ = 0`, withdrawal `occ = 1`, withdrawal nonzero second slot, and empty-second-slot spend (`occ = 0, selected_second = 1`), and confirms fail-closed rejection of `V2-PIN-4` master (`v3`), lane (`v2`), checkpoint (`ASPF24C2`), root-page (`v2`), `PROFILE_BINDING`/`RELEASE_BINDING`, and proof magic (`ASPIS5F4`).
5. **`run_mutations_pin5.py` (`60/60` mutants killed, `889.78` s, `536,604` KiB RSS, `0` swaps, [v2_pin5_mutations.json](v2-pin5-evidence/v2_pin5_mutations.json)).** Kills `19/19` `M01..M19`, `15/15` `R01..R15`, `3/3` `L01..L03`, `11/11` inherited Faerie Gold Pool mutants (`FG01`, `FG03..FG12`), `6/6` Option B3 Pool mutants (`B3P01` legacy node tweak on `AS2D`, `B3P02` `occ = true` on `AS2D`, `B3P03..B3P06` `V2-PIN-4` master/lane/checkpoint/root-page version isolation), and `6/6` Option B3 + D1 verifier mutants (`B3V01` `ASPIS5F4` magic, `B3V02` `V2-PIN-4` bindings, `B3V03` salt domain tag, `B3V04` Block `29` fixed, `B3V05` pair-leaf tweak `+1`, `B3V06` Block `33` occupancy bit).

## 5. Invalidation assessment if promoted beyond `V2-PIN-4`

Because Option B3 updates both the verifier/prover AIR and Pool `AS2D` leaf compression (`pair_forest_w24.rs`, `pair_forest_accounts.rs`, `f5w24_types.rs`), promotion would require:

- **All three Charon/Aeneas extractions** (`AspisV2`, `AspisV2Prover`, `AspisV2Pool`) regenerated from `pin5/prepare_v2_pin5*.sh`.
- **Lean privacy rank certificates (`Priv/P11/`):** regenerate `Mask.lean`, `D.lean`, and `Helper.lean` from the already-verified `213`-active-row certificates in [v2_pin5_rank_right_inverse_certificate.json](v2-pin5-evidence/v2_pin5_rank_right_inverse_certificate.json); `Trace.lean` carries over byte-identically.
- **Lean model and conservation proofs (`model/`, `model4/`, `funds/`, `funds5p/`):** update the compiled copy-link predicate (`141 -> 138` links, `14 -> 12` patterns), replace `NoEmptyCommitment` with `PairLeafCR` + `PairLeafZeroPreimage` in `UtxoConservation24.lean`, update `D1Route` to `GoodKey = True` (`delta = 0`), and re-port `Pin3Bridge` / `Pin3VerifierCpi` against the new `AspisV2` and `AspisV2Pool` extractions and bindings.
- **Browser wallet (`docs/v2-128/wallet/`):** switch leaf digesting to `pair_leaf_compress_24`, delete `EmptySlotSentinel` refusal and `flow_deposit` retry logic, replace `hash_to_digest24` with unbiased `31`-bit rejection sampling, bump `PROFILE_BINDING` / `RELEASE_BINDING` and ELF hashes, and rerun the browser E2E and adversarial suites.
