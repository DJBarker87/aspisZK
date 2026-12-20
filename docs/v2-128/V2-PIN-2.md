> **Status (lead, 20 Dec 2026): PIN OF RECORD.** Promoted after the independent re-referee [REFEREE-PIN2-B.md](REFEREE-PIN2-B.md) returned PROMOTE-WITH-SCOPE. Pool ELF `af42551c...`, verifier ELF `86bd5702...` (unchanged from V2-PIN-1), `AspisV2Pool/Funs.lean` `19acebaa...`. V2-PIN-1's Pool (`a0f5175f...`) is SUPERSEDED: it accepts a caller-chosen nullifier-marker bump and allows a double spend. Scope condition (harness only, no source change): ten referee mutants (R02-R05, R07-R10, R13, R15) are not yet killed by the negative tests; that gate must close before any deployment. Earlier candidate history follows.
>
> **Candidate status (repaired after REFEREE-PIN2.md, awaiting independent re-refereeing).** This candidate repairs every finding (F1 to F5) reported in [REFEREE-PIN2.md](REFEREE-PIN2.md) against the rejected Pool ELF `b3a7ba3e...` and replaces the Pool artefact pin with `af42551c...` while keeping the `V2-PIN-1` verifier ELF (`86bd5702...`) byte-identical. `V2-PIN-1` remains the pin of record until promotion, though the `V2-PIN-1` Pool ELF (`a0f5175f...`) also contains Findings F1 and F2 as demonstrated in Section 2 below.

# Aspis V2-PIN-2: frozen width-24 Pool lifecycle, security repairs and artefact pin

`V2-PIN-2` freezes the repaired width-24 Aspis V2 Pool (`programs/aspis-pool`) alongside the byte-identical `V2-PIN-1` rewritten Circle STARK verifier (`86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d`, `1,751,744` bytes) and pass-11 prover (`AspisV2Prover`, `Funs.lean` `4dced9af...`). Both programs reconstruct deterministically from pinned base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` through the ordered `V2-PIN-1` overlay chain (`prepare_v2_record.sh`, `extract/rewrite.py`, `extract/legacy.py`) followed by the Pool overlay [pin2/pool_v2_pin2.py](pin2/pool_v2_pin2.py). All edits in `V2-PIN-2` reside inside `programs/aspis-pool/src/{pair_forest.rs,pair_forest_w24.rs,processor.rs}`. The repaired Pool SBF v3 ELF `af42551c000e2e5a50204fdf8f72d8885a114831614e84a727cbb0968486f640` (`505,440` bytes) supersedes both the `V2-PIN-1` Pool ELF (`a0f5175f...`, `411,544` bytes) and the rejected first `V2-PIN-2` candidate (`b3a7ba3e...`, `505,168` bytes). The earlier pre-rewrite record verifier ELF `26413556...` remains superseded, and all `V2-PIN-1` files in `v2-pin1.sha256` remain untouched.

Target not yet established. The objective is more than 128 bits of classical attack-work security without grinding and at most `1,300,000` compute units (CU) for verification and pool settlement in one Solana transaction after proof staging. In the exact-field model of [PROOF128.md](PROOF128.md) every STARK and interactive oracle proof term exceeds 128 bits and their sum gives `133.546341` bits per submission without grinding, while SHA-256 binding sits at the generic `2^128` birthday scale and the single-proof statistical distance bound in [ZK128.md](ZK128.md) is below `2^(-130.9998)` at `Q <= 2^96` external random-oracle queries. Establishing the contract for the compiled on-chain path still requires complete accepted-run refinement of the emitted verifier (`AspisV2/Funs.lean`) to the soundness model, prover refinement (`AspisV2Prover/Funs.lean`) to the privacy model, Pool funds-preservation refinement of the repaired `AspisV2Pool/Funs.lean` (`19acebaa...`, including the width-24 lifecycle handlers and the account-write boundary assumptions), a concrete campaign bound accounting for shared hash logs and binding assumptions, cross-call entropy freshness in production wallets, and correspondence across the Solana runtime, SBF compiler and pool settlement boundary.

Throughout this document we label quantities as **measured** (observed directly from compiler, extractor, Lean or signed LiteSVM execution on `BUILD_HOST`), **estimated** (computed from measured CU slopes), or **proved** (established by direct source inspection or existing theorem citations).

## 1. Scope of `V2-PIN-2` and remediation of `REFEREE-PIN2.md` findings

`V2-PIN-2` completes the width-24 Pool lifecycle (`AS2I` initialise, `AS2D` deposit, `AS2C` checkpoint and `ASQ2` terminal spend), routes every Pool write, post-CPI read and return-data read through V1 `crate::account_write` under the full V1 audit Cargo feature set (`v7-pair-forest-one-tx-candidate,r1-split-checkpoint`), verifies verifier return data before Stage 5 custody settlement, and fixes all five findings raised in [REFEREE-PIN2.md](REFEREE-PIN2.md).

1. **Finding F1 (Critical): deterministic B1 nullifier marker and full bump-hint audit.** In `ASQ2`, `prepare_marker_account_24` previously accepted a caller-supplied `marker_bump` byte and checked only `stored_bump_address_matches`, which calls `Pubkey::create_program_address` and permits roughly 128 distinct off-curve marker addresses for one `(master, nullifier)` pair. We replaced that PDA marker with V1's deterministic zero-bump B1 `Pubkey::create_with_seed` marker (`programs/aspis-pool/src/nullifier.rs:137-166, 289-319`, `processor.rs:850-919`), deriving the 32-byte ASCII seed by 7-bit packing the first 28 bytes of `SHA-256("aspis-marker-seed-24" || master || canonical 40-byte nullifier)` and creating or funding the marker through `create_or_allocate_with_seed_copy_with_rent_v1` signed by the canonical `master` PDA (`master.bump`). Each `(program_id, master, nullifier)` triple now maps to exactly one marker address, and `marker_bump` is removed from `ASQ2` instruction data (`W24_BUMP_HINTS_BYTES` shrinks from `5` to `4`, holding `[current_page_bump, next_page_bump, vault_auth_bump, vault_bump]`). We audited every remaining bump check across `pair_forest_w24.rs`, `history.rs` and `vault.rs` (**proved** by source inspection): `master`, `lane` and `checkpoint` PDAs are created exclusively by `AS2I` and `AS2C` at canonical bumps from `Pubkey::find_program_address` and authenticated on read via their stored canonical bumps only after confirming Pool ownership; `vault_authority` checks the caller hint directly against `Pubkey::find_program_address` (`vault.rs:633-638`); and `vault_token_account`, `native_vault`, `current_page` and `next_page` are created exclusively at canonical bumps by `AS2I` and `AS2D`, while `ASQ2` never creates them and requires existing Pool ownership or canonical vault-authority ownership.
2. **Finding F2 (Medium): restored verifier loader and policy-owner checks.** In `ASQ2`, `validate_verifier_and_proof_accounts_w24` retains the `AuthorizedVerifierSelectionV1` returned by `authenticate_verifier_selection_v1` and enforces `supported_verifier_loader_24(verifier_acct.owner)` (`bpf_loader`, `bpf_loader_upgradeable` or `loader_v4`), `auth.matches_verifier_owner(verifier_acct.owner)`, and `auth.matches(...)`, matching V1 `pair_forest_dispatch.rs:64-75, 221-244`. Negative tests `asq2_f2_verifier_unsupported_loader` and `asq2_f2_verifier_policy_loader_mismatch` verify rejection with `InvalidVerifierProgramAccount` (`0x41532027`) and kill single-check mutants `M17` and `M18`.
3. **Finding F3 (Medium): strengthened negative suite killing 15/15 referee mutants and 19/19 total mutants.** We strengthened [pin2/v2_pin2_negative.rs](pin2/v2_pin2_negative.rs) from `93` to `111` tests (`97` negative, `14` positive) and added a minimal reproducible SBF v3 verifier stub [pin2/bad_ret_stub.py](pin2/bad_ret_stub.py) (`bad_ret_verifier.so`, `16,360` bytes, SHA-256 `9963666e...`) that emits `888` bytes of malformed return data (`[0xEE; 888]`) via `set_return_data` and exits `Ok(())`. Test `asq2_nonempty_bad_return_data_before_spl_custody_cpi` invokes `bad_ret_verifier.so` so that Stage 4 (`verify_return_data_w24`) fails on non-empty return data while confirming zero `Tokenkeg` CPI invocations in the transaction logs, killing `M12`. Exact error assertions and target-lane derivation at `amount = VALUE_LIMIT` kill `M01`, `M05` and `M14`. Running [pin2/run_mutations_pin2.py](pin2/run_mutations_pin2.py) killed `15/15` referee mutants (`M01..M15`) and `4/4` new remediation mutants (`M16..M19`), giving `19/19` (`100%`, **measured** in [v2_pin2_mutations.json](v2-pin2-evidence/v2_pin2_mutations.json)).
4. **Finding F4 (Low): rejected non-zero unused vault hints on zero-fee transfers.** `validate_terminal_fee_and_hints_w24` checks `fee_amount < VALUE_LIMIT` and rejects any zero-fee private transfer (`!withdrawal && !has_fee`) carrying `vault_auth_bump != 0 || vault_bump != 0` with `InvalidInstructionData`, matching V1 `pair_forest.rs:2602`. Negative tests `asq2_f4_zero_fee_transfer_nonzero_vault_auth_hint` and `asq2_f4_zero_fee_transfer_nonzero_vault_hint` verify rejection with state unchanged and kill `M19`.
5. **Finding F5 (Low): implemented full V1 encrypted-note payload parity in `AS2D`.** Rather than leaving `AS2D` at a fixed 92-byte instruction without wallet-discovery transport, we restored V1 `deposit_transport.rs:107-167` parity in `AS2D`: a 96-byte header carrying a `u16` payload length and two zero reserved bytes followed by `0..=512` opaque encrypted-note bytes (`POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES = 512`), rejecting lengths above `512` with `InvalidEncryptedNotePayload` and declared/actual length mismatches with `InvalidInstructionData`. Measured CU overhead on the heaviest deposit path (`as2d_spl_rollover_127_prefunded` vs `as2d_spl_rollover_127_prefunded_512b_payload`) is `0` CU (`730,059` CU in both cases, `+569,941` below `1,300,000`).

## 2. Explicit `V2-PIN-1` F1 vulnerability status and unfixed-ELF proof of remediation

Direct source inspection (**proved**) and signed LiteSVM execution (**measured** in [v2_pin2_unfixed_and_pin1_exploit.json](v2-pin2-evidence/v2_pin2_unfixed_and_pin1_exploit.json) via [pin2/v2_pin2_probes.rs](pin2/v2_pin2_probes.rs)) establish that `V2-PIN-1`'s Pool ELF (`a0f5175f...`, generated by `docs/v2-128/f5h_settlement.py:866, 1343-1380, 1768, 1846-1851`) carries the exact same critical F1 marker-bump vulnerability and the same F2 verifier-loader omission (`f5h_settlement.py:1858`) as the rejected `V2-PIN-2` candidate (`b3a7ba3e...`). `V2-PIN-1` already rejected non-zero vault hints on zero-fee transfers (`f5h_settlement.py:1449-1453`), whereas the rejected `V2-PIN-2` candidate had dropped that check (F4).

Running the identical LiteSVM exploit against both unfixed ELFs (two native SOL deposits of `1,000,000,000` lamports each for an attacker and a victim, followed by three `ASQ2` withdrawals of `400,000,000` lamports plus `37,000,000` fee spending the same attacker note and nullifier under distinct off-curve bumps `255`, `251` and `248`) drained `311,000,000` lamports directly from the victim's deposit on both `b3a7ba3e...` and `a0f5175f...`. The same probe confirmed F2 bypass on both ELFs (`BPFLoader2` verifier invoked via CPI without `InvalidVerifierProgramAccount`) and confirmed F4 acceptance on `b3a7ba3e...` (`1,241,221` CU). On the repaired `V2-PIN-2` Pool ELF (`af42551c...`), the first B1 spend succeeds at `1,248,049` CU while replaying the same B1 marker (`asq2_f1_replay_same_b1_marker`), passing any alternate-bump PDA (`255`, `251`, `248` in `asq2_f1_second_spend_pda_bump_*`), or sending the legacy 5-byte hint layout (`asq2_f1_old_5byte_marker_bump_hint_rejected`) is rejected with state unchanged.

| Target Pool ELF | F1 triple-spend (`255`, `251`, `248`) | Vault outflow / victim lamports stolen | F2 `BPFLoader2` policy mismatch | F4 non-zero zero-fee hints |
|---|---|---:|---|---|
| `V2-PIN-1` (`a0f5175f...`) | **Exploited** (`1,243,922` / `1,246,723` / `1,245,546` CU) | `1,311,000,000` / `311,000,000` | **Bypassed** (verifier CPI ran) | Rejected (`InvalidInstructionData`) |
| Rejected `V2-PIN-2` (`b3a7ba3e...`) | **Exploited** (`1,244,160` / `1,246,961` / `1,245,784` CU) | `1,311,000,000` / `311,000,000` | **Bypassed** (verifier CPI ran) | **Accepted** (`1,241,221` CU) |
| **Repaired `V2-PIN-2` (`af42551c...`)** | **Blocked** (1st B1 spend `1,248,049` CU; 2nd/PDA/5B rejected) | `0` stolen | **Rejected** (`0x41532027`) | **Rejected** (`InvalidInstructionData`) |

## 3. Invalidation assessment relative to `V2-PIN-1`

Following Section 8 of [V2-PIN.md](V2-PIN.md), every obligation is classified explicitly below.

1. **Source and extraction pins.** All 170 files in [v2-pin1.sha256](v2-pin1.sha256), the `AspisV2` verifier source tree (`de79da20...`), the `AspisV2Prover` prover source tree (`29144bdd...`), their normalised LLBCs (`a5909fc8...` and `a0699210...`), and all eight raw verifier and prover `.lean` modules (`d43f8547...`, `4dced9af...`, and companions) are **preserved byte for byte**. The Pool source tree (`AspisV2PoolPin2`, `850` files, `e04cc1a7...`), the three modified Pool sources ([pin2/pool-sources.sha256](pin2/pool-sources.sha256)), the Pool normalised LLBC (`1,259` declarations, `ded7f17c...`), the four raw `AspisV2Pool/*.lean` modules (`Funs.lean` `19acebaa...`), and the Pool boundary inventory ([pin2/pool-boundaries.txt](pin2/pool-boundaries.txt)) were **re-executed and pinned fresh** across two independent identical strict runs.
2. **Formal proofs and refinement modules.** Because no verifier, prover, statement or core file changed and all toolchain versions (Charon, Aeneas, Lean `4.36.0-rc2`, Mathlib) are unchanged, all committed verifier and prover Lean model manifests (`docs/v2-128/lean/*.sha256`) and verifier/prover refinement runs (`docs/v2-128/refine/*runs.tsv`) remain **valid without re-execution**. Future Lean funds-preservation proofs over `AspisV2Pool` must target the repaired `V2-PIN-2` emission (`Funs.lean` `19acebaa...`) and audit `#print axioms` against the nine explicit `Aspis` boundaries in [pin2/pool-boundaries.txt](pin2/pool-boundaries.txt).
3. **Compiled SBF binaries and runtime suites.** The verifier SBF v3 ELF was rebuilt cleanly from the reconstructed `V2-PIN-2` tree (`32.27` s, `636,744` KiB RSS, `0` swaps) and matched `V2-PIN-1` **byte for byte** (`86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d`, `1,751,744` bytes); `oct_test`, `f5h_diff` and the 672-mutation native verifier suites remain valid. The Pool SBF v3 ELF (`af42551c...`, `505,440` bytes, `28.56` s, `639,032` KiB RSS, `0` swaps, `0` diagnostics in `pair_forest_w24.rs`) changed, so all seven on-chain runtime suites and all 19 single-check mutations were **re-executed** against `af42551c...` and `86bd5702...`.
4. **Prover privacy and timing checks.** No prover source or toolchain component changed, so all `V2-PIN-1` prover privacy, rank-rejection, timing and browser entropy results remain **preserved**.

## 4. Reproducible overlay chain, pinned toolchains and artefact hashes

[pin2/prepare_v2_pin2.sh](pin2/prepare_v2_pin2.sh) reconstructs the `V2-PIN-2` tree from pinned base Git commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` by executing `prepare_v2_record.sh` (Stages 0 to 9), `extract/rewrite.py` and `extract/legacy.py` (Stage 11 verifier rewrites, checked against `extract/rewritten.sha256`), and [pin2/pool_v2_pin2.py](pin2/pool_v2_pin2.py) (checked against [pin2/pool-sources.sha256](pin2/pool-sources.sha256)). [pin2/patch_harnesses.py](pin2/patch_harnesses.py) adapts scratch copies of the frozen `V2-PIN-1` harnesses (`f5w24_matrix.rs`, `v2_record_negative.rs`, `v2_worst_cu.rs`) to the B1 nullifier marker and 4-byte bump hints without modifying any file in `v2-pin1.sha256`. All 26 `V2-PIN-2` overlay, driver, receipt and evidence files are hashed in [v2-pin2.sha256](v2-pin2.sha256).

Every compiler, translator and proof-assistant binary matches `V2-PIN-1` identically ([pin2/versions.txt](pin2/versions.txt) and `extract/tools.sha256`): host Rust `1.94.1`, Charon Rust `nightly-2026-09-17` (`rustc 1.100.0-nightly 923c95cdf`), Solana `cargo-build-sbf 2.3.0` (`--tools-version v1.57 --arch v3`), Charon `0.1.315` (`57aa2359...` / `6a6552bc...`), Aeneas `0d21a9ec7bbbb110110cacc14464a47fd71c8705` (`230ee9f0...`, `Aeneas.olean` `1847435c...`), Lean `4.36.0-rc2` (`b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`) and Mathlib `9d581dfff2e41de989072ea63abf3daf69311520`.

| Artefact | Size or count | SHA-256 | Status |
|---|---|---|---|
| **Pool SBF v3 ELF (`aspis_pool.so`)** | `505,440` bytes (`--features v7-pair-forest-one-tx-candidate,r1-split-checkpoint`, `0` diagnostics in `pair_forest_w24.rs`) | `af42551c000e2e5a50204fdf8f72d8885a114831614e84a727cbb0968486f640` | **PINNED (`V2-PIN-2` repaired)** |
| Rejected first `V2-PIN-2` Pool ELF | `505,168` bytes | `b3a7ba3e7b541e03d34adcea50a4fd8b5fc7d5b88b2ad13ebff70f24ec2cfa3d` | **REJECTED (`REFEREE-PIN2.md`, F1/F2/F4)** |
| Earlier `V2-PIN-1` Pool SBF v3 ELF | `411,544` bytes | `a0f5175f7b1bba93b6b658e0ac274540b9b7547b323bd797ce1d415f2632e16b` | **SUPERSEDED for `V2-PIN-2` (carries F1/F2)** |
| **Rewritten verifier SBF v3 ELF (`aspis_r1_cost_probe_program.so`)** | `1,751,744` bytes (`--features aspis`) | `86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d` | **BYTE-IDENTICAL to `V2-PIN-1`** |
| Earlier pre-rewrite verifier ELF ([V2-RECORD.md](V2-RECORD.md)) | `1,749,208` bytes | `26413556643c199929b383d1a0d656436561caf43807e9408f90cc9322bf82f5` | **SUPERSEDED** |
| Reconstructed `V2-PIN-2` source tree (`AspisV2PoolPin2`) | `850` files | `e04cc1a792633cdd5835f9b27f257d58c08baf79eca5f4a1891c97e2016074c4` | **PINNED (`V2-PIN-2` repaired)** |
| Pool normalised LLBC (`AspisV2Pool`, runs 1 and 2 identical) | `1,259` function declarations (`has_errors = false`) | `ded7f17cd475af3c2fe1cb4a7b18089a7e6bb16c4dcb0481543e842551b463cd` | **PINNED (`V2-PIN-2` repaired)** |
| Pool `AspisV2Pool/Funs.lean` (runs 1 and 2 identical) | `0` Aeneas errors, `0` Lean errors, `0` `sorry`/`axiom`/`opaque` | `19acebaa3332f0b5222d71c257a352b610c570575e0aec3c9068f543caf50d9b` | **PINNED (`V2-PIN-2` repaired)** |
| Pool `AspisV2Pool/FunsExternal_Template.lean` | `0` Lean errors (`10` std, `38` SDK-runtime, `9` explicit `Aspis` boundaries) | `ec2903ec8c2f5a234c9293dd86a10b345f49b9b4c280b5f6e19b15d146305717` | **PINNED (`V2-PIN-2` repaired)** |
| Pool `AspisV2Pool/Types.lean` (runs 1 and 2 identical) | `0` Aeneas errors, `0` Lean errors, `0` `sorry`/`axiom`/`opaque` | `03cdf99dedf165ea67cdea6ab2f5c04bbad203b41bd0331f2f019c74005d2e78` | **PINNED (`V2-PIN-2` repaired)** |
| Pool `AspisV2Pool/TypesExternal_Template.lean` | `0` Lean errors (`6` std, `3` SDK-runtime) | `35a52c2ffa51af11791d917a487cb85fa2097fc10ac9af09e4a0d7e062b6f6f4` | **PINNED (`V2-PIN-2` repaired)** |
| Verifier `AspisV2` (`Funs.lean` `d43f8547...`) and Prover `AspisV2Prover` (`Funs.lean` `4dced9af...`) | Unchanged from `V2-PIN-1` | See [V2-PIN.md](V2-PIN.md) Section 4 | **BYTE-IDENTICAL to `V2-PIN-1`** |

## 5. Strict Charon, Aeneas and Lean `4.36.0-rc2` Pool extraction (two identical runs)

An initial strict extraction of the repaired Pool before helper factoring stalled in `process_pair_forest_terminal_w24` above `11` GiB RSS because the compound guard `if !withdrawal && !has_fee && (vault_auth_bump != 0 || vault_bump != 0)` created three non-returning continuation paths and multiplied all downstream symbolic states in Aeneas. Factoring fee/hint validation (`validate_terminal_fee_and_hints_w24`), delivery-carrier validation (`validate_delivery_carrier_w24`), and verifier/proof authentication (`validate_verifier_and_proof_accounts_w24`) into three `#[inline(always)]` helpers eliminated that path multiplication and reduced peak Aeneas memory below the rejected `V2-PIN-2` baseline (`3.86` GiB vs `6.00` GiB) without changing on-chain compute units.

We ran [pin2/emit_v2_pin2_pool.sh](pin2/emit_v2_pin2_pool.sh) in `strict` mode (`-abort-on-error`, `LC_ALL=C`, `ASPIS_TOOL_HASHES=check`) twice in two separate fresh directories on `BUILD_HOST`, each step inside its own `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` cgroup with `-j3` and zero swap. Both runs reconstructed identical `850`-file source trees (`e04cc1a7...`), emitted identical `1,259`-declaration normalised LLBCs (`ded7f17c...`), produced zero Aeneas errors and zero Lean `4.36.0-rc2` errors across all four modules, and matched byte for byte on `raw.sha256`, `boundaries.txt` and `tree.tsv`. The nine `Aspis` external boundaries in [pin2/pool-boundaries.txt](pin2/pool-boundaries.txt) remain exclusively the nine explicit `--opaque` V1 runtime hooks (`write_account_data_v1`, `transfer_lamports_v1`, `invoke_copy_v1`, `invoke_copy_two_v1`, `invoke_signed_copy_v1`, `invoke_signed_copy_owner_and_account_v1`, `invoke_signed_copy_two_v1`, `invoke_for_return_data_v1`, `runtime_stack_height_v1`).

| Step (`emit_v2_pin2_pool.sh strict`) | Run 1 wall (s) / RSS (KiB) | Run 2 wall (s) / RSS (KiB) | Exit / Swaps | Result (measured) |
|---|---|---|---|---|
| Charon (`process_instruction`, full V1 audit features) | `57.47` / `873,160` | `61.46` / `864,128` | `0` / `0` | `1,259` decls, `has_errors = false`, normalised LLBC `ded7f17c...` |
| Inventory (`out.llbc` normalisation) | `1.17` / `860,332` | `1.27` / `860,528` | `0` / `0` | Normalised SHA-256 identical across both runs |
| Aeneas (`-abort-on-error`, `-max-recdepth 4096`) | `210.16` / `4,048,456` | `230.16` / `4,048,812` | `0` / `0` | `0` errors; all four `.lean` hashes identical across both runs |
| Lean `4.36.0-rc2` `TypesExternal` / `Types` | `0.90` / `1,472,284`; `3.76` / `1,735,780` | `0.83` / `1,475,340`; `4.54` / `1,705,572` | `0` / `0` | `0` errors, `0` `sorry`/`axiom`/`opaque` in `Types.lean` |
| Lean `4.36.0-rc2` `FunsExternal` / `Funs` | `0.91` / `1,503,012`; `22.75` / `2,436,088` | `0.97` / `1,493,944`; `23.35` / `2,443,444` | `0` / `0` | `0` errors, `0` `sorry`/`axiom`/`opaque` in `Funs.lean` |

## 6. Signed LiteSVM lifecycle, negative, mutation and worst-case CU measurements

All runtime suites ran in LiteSVM with transaction signature verification enabled, verification and settlement in one Solana transaction after proof staging, the strict `1,299,999`-CU budget, the repaired `V2-PIN-2` Pool ELF (`af42551c...`) and the byte-identical `V2-PIN-1` verifier ELF (`86bd5702...`). No deployments or network transactions were performed.

### Peak CU by instruction type (measured, every instruction in one transaction below `1,300,000` CU)

| Instruction | Scope | Peak CU (measured) | Headroom below `1,300,000` | Source evidence |
|---|---|---:|---:|---|
| `AS2I` (initialise) | SPL all `10` PDAs prefunded, `decimals = 13` (genesis SPL `105,587`) | `135,031` | `+1,164,969` | [v2_pin2_worst_lifecycle_probes.json](v2-pin2-evidence/v2_pin2_worst_lifecycle_probes.json) |
| `AS2D` (deposit) | SPL page rollover `127 -> 128` prefunded, `0` B and `512` B payload (genesis SPL `725,527`) | `730,059` | `+569,941` | [v2_pin2_worst_lifecycle_probes.json](v2-pin2-evidence/v2_pin2_worst_lifecycle_probes.json) |
| `AS2C` (checkpoint) | Prefunded checkpoint PDA, all `8` lanes at `2^20`, `seq = u64::MAX - 1` (genesis SPL `269,987`) | `272,224` | `+1,027,776` | [v2_pin2_worst_lifecycle_probes.json](v2-pin2-evidence/v2_pin2_worst_lifecycle_probes.json) |
| `ASQ2` (genesis matrix) | `SPL-withdrawal-fee37` from genesis (zero pre-seeded state, empty proof cache) | `1,268,041` | `+31,959` | [v2_pin2_lifecycle_matrix.json](v2-pin2-evidence/v2_pin2_lifecycle_matrix.json) |
| `ASQ2` (worst-case search) | `pool_rol127_wc_max_odd_prefunded` (`[347, 347, 307]` siblings, `1,061` parents) | `1,276,068` | `+23,932` | [v2_worst_cu_pin2.json](v2-pin2-evidence/v2_worst_cu_pin2.json) |

### End-to-end genesis lifecycle and eight-payment matrix (measured, empty proof cache, zero pre-seeded state)

[pin2/v2_pin2_lifecycle_matrix.rs](pin2/v2_pin2_lifecycle_matrix.rs) (`45.86` s wall, `70,624` KiB RSS, `0` swaps) creates both a native SOL pool and an SPL pool from completely empty accounts via signed `AS2I` (`93,090` CU SOL, `105,587` CU SPL), populates all eight lanes via `17` signed `AS2D` deposits (`8` SOL peak `720,821` CU, `9` SPL peak `725,527` CU), publishes checkpoint `0` via signed `AS2C` (`265,487` CU SOL, `269,987` CU SPL), proves fresh and settles all eight `ASQ2` payments with verified `888`-byte `ASR24V01` return data, exact vault/payout/destination deltas and replay rejection (`replay_unchanged = true`), and publishes post-spend checkpoint `1` (`266,835` CU SOL, `267,066` CU SPL).

| Genesis payment case | Measured CU | Headroom below `1,300,000` | Tx bytes | Proof SHA-256 prefix | Return-data SHA-256 prefix |
|---|---:|---:|---:|---|---|
| `SPL-transfer-fee0` | `1,241,833` | `+58,167` | `1,461` | `08515a6b2342` | `ec907e36c1d6` |
| `SPL-transfer-fee37` | `1,255,450` | `+44,550` | `1,626` | `fe644e851cc4` | `463a4cdadf84` |
| `SPL-withdrawal-fee0` | `1,256,847` | `+43,153` | `1,626` | `7a0a2a9b1f70` | `68177a5814c0` |
| **`SPL-withdrawal-fee37`** | **`1,268,041`** | **`+31,959`** | **`1,659`** | `5b122ef8a605` | `288f77f4a825` |
| `SOL-transfer-fee0` | `1,244,375` | `+55,625` | `1,461` | `5dd2c90974f4` | `dc910e36a4bc` |
| `SOL-transfer-fee37` | `1,246,099` | `+53,901` | `1,527` | `b318629ee726` | `0489a40ea97b` |
| `SOL-withdrawal-fee0` | `1,244,228` | `+55,772` | `1,527` | `700ac0f50da1` | `9661187fa8b6` |
| `SOL-withdrawal-fee37` | `1,248,443` | `+51,557` | `1,560` | `ad227ff09cda` | `ead61d58a8f9` |

### Apples-to-apples comparison against `V2-PIN-1` (`f5w24_matrix`, measured)

Running the B1-adapted `f5w24_matrix` harness with the cached `V2-PIN-1` `65,372`-byte proofs against `af42551c...` (`0.21` s, `31,712` KiB RSS, `0` swaps, [v2_pin2_f5w24_matrix.json](v2-pin2-evidence/v2_pin2_f5w24_matrix.json)) passed all `8/8` cases with identical proof hashes, transaction sizes shortened by `1` byte (dropping `marker_bump`), and `replay_unchanged = true`. Total overhead relative to `V2-PIN-1` (combining `account_write` routing, Stage 4 before Stage 5, deterministic B1 `create_with_seed` marker derivation, and F2/F4 checks) is `+814` to `+992` CU (`SPL-withdrawal-fee37`: `1,266,441` CU vs `1,265,449` CU in `V2-PIN-1`, delta `+992` CU).

| Payment case (`f5w24_matrix`) | `V2-PIN-1` CU | `V2-PIN-2` CU (measured) | Delta, CU | Headroom below `1,299,999` |
|---|---:|---:|---:|---:|
| `SPL-transfer-fee0` | `1,241,800` | `1,242,701` | `+901` | `+57,298` |
| `SPL-transfer-fee37` | `1,254,683` | `1,255,601` | `+918` | `+44,398` |
| `SPL-withdrawal-fee0` | `1,252,861` | `1,253,787` | `+926` | `+46,212` |
| **`SPL-withdrawal-fee37`** | **`1,265,449`** | **`1,266,441`** | **`+992`** | **`+33,558`** |
| `SOL-transfer-fee0` | `1,241,214` | `1,242,115` | `+901` | `+57,884` |
| `SOL-transfer-fee37` | `1,244,296` | `1,245,132` | `+836` | `+54,867` |
| `SOL-withdrawal-fee0` | `1,244,355` | `1,245,176` | `+821` | `+54,823` |
| `SOL-withdrawal-fee37` | `1,242,869` | `1,243,683` | `+814` | `+56,316` |

### Signed negative, regression, mutation and extra worst-case lifecycle suites (measured)

1. **`v2_pin2_negative` (`111/111` passed, `0.74` s, `37,992` KiB RSS, `0` swaps, [v2_pin2_negative.json](v2-pin2-evidence/v2_pin2_negative.json)).** Covers `97` single-condition negative rejections (each confirming `InstructionError` and `state_unchanged = true`) and `14` positive controls across `AS2I` (`28` negative, `3` positive), `AS2D` (`38` negative, `8` positive including 32-byte and 512-byte encrypted-note payloads and payload length/bounds rejections), `AS2C` (`20` negative, `2` positive), and `ASQ2` (`11` negative, `1` positive covering F1 B1 replay and alternate-bump PDA rejections, F2 unsupported and policy-mismatched loaders, F4 non-zero zero-fee vault hints, and Stage 4 empty and non-empty bad return data before SPL custody CPI).
2. **`v2_record_negative` (`61/61` passed, `1.21` s, `50,576` KiB RSS, `0` swaps, [v2_record_negative_pin2.json](v2-pin2-evidence/v2_record_negative_pin2.json)).** Zero regressions across all `36` adapter and `25` Pool `ASQ2` tests (`55` negative rejections state unchanged; `6` positive controls: `adapter_baseline_v2_ok` `1,200,298` CU, `adapter_v1_flag_clear_valid_ok` `1,196,925` CU, `pool_spl_baseline_ok` `1,266,441` CU, `pool_marker_prefunded_succeeds` `1,270,377` CU, `pool_root_page_genesis_ok` `1,264,905` CU, `pool_rollover_boundary_ok` `1,263,026` CU).
3. **`run_mutations_pin2.py` (`19/19` killed, [v2_pin2_mutations.json](v2-pin2-evidence/v2_pin2_mutations.json)).** Rebuilds `aspis_pool.so` for SBF v3 per mutant and runs `v2_pin2_negative`: all `15/15` mutants from [REFEREE-PIN2.md](REFEREE-PIN2.md) (`M01..M15`) and all `4/4` remediation mutants (`M16..M19`) are killed.
4. **Worst-case `AS2I`/`AS2D`/`AS2C` lifecycle probes (`10/10` passed, `0.15` s, `31,112` KiB RSS, `0` swaps, [v2_pin2_worst_lifecycle_probes.json](v2-pin2-evidence/v2_pin2_worst_lifecycle_probes.json)).** Reproduces all nine probes from [REFEREE-PIN2.md](REFEREE-PIN2.md) plus the 512-byte encrypted-note payload rollover probe: `as2i_spl_all_10_pdas_prefunded` `135,031` CU, `as2i_sol_all_10_pdas_prefunded` `122,535` CU, `as2d_spl_genesis_d13_max_amt_prefunded_page0` `725,549` CU, `as2d_spl_rollover_127_fresh` `727,097` CU, `as2d_spl_rollover_127_prefunded` `730,059` CU, `as2d_spl_rollover_127_prefunded_512b_payload` `730,059` CU, `as2d_spl_tree_boundary_last_leaf_fresh` `724,576` CU, `as2d_spl_tree_boundary_last_leaf_prefunded` `727,538` CU, `as2d_sol_tree_boundary_last_leaf_prefunded` `715,253` CU, and `as2c_prefunded_max_lanes_max_seq` `272,224` CU.

### Worst-case `ASQ2` CU search (`v2_worst_cu`, `1,500,000` trials/case, measured and estimated ceiling)

All `11/11` cases passed under the strict `1,299,999`-CU limit (`65.69` s, `67,700` KiB RSS, `0` swaps, [v2_worst_cu_pin2.json](v2-pin2-evidence/v2_worst_cu_pin2.json)). Adapter-only CU matched `V2-PIN-1` identically, while Pool paths increased by `+992` to `+2,058` CU (reflecting the constant-cost B1 `create_with_seed` SHA-256 derivation and the prefunded `AllocateWithSeed` + `AssignWithSeed` CPI sequence).

| Case (`SPL-withdrawal-fee37`, `65,372`-byte proof) | Parents / odd / swaps | `V2-PIN-1` CU | `V2-PIN-2` CU (measured) | Delta, CU | Headroom below `1,299,999` |
|---|---:|---:|---:|---:|---:|
| `adapter_spl5_fixture` | `1,025 / 440 / 79` | `1,200,298` | `1,200,298` | `0` | `+99,701` |
| `adapter_spl5_wc_min_odd` (`[347,347,307]`) | `1,061 / 420 / 86` | `1,203,242` | `1,203,242` | `0` | `+96,757` |
| `adapter_spl5_wc_max_odd` (`[347,347,307]`) | `1,061 / 545 / 98` | `1,204,382` | `1,204,382` | `0` | `+95,617` |
| `pool_spl5_fixture_normal` | `1,025 / 440 / 79` | `1,265,449` | `1,266,441` | `+992` | `+33,558` |
| `pool_spl5_wc_min_odd_normal` (`[347,347,307]`) | `1,061 / 420 / 86` | `1,268,393` | `1,269,385` | `+992` | `+30,614` |
| `pool_spl5_wc_max_odd_normal` (`[347,347,307]`) | `1,061 / 545 / 98` | `1,269,533` | `1,270,525` | `+992` | `+29,474` |
| `pool_spl5_wc_max_odd_prefunded` (`[347,347,307]`) | `1,061 / 545 / 98` | `1,272,479` | `1,274,461` | `+1,982` | `+25,538` |
| `pool_gen0_wc_max_odd_normal` (`0 -> 1` genesis) | `1,061 / 528 / 78` | `1,270,376` | `1,271,400` | `+1,024` | `+28,599` |
| `pool_gen0_wc_max_odd_prefunded` (`0 -> 1` + prefund) | `1,061 / 528 / 78` | `1,273,322` | `1,275,336` | `+2,014` | `+24,663` |
| `pool_rol127_wc_max_odd_normal` (`127 -> 128` rollover) | `1,061 / 560 / 129` | `1,271,064` | `1,272,132` | `+1,068` | `+27,867` |
| **`pool_rol127_wc_max_odd_prefunded` (heaviest path)** | **`1,061 / 560 / 129`** | **`1,274,010`** | **`1,276,068`** | **`+2,058`** | **`+23,931`** |

Applying the conservative analytical allowances from [V2-PIN.md](V2-PIN.md) (`<= 4,171` CU for the `439` unreachable odd siblings at `9.5` CU each, `<= 400` CU for worst-case Shell-sort movement and `<= 1,300` CU for five extra SHA-256 query-scan blocks) gives an **estimated** analytical ceiling of `1,281,939` CU (`+18,060` CU headroom below `1,299,999` CU). Because B1 `create_with_seed` executes one SHA-256 hash in constant time, marker derivation adds zero bump-search variance across nullifiers.

## 7. Fast verification (`pin_check2.sh`)

Run [pin_check2.sh](pin_check2.sh) to verify a worktree (and optionally build-host or local outputs) against the repaired `V2-PIN-2` pin without rebuilding. It checks the base commit, both [v2-pin1.sha256](v2-pin1.sha256) (`170` files) and [v2-pin2.sha256](v2-pin2.sha256) (`26` files), the byte-identical verifier and prover records, and the repaired Pool ELF (`af42551c...`), LLBC (`ded7f17c...`), four Lean module hashes and toolchain commits (`48 passed, 0 failed` against `BUILD_HOST`). It explicitly fails if a caller supplies the superseded pre-rewrite verifier ELF (`26413556...`), the superseded `V2-PIN-1` Pool ELF (`a0f5175f...`), or the rejected first `V2-PIN-2` Pool ELF (`b3a7ba3e...`).

```bash
# Check local worktree against V2-PIN-2
bash docs/v2-128/pin_check2.sh .

# Also verify emitted Pool Lean/LLBC, SBF v3 ELFs, Charon/Aeneas binaries,
# Aeneas.olean and Mathlib commit on BUILD_HOST
bash docs/v2-128/pin_check2.sh . \
  --host BUILD_USER@BUILD_HOST \
  --pool-emit <pool_emit_dir> \
  --elf <verifier_elf_path> \
  --pool-elf <pool_elf_path> \
  --tools-bin <tools_bin_dir> \
  --aeneas-lean <aeneas_lean_dir>
```

### Where this comes from

All host builds, Charon/Aeneas extractions, Lean `4.36.0-rc2` compilations, signed LiteSVM simulations and mutation campaigns ran on `BUILD_USER@BUILD_HOST` from pinned base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `-j3`, release optimisation, zero swap, LiteSVM only, and no deployment or network transactions. All `V2-PIN-2` overlays, drivers, extraction receipts and redacted LiteSVM JSON records are indexed in [v2-pin2.sha256](v2-pin2.sha256).
