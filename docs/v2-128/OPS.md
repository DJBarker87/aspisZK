# Aspis V2 deployment, authority verification, and SOL recovery tooling

This document records the parameterised operations scripts ported from Aspis V1 to Aspis V2 (`V2-PIN-2`) under [docs/v2-128/ops/](ops/), the end-to-end validation executed against a local Agave `4.4.2` `solana-test-validator` with fresh throwaway keys, the exact command sequence for a future devnet deployment, and the recovery guarantee separating recoverable staging and buffer funds from permanently locked immutable program rent. No deployment to devnet or mainnet was performed, and no existing wallet or simulator key files were read or modified.

Target not yet established for the broader Aspis V2 objective of more than 128 bits of classical attack-work security without grinding within 1,300,000 compute units for verification and settlement in one Solana transaction after proof staging. The operations scripts documented here close the V1-to-V2 tooling gap for authority auditing, immutable-verifier deployment, and SOL recovery listed under Categories A and G of [PARITY.md](PARITY.md); completing the security contract still requires the formal refinement, SPL custody, multi-user composition, Faerie Gold pin, and full clean-room replay obligations summarised in [V2-PIN-2.md](V2-PIN-2.md) and [PARITY.md](PARITY.md).

Every number below is labelled as **measured** (observed directly from local Agave `4.4.2` RPC execution, compiler output, or script checks on `BUILD_HOST`) or **estimated** (computed by multiplying measured byte lengths by the devnet rent rate).

## Tooling and authority policy

The scripts live under [docs/v2-128/ops/](ops/) and take every program identifier, RPC endpoint, keypair path, and output directory at run time:

| Script | Role | Key runtime checks |
|---|---|---|
| [deploy_v2.py](ops/deploy_v2.py) | Deploys `aspis_registry`, `aspis_upload`, `aspis_pool`, and `aspis_r1_cost_probe_program` under Loader V3 | Refuses mainnet unconditionally and devnet without `--allow-devnet`; checks `solana-cli 4.4.2`, sBPFv3 `e_flags == 0x3`, and optional ELF SHA-256 values before spending lamports; records each owned buffer in `rent_ledger.json` before `write-buffer`; deploys with `--max-len` equal to the exact ELF length; calls `set-upgrade-authority --final` on registry, upload, and verifier while retaining authority on `aspis_pool`; dumps each deployed ELF back from chain and checks its SHA-256 and upgrade authority |
| [authorities.py](ops/authorities.py) | Ports V1 `review/authorities.py` and the `authorities.json` snapshot format for V2 and Registry V2 | Performs two consistent reads of all four Loader V3 program accounts and their ProgramData accounts; checks `b"\x7fELF"` at byte 45 and SHA-256 matches; enforces `upgradeAuthority: null` on verifier, registry, and upload unless `--allow-upgradeable` is passed; validates Pool master (`b"ASM8"`), frozen Registry V2 (`b"ASR2\x03"`, 256 bytes), and active verifier entry (`b"ASE2\x03"`, 320 bytes), including ProgramData addresses, executable hashes, Loader V3 id, immutable deployment mode, policy binding, and zero reserved bytes; compares every field against `--snapshot` when supplied |
| [recover.py](ops/recover.py) | Ports V1 recovery (`aspis-upload` close, verifier `close_checkpoint`, buffer close, token burn/close, SOL sweep, and upgradeable program close) | Refuses mainnet unconditionally and devnet without `--allow-devnet`; closes open `upload_staging` accounts via `aspis-upload` tag `0x02` and `verifier_checkpoint` accounts via verifier tag `0x07`; sweeps test SOL and burns/closes test SPL token accounts using exact integer decimal formatting; closes both tracked and authority-wide deploy buffers via `solana program close --buffers`; skips immutable programs and logs their locked lamports; closes upgradeable programs only when `--close-programs` is supplied; verifies zero open buffers and zero open staging or checkpoint accounts; supports standalone `--close-upload-seed`, `--close-vcheck-seed`, and `--close-buffer` cleanup without a ledger |
| [v2_ops_helper.rs](ops/v2_ops_helper.rs) | Host release helper binary for PDA/marker derivation, Registry V2 and V2-PIN-2 Pool instruction encoding, proving, seeded closes, and TxV1 signing | Uses `POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT \| POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY`, deterministic B1 `create_with_seed` nullifier markers (`ASNF24V1`, 48 bytes), 4-byte `ASQ2` bump hints, `AS2D` with `encode_pair_forest_deposit_w24_instruction_with_payload`, `65,372`-byte proofs (`66,220`-byte staging accounts), and `1,768`-byte verifier checkpoints |
| [start_local_validator.sh](ops/start_local_validator.sh) | Launches local Agave `4.4.2` `solana-test-validator` inside a capped systemd user scope (`MemoryHigh=3G`, `MemoryMax=4G`, `MemorySwapMax=0`) | Deactivates the 30 local-only Agave `4.4.2` features matching devnet and loads `spl_noop.so` at `noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV` |
| [run_local_e2e.py](ops/run_local_e2e.py) | End-to-end loopback test driver using throwaway keys | Runs deploy, `AS2I`, Registry V2 governance, `authorities.py` positive and negative checks, 8-lane `AS2D` population, `AS2C`, fresh `ASQ2` withdrawal with negative and replay tests, deliberate crash leftovers, and two consecutive `recover.py --close-programs` passes |

The authority policy matches V1 directly. The verifier (`aspis_r1_cost_probe_program`), the registry (`aspis_registry`), and the upload helper (`aspis_upload`) are deployed permanently immutable with `upgradeAuthority: null`. The pool (`aspis_pool`) retains an upgrade authority under the operator keypair so a deployment owner can close or upgrade the pool program itself; Registry V2 binds the verifier and registry executable hashes on-chain, and Pool `AS2I` requires both `POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY` and `POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT`.

Note one operational property of the pinned verifier build (`V2-PIN-2`). The verifier compiles `ASPIS_R1_POOL_PROGRAM_ID` and `ASPIS_R1_REGISTRY_PROGRAM_ID` at build time via `option_env!` (`programs/r1-cost-probe/src/deployment_ids.rs`). Reconstructing the `V2-PIN-2` tree with default values produces the pin-of-record ELF `86bd5702...`, while a live deployment must supply the real Pool and Registry program ids at build time with those two environment variables, matching V1 `build/programs/build-programs-devnet.sh`. In our local test we kept the pinned `V2-PIN-2` `aspis_pool.so` (`af42551c...`) unchanged and built the verifier from the unchanged `V2-PIN-2` source tree with the fresh throwaway Pool and Registry ids (`3f461302...`, same `1,751,744`-byte length). Note also that `aspis-registry` enforces payer and governance-authority separation (`DuplicateAccount = 0x41533003`), so `InitializeV2`, `ScheduleProfileV2`, `ActivateV2`, and `FreezeV2` require a separate governance signer keypair from the fee payer. Finally, `ASQ2` requires the output lane's `page0` account (`5,184` bytes) to exist as a Pool-owned account beforehand, so genesis setup populates all eight lanes via `AS2D` before issuing `AS2C` and `ASQ2`.

## Measured local `solana-test-validator` end-to-end validation

We ran the full suite against a local Agave `4.4.2` validator on loopback port `18999` on `BUILD_HOST` with throwaway keypairs only, reusing no existing wallet or simulator keys. All build steps ran inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `-j3`, release optimisation, and zero swap (`v2_ops_helper` compiled in `1.59` s at `263,008` KiB RSS; the ID-bound verifier ELF compiled in `31.33` s at `635,572` KiB RSS). Full redacted outputs are saved in [ops-evidence/v2_ops_local_e2e.json](ops-evidence/v2_ops_local_e2e.json) and [ops-evidence/authorities_local_sample.json](ops-evidence/authorities_local_sample.json).

### Lifecycle and authority results (measured)

Every instruction succeeded within the strict budget, and `ASQ2` verified the `65,372`-byte proof and settled the fee-37 native SOL withdrawal in one TxV1 transaction after staging `66,220` bytes through `18` `aspis-upload` writes:

| Step | Measured CU | Limit | Result |
|---|---:|---:|---|
| `AS2I` native SOL pool initialise | `99,090` | `300,000` | Master, 8 lanes, and vault initialised |
| Registry V2 `InitializeV2` | `104,583` | `600,000` | Verifies immutable `aspis_registry.so` SHA-256 on-chain |
| Registry V2 `ScheduleProfileV2` | `895,241` | `1,400,000` | Hashes full `1,751,744`-byte verifier ELF on-chain |
| Registry V2 `ActivateV2` | `13,152` | `200,000` | Activates verifier entry after delay |
| Registry V2 `FreezeV2` | `7,468` | `200,000` | Sets `IMMUTABLE` flag and zeroes authority |
| `AS2D` deposit with 32-byte encrypted-note payload | `711,822` | `900,000` | Genesis lane 2 plus 7 single-note lane fills |
| `AS2C` checkpoint 0 | `266,994` | `500,000` | Commits 8-lane global root |
| `ASQ2` native SOL withdrawal, fee 37 (single TxV1) | `1,247,981` | `1,299,999` | `+52,018` CU headroom; `888`-byte `ASR24V01` return data; `48`-byte `ASNF24V1` B1 marker |

Proving the fresh withdrawal in release mode took `5,097` ms. The positive `authorities.py` snapshot write and comparison passed, confirming `upgradeAuthority: null` on verifier, registry, and upload, retained upgrade authority on `aspis_pool`, and frozen `authority: null` on Registry V2. All three `authorities.py` negative checks (wrong expected ELF hash, tampered `upgradeAuthority` in snapshot, and wrong `--require-pool-authority`) exited non-zero. A separate local deployment with `--no-finalise-verifier` confirmed that `authorities.py` also rejects a non-immutable verifier by default, and a separate standalone `recover.py` run without a ledger closed an open `1,024`-byte upload account (`8,017,920` lamports, fee `5,000`), an open `1,768`-byte verifier checkpoint (`13,196,160` lamports, fee `5,000`), and an abandoned `22,152`-byte deploy buffer (`155,321,320` lamports net delta) to zero balance. On-chain `wrong_destination`, `altered_proof`, and `replay` transactions were rejected with vault state unchanged.

### Before/after lamport accounting (measured, local validator rate `6,960` lamports/byte)

On the local validator (which reported `890,880` lamports for 0 bytes and `7,850,880` lamports for 1,000 bytes, matching the legacy `6,960` lamports/byte rent rate), we deliberately left the `66,220`-byte upload staging account, the `1,768`-byte verifier checkpoint account, an abandoned `22,152`-byte deploy buffer, and three funded throwaway test SOL accounts open before invoking `recover.py --close-programs` twice:

| Item | Bytes | Status after recovery | Lamports locked or spent | Lamports recovered |
|---|---:|---|---:|---:|
| `aspis_registry` (`c0327271...`) | `182,736` | `immutable_locked` | `1,274,188,080` | `0` |
| `aspis_upload` (`aea11f3e...`) | `22,152` | `immutable_locked` | `156,523,440` | `0` |
| `aspis_r1_cost_probe_program` (`3f461302...`, ID-bound) | `1,751,744` | `immutable_locked` | `12,194,483,760` | `0` |
| `aspis_pool` (`af42551c...`, pinned `V2-PIN-2`) | `505,440` | `closed` (36 B shell retained) | `1,141,440` | `3,519,061,480` |
| Abandoned deploy buffer (`aspis_upload.so` copy) | `22,152` | `closed` (`--buffers`) | `0` | `155,326,320` |
| Upload staging account (`ASUP`, tag `0x02`) | `66,220` | `closed` | `0` | `461,782,080` |
| Verifier checkpoint account (`vcheck`, tag `0x07`) | `1,768` | `closed` | `0` | `13,196,160` |
| Three throwaway test SOL accounts (incl. withdrawal + fee) | `0` | swept to `0` lamports | `0` | `317,000,000` |
| Unrecoverable Pool/Registry PDAs (master, 8 lanes, 8 `page0`, vault rent, ckpt0, marker, `ASR2`, `ASE2`) | various | permanent state | `368,323,200` | `0` |
| Native SOL vault deposited change (`1,700 - 250 - 37` units) | — | inside vault PDA | `1,413,000,000` | `0` |
| Exact transaction fees across deploy, lifecycle, negatives, and recovery | — | burned by runtime | `12,650,000` | `0` |

Reconciling the authority wallet from start to finish yields zero unexplained lamports:

- Starting authority balance: `50,000,000,000` lamports (`50.000000000` SOL).
- Balance after `deploy_v2.py`: `32,842,331,800` lamports.
- Balance before `recover.py`: `30,113,369,040` lamports.
- Balance after `recover.py --close-programs` (pass 1): `34,579,690,080` lamports (`+4,466,321,040` lamports recovered during the script).
- Balance after `recover.py --close-programs` (pass 2): `34,579,690,080` lamports (`idempotent_delta = 0`).
- Total net spent: `50,000,000,000 - 34,579,690,080 = 15,420,309,920` lamports.
- Sum of locked and spent items: `13,625,195,280 + 1,141,440 + 368,323,200 + 1,413,000,000 + 12,650,000 = 15,420,309,920` lamports (`unexplained_lamports = 0`).
- Note on devnet rent (**estimated**): on live devnet under `SIMD-0437-3` (`2,575` lamports/byte rather than `6,960` lamports/byte), deploying all four programs fresh locks roughly `5.04` SOL for the three immutable programs and `1.30` SOL for upgradeable `aspis_pool`, or roughly `4.51` SOL for the verifier alone if reusing the existing immutable `aspis_registry` and `aspis_upload` deployments.

## Exact commands for a future devnet deployment

These commands are recorded for reference only; do not run them until the pre-deployment gates in [V2-PIN-2.md](V2-PIN-2.md) and [PARITY.md](PARITY.md) close. Replace every `<...>` placeholder at run time.

1. Build the deployment verifier ELF from the pinned `V2-PIN-2` source tree with the real target Pool and Registry program ids (leaving `aspis_pool.so` at the pinned ELF `af42551c...` unless a new pin is cut):

```bash
export ASPIS_R1_POOL_PROGRAM_ID=<POOL_PROGRAM_ID>
export ASPIS_R1_REGISTRY_PROGRAM_ID=<REGISTRY_PROGRAM_ID>
systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  cargo-build-sbf \
    --manifest-path <TREE>/programs/r1-cost-probe/Cargo.toml \
    --sbf-out-dir <ELF_DIR> \
    --features aspis --tools-version v1.57 --arch v3 -j 3 -- --locked
```

2. Deploy to devnet (pass `--registry-program` and `--upload-program` to reuse existing immutable V1/V2 registry and upload deployments, or supply `--registry-so`/`--registry-keypair` and `--upload-so`/`--upload-keypair` to deploy fresh immutable copies):

```bash
python3 docs/v2-128/ops/deploy_v2.py \
  --rpc-url <DEVNET_RPC_URL> --allow-devnet \
  --agave-bin <AGAVE_4_4_2_BIN> \
  --authority-keypair <UPGRADE_AUTHORITY_KEYPAIR> \
  --payer-keypair <PAYER_KEYPAIR> \
  --buffer-dir <BUFFER_DIR> \
  --ledger <RENT_LEDGER_JSON> \
  --out-manifest <DEPLOY_MANIFEST_JSON> \
  --pool-so <ELF_DIR>/aspis_pool.so --pool-keypair <POOL_KEYPAIR> \
  --expected-pool-sha256 af42551c000e2e5a50204fdf8f72d8885a114831614e84a727cbb0968486f640 \
  --verifier-so <ELF_DIR>/aspis_r1_cost_probe_program.so --verifier-keypair <VERIFIER_KEYPAIR> \
  --expected-verifier-sha256 <VERIFIER_ELF_SHA256> \
  --registry-program <REGISTRY_PROGRAM_ID> \
  --upload-program <UPLOAD_PROGRAM_ID>
```

3. Initialise the Pool (`AS2I`), run Registry V2 `InitializeV2`, `ScheduleProfileV2` (`--cu-limit 1400000` because it hashes the `1,751,744`-byte verifier ELF on-chain; measured `895,241` CU), wait past `activation_slot`, run `ActivateV2` and `FreezeV2` using a governance signer distinct from the fee payer, populate all eight lanes via `AS2D`, and publish checkpoint `0` via `AS2C`.

4. Audit authorities and freeze the `authorities.json` snapshot (using `--commitment finalized` on devnet):

```bash
python3 docs/v2-128/ops/authorities.py \
  --rpc-url <DEVNET_RPC_URL> \
  --commitment finalized \
  --pool-program <POOL_PROGRAM_ID> \
  --verifier-program <VERIFIER_PROGRAM_ID> \
  --registry-program <REGISTRY_PROGRAM_ID> \
  --upload-program <UPLOAD_PROGRAM_ID> \
  --master <POOL_MASTER_PDA> \
  --registry-account <REGISTRY_V2_PDA> \
  --entry-account <ENTRY_V2_PDA> \
  --expected-hashes <EXPECTED_HASHES_JSON> \
  --require-pool-authority <UPGRADE_AUTHORITY_PUBKEY> \
  --write-snapshot <AUTHORITIES_JSON>
```

5. Reclaim staging accounts, checkpoints, and abandoned buffers after a run or mid-flight crash (omit `--close-programs` to keep `aspis_pool` live, or add `--close-programs` when retiring a disposable test pool):

```bash
python3 docs/v2-128/ops/recover.py \
  --rpc-url <DEVNET_RPC_URL> --allow-devnet \
  --authority-keypair <UPGRADE_AUTHORITY_KEYPAIR> \
  --payer-keypair <PAYER_KEYPAIR> \
  --helper-bin <V2_OPS_HELPER_BIN> \
  --agave-bin <AGAVE_4_4_2_BIN> \
  --ledger <RENT_LEDGER_JSON>
```

For standalone cleanup of a single crashed upload or checkpoint without a ledger, pass `--close-upload-program <UPLOAD_PROGRAM_ID> --close-upload-seed <SEED>`, `--close-verifier-program <VERIFIER_PROGRAM_ID> --close-vcheck-seed <SEED>`, or `--close-buffer <BUFFER_PUBKEY>`.

## Recovery guarantee

Every temporary or mutable lamport holder created by `deploy_v2.py` or a payment lifecycle is recoverable to the operator's recipient address by `recover.py` with zero unexplained lamports:

1. **Upload staging accounts (`ASUP`, `66,220` bytes)** created with `CreateAccountWithSeed(base, seed, upload_program)` close via `aspis-upload` tag `0x02`, returning 100% of account rent (minus transaction fee) to `base`.
2. **Verifier checkpoint accounts (`vcheck`, `1,768` bytes)** created with `CreateAccountWithSeed(base, seed, verifier_program)` close via verifier `close_checkpoint` tag `0x07`, returning 100% of account rent (minus transaction fee) to `base`.
3. **Deploy buffers** created during `write-buffer` (whether recorded in `rent_ledger.json` or discovered by `solana program show --buffers`) close via `solana program close --buffers`, returning 100% of buffer rent (minus transaction fee).
4. **Upgradeable `aspis_pool` ProgramData** closes when `--close-programs` is supplied, returning ProgramData rent minus the `5,000`-lamport fee; Agave `4.4.2` retains the 36-byte closed executable program shell (`1,141,440` lamports at the legacy local rent rate).
5. **Throwaway test SOL and SPL token accounts** are swept or burned and closed to zero balance.

By contrast, three categories are **permanently non-recoverable** by design:

1. **Immutable programs** (`aspis_r1_cost_probe_program`, `aspis_registry`, and `aspis_upload`) have `upgradeAuthority: null`; Loader V3 rejects closure permanently.
2. **Pool, vault, root-history, nullifier-marker, and Registry V2 PDAs** have no close instruction, preserving append-only history and double-spend markers.
3. **Deposited change inside the native SOL vault PDA** and **runtime transaction fees** remain in the vault or are burned by the runtime.

### Where this comes from

All local validator tests, SBF verifier ID binding, and release builds ran on `BUILD_USER@BUILD_HOST` from pinned `V2-PIN-2` source tree reconstructed from base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` (`aspis_pool.so` `af42551c...`, `aspis_registry.so` `c0327271...`, `aspis_upload.so` `aea11f3e...`, ID-bound verifier ELF `3f461302...`, Agave `4.4.2`), with zero deployments to devnet or mainnet. Redacted evidence files sit at [docs/v2-128/ops-evidence/v2_ops_local_e2e.json](ops-evidence/v2_ops_local_e2e.json) and [docs/v2-128/ops-evidence/authorities_local_sample.json](ops-evidence/authorities_local_sample.json).
