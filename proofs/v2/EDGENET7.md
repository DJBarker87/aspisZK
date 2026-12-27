# V2-PIN-7-EDGENET: wallet payments with note delivery on Edgenet

Label: **V2-PIN-7-EDGENET, not the proven pin.** This record covers a deployment of the [V2-PIN-7](V2-PIN-7.md) program set and client R13 on Anza's Edgenet (`solana-core` 5.0.0-alpha.2, `https://edgenet.solana.com`), using throwaway keys funded from the Edgenet faucet. The Pool binary differs from V2-PIN-7 only in one 32-byte constant, the program ID of the delivery carrier, as in [EDGENET2.md](EDGENET2.md) and [EDGENET6.md](EDGENET6.md). The SPL pool uses a freshly generated SPL mint whose derived Pool vault authority PDA has canonical bump 241, the lowest bump found in the 65,536-mint sample of [CUBUDGET.md](CUBUDGET.md), so the stored-bump settlement path is exercised directly on chain. Nothing under `pin21/` was altered, and no Edgenet key or transaction touched devnet or mainnet.

Quantities below are measured unless marked otherwise. All builds and wallet services ran on `BUILD_HOST` in `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` scopes with `-j2`. Every JSON-RPC call from the deployment, setup, wallet, and service processes passed through [edgenet7/rpc_throttle.py](edgenet7/rpc_throttle.py), a loopback forwarder to `https://edgenet.solana.com` with 0.15 s spacing (0.30 s for `getTransaction` and `getSignaturesForAddress`). The metadata tool requires websockets and spoke to the Edgenet endpoint directly.

## 1. Result

On both the native SOL pool and the bump-241 SPL pool, wallet A deposited 2,000 units, sent wallet B two private transfers (500 units at relayer fee 37 and 400 units at fee 0), and wallet B withdrew twice (200 units at fee 37 and 150 units at fee 0), all with `--expiry-window 900` (the client R13 default). Every settlement verified the 65,372-byte proof and updated pool custody in one transaction after proof staging, with the carrier instruction (`ASC8` version 2, 1,608 bytes for transfers and 360 bytes for withdrawals) placed directly ahead of the Pool instruction. Wallet B's `scan` recovered both delivered notes on each pool (900 units, `skipped_payloads` 0, no warnings), and empty stores reinitialised from the same identity seeds recovered A = 1,063 and B = 513 on both pools from chain data alone.

Peak measured compute use across all eight settlements was `1,259,401` CU on the bump-241 SPL fee-37 withdrawal, leaving `40,599` CU below 1,300,000. On V2-PIN-6, a bump-241 fee-37 SPL withdrawal reached 1,309,537 CU in LiteSVM and exhausted the 1,300,000 CU budget ([CUBUDGET.md](CUBUDGET.md)); storing the canonical authority bump at master offset 50 brought the live Edgenet transaction back inside the single-transaction budget.

| Item | SOL pool | SPL pool (authority bump 241) |
|---|---|---|
| Master version bytes (offsets 4 and 20) | 5, 5 | 5, 5 |
| Master byte 50 (`vault_authority_bump`) | 0 | 241 |
| Wallet B after receiving (`scan`, before withdrawals) | 900 (500 + 400) | 900 (500 + 400) |
| Wallet A, fresh store, full rescan | 1,063 | 1,063 |
| Wallet B, fresh store, full rescan | 513 | 513 |
| Destination of the fee-37 withdrawal | 200,000,000 lamports | 200,000 raw units |
| Destination of the fee-0 withdrawal | 150,000,000 lamports | 150,000 raw units |
| Vault after the main run | 1,584,890,880 lamports | 1,584,000 raw units |

The SPL vault holds `(8 + 2000 - 37 - 200 - 37 - 150) × 1,000 = 1,584,000` raw units (including the 8 units provisioned during setup), and the SOL vault holds the same count in units of 1,000,000 lamports plus 890,880 lamports of rent minimum.

## 2. Programs and pools

Explorer links use `https://explorer.solana.com/address/ADDRESS?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com`. All deployed programs remain upgradeable under one throwaway payer and upgrade authority (`CoszfFxN7jMJaoSxupBJySjZbF7F2X3oyugKVNF6PJaR`), so both pools use the Registry V1 verifier policy branch (`IMMUTABLE_REGISTRY` only).

| Program | Program ID | ELF bytes | ELF SHA-256 | PIN-7 SHA-256 (prefix) |
|---|---|---:|---|---|
| Pool (carrier variant) | `FEUQpFZKo7SwgtWbhF2iRVpWMazeXEDT2WTKEPMcTKgN` | 313,712 | `b8d21d27ced28fb7d0ec5130300744f2fc8a52e7432d1cd567cba0e99a6c2382` | `6e7e3627` |
| Verifier (ID-bound, profile N) | `Hkx3wVe59Lhv2NGP1f2TPBopLDTGEuzcHahSDvQxfVwh` | 979,976 | `9404a5c52ad6b0dc6c29a2efb049ea86dfc9ce9e231a07674e6f897c3e9e2209` | `2c304c5d` (unbound) |
| Registry (profile N) | `7FxMeg77MsboCXZo5fdnyWC5pFvu1FynGvoYN1YedqaB` | 179,312 | `0ff3ed91a16fe3b3a30e5a3a6eec09dba9f4d10827c04fc4ec0966d97d01c328` | `0ff3ed91` (identical) |
| Upload (profile N) | `J9CZ4iZEWp7Zzto7EYBDL4nHVxDNHvgrgiZeouiJA9Kk` | 19,512 | `cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f` | `cd59a36c` (identical) |
| Carrier (`spl-noop` 1.0.0) | `8S1SeaovDNeKLjb7TjbRmJPBsDhbLeobbLBsf8QjLwSu` | 15,408 | `36fc201be75f111077449c2b9e49928e01e0c44bf4612963992bc0634875953b` | outside pin |

A second copy of `spl-noop` at `FQrLj7aN5xb8vWxqbZ22FgBJntocSWyTnqj1hUBuCzbg` serves the wrong-carrier negative. The SOL pool master is `38WEbSCgttBd29PfUH3fFQPECGRVHMCVq7L8EBf5KNs6` (vault `E4TJo97jbEBfNZRNKJ23yd3QZjdisF5Bzwe4wGiedDoe`). The SPL pool master is `8H7qGEtMuYkiQrJAhj85zr4NrMvjU8RYYbZjj6U3zVji` (vault `F7zeUkhfqaiHgSDTj8VnTTF8aJb8iUFPPxD7kJyomC4C`, mint `BJdmtGr7qQPGAH9xDJx96Wqjy3sGAocVntDqcA2ThNvJ`, vault authority `6VQiW4QhbVG3j9Xtq2D5cP3xz56aTbw3YRb4TQEA93pu`, canonical bump 241 found in 9,793 trials by [devnet7/grind_mint_bump241.py](devnet7/grind_mint_bump241.py), recorded in [edgenet7/spl_mint_241.json](edgenet7/spl_mint_241.json)).

The Pool source was reconstructed from the pinned V2-PIN-7 tree and patched with [edgenet2/edgenet_carrier_overlay.py](edgenet2/edgenet_carrier_overlay.py) unchanged. The source diff consists solely of the 32-byte carrier array and its comment line in `delivery_digest.rs` ([edgenet7/carrier_constant.diff](edgenet7/carrier_constant.diff)), and the resulting Pool ELF differs from the V2-PIN-7 Pool binary (`6e7e3627`) in exactly 32 bytes. The unbound verifier rebuilt from the same `src6n` tree reproduces `2c304c5deb4824ae083f724b0e9a217eb351b748664312ea2b3d79ca2a1b1660` bit for bit; binding the Pool and Registry program IDs via `ASPIS_R1_POOL_PROGRAM_ID` and `ASPIS_R1_REGISTRY_PROGRAM_ID` changes 64 bytes inside file offsets `0xf0` to `0x12f`. Registry and Upload match V2-PIN-7 (`pin21/pin21-elf.tsv`) bit for bit. All six deployed programs were dumped from chain and matched the local ELFs both after deployment ([edgenet7/verify_elfs.log](edgenet7/verify_elfs.log)) and again after writing program metadata.

Deploying the four Aspis programs via `ops/deploy_v2.py` (`--no-finalise-*`) took 65.09 s (manifest in [edgenet7/deploy_manifest.json](edgenet7/deploy_manifest.json)). Pool setup (`setup_v2`, Registry V1 lifecycle, activation delay 400 slots) measured `AS2I` 103,682 CU (SOL) and 115,824 CU (SPL), `AS2D` provisioning peak 744,551 CU (SOL) and 749,112 CU (SPL), and `AS2C` checkpoint 0 at 265,591 CU (SOL) and 268,576 CU (SPL). After setup, reading both master accounts confirmed 384-byte `ASM8` headers with version 5 at offsets 4 and 20 and `vault_authority_bump` 0 (SOL) and 241 (SPL) at offset 50.

## 3. Edgenet-only client overlays

Each overlay asserts exact match counts on a disposable copy of the pinned V2-PIN-7 + client R13 source tree (built with `v2_pin6.py --mode client`, `pin20/v2_wallet13.py`, and `vaultbump/client.py`, checked against `vaultbump/src6.sha256` and `pin21/client-delta.sha256`). The combined client diff is [edgenet7/client_edgenet.diff](edgenet7/client_edgenet.diff).

| Overlay | Purpose |
|---|---|
| `edgenet3/edgenet_wallet_overlay.py` | Replaces the SPL Noop program ID constant with the deployed Edgenet carrier ID in the statement crate and the three wallet-side copies |
| [edgenet7/edgenet_cli_overlay7.py](edgenet7/edgenet_cli_overlay7.py) | Replaces `getProgramAccounts` (Edgenet returns `-32601`) with `getMultipleAccounts` on the eight lane PDAs, derives spent nullifiers from scanned `ASQ2` transactions, and answers `verify_settlement_24` via a single `getAccountInfo` on the expected marker PDA |
| [edgenet7/edgenet_relayer_overlay7.py](edgenet7/edgenet_relayer_overlay7.py) | Simulates return data when Edgenet finalised metadata omits `returnData`, and uses Registry V1 / Entry V1 address derivation |
| [edgenet7/edgenet_setup_overlay7.py](edgenet7/edgenet_setup_overlay7.py) | Runs the Registry V1 setup lifecycle with `IMMUTABLE_REGISTRY` only, and loads `private/spl_mint.key` when present so the bump-241 SPL mint is created directly |

As in EDGENET6, the Edgenet CLI overlay reveals one nullifier-marker address per spend to the RPC node in place of the bulk marker scan.

## 4. Payments (measured, one transaction each after staging)

Chain CU is `computeUnitsConsumed` from `getTransaction` at `finalized` commitment. Wall time covers the full CLI invocation. Raw data is stored in [edgenet7/results7.json](edgenet7/results7.json) and [edgenet7/edgenet7_evidence.json](edgenet7/edgenet7_evidence.json), and binary hashes are in [edgenet7/bins.sha](edgenet7/bins.sha).

| Pool | Operation | CU | Headroom to 1,300,000 | Proof (s) | Wall (s) | Slot | Signature |
|---|---|---:|---:|---:|---:|---:|---|
| SOL | deposit 2000 | `741,433` | `558,567` | - | 4.524 | 1519237 | [`3DcF8BKvCcyejLn3…`](https://explorer.solana.com/tx/3DcF8BKvCcyejLn3ztM4d3ZrRL3SoxDry2fDXeoRMVP5jXbcaxCWhV7eeFuN1kqhq7BwJPdvDQRk22BNkhFsvC4i?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SOL | transfer fee37 500 | `1,240,944` | `59,056` | 5.875 | 22.812 | 1519455 | [`5v5QMsTsDdkgVANb…`](https://explorer.solana.com/tx/5v5QMsTsDdkgVANbC3PFCQEc2wfs6tmKVGny3b3BV7dMMWRP3jUJH2wUkRK9A5AVXUSKjBzV7kidyUKG4iDqbEaf?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SOL | transfer fee0 400 | `1,237,201` | `62,799` | 5.852 | 22.338 | 1519662 | [`5oPKGvVrw318phiv…`](https://explorer.solana.com/tx/5oPKGvVrw318phivnZx9fbTHNKsUnW8BTWaP5MZ38Jy9SNPY24cbSGRrz7BcHtjBjXmB9nKwKzTuC69pRG5dBD2D?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SOL | withdraw fee37 200 | `1,244,511` | `55,489` | 5.873 | 22.891 | 1519895 | [`31DM9ZFDR5L8xaw6…`](https://explorer.solana.com/tx/31DM9ZFDR5L8xaw6L5r54fWsVqJxKcx2UYE8Ga5NZ3txZa2yHWb8vMVMZzY57Lfv3UqQrXiWqCFFuRaqoWQqFFQ3?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SOL | withdraw fee0 150 | `1,241,764` | `58,236` | 5.870 | 24.486 | 1520033 | [`2xrLZqogXhwnTUsy…`](https://explorer.solana.com/tx/2xrLZqogXhwnTUsypbtAm8iDBrJRqeKiBkpsZjXRZZg1S8ohxXzWjUmFTtrg6tPUn8kuHSLg4iZQ7bNoYi8JHQPg?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SPL | deposit 2000 | `743,902` | `556,098` | - | 5.494 | 1520139 | [`4xW5kiK3LXFT3BMj…`](https://explorer.solana.com/tx/4xW5kiK3LXFT3BMjoG4hEoKYaDgXm6AKRq5dJGYqTXHSjcGKcxotnSZu5AK9uT6zHEE6uq4cjTohKXQkMdfYJiV?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SPL | transfer fee37 500 | `1,252,632` | `47,368` | 5.891 | 22.422 | 1520357 | [`4nRePE5fE3t3RtBy…`](https://explorer.solana.com/tx/4nRePE5fE3t3RtBysV7T28wRoTbT2Hv9NtQtzBWWiRJeVhergiS3YhrpJDxwnR7KXqRjPsSYjD1n1AFkBzTrnFZz?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SPL | transfer fee0 400 | `1,241,320` | `58,680` | 5.880 | 23.212 | 1520488 | [`64GEoUEfL4YSkrvH…`](https://explorer.solana.com/tx/64GEoUEfL4YSkrvHaoqZbdtfPwAM9LrkL1G6HVaM5LWk3Lw3CzQAwqFm5zzzVY1gPEKwTXwHdLpnKFJmEdGXcYGD?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SPL | withdraw fee37 200 | `1,259,401` | `40,599` | 5.869 | 22.950 | 1520722 | [`2N29jf2WawExxJUa…`](https://explorer.solana.com/tx/2N29jf2WawExxJUaQRQueNrzP7pVMoAkPeCxV8XgpFjgdGr2w6UkVsJuqRcssbXRL8VdQZhYaPZzaMD9MuXGhBy1?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SPL | withdraw fee0 150 | `1,246,034` | `53,966` | 5.909 | 24.591 | 1520858 | [`2fwbpmdYkpfQn2gE…`](https://explorer.solana.com/tx/2fwbpmdYkpfQn2gE7cA6LTpNmSyB6ATanaLr2XHGgTFx11nhdNQcccR38WojrLh4po4RBQsVTS2KT9nZpD6c1z6C?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |

All eight settlements fall below the V2-PIN-7 bump-241 LiteSVM Registry V1 peak of `1,260,847` CU ([V2-PIN-7.md](V2-PIN-7.md)). Every transfer carried two X-Wing ciphertexts (recipient and change) and every withdrawal carried one (change).

## 5. Negatives and retired width-8 instructions

Payment negatives ran via [edgenet7/neg7.py](edgenet7/neg7.py) with a separate relayer built from [edgenet7/edgenet_negative_relayer_overlay7.py](edgenet7/edgenet_negative_relayer_overlay7.py), which sets `skipPreflight = true` and reads an optional override carrier program from `ASPIS_NEG_CARRIER`. On each pool a fresh wallet deposited 600 units, its store was cloned three times, and each copy attempted a 100-unit transfer at fee 0. Before and after every rejected transaction, lamports and SHA-256 digests of the master, eight lanes, and vault remained identical (`protected_unchanged = true` in [edgenet7/neg7.json](edgenet7/neg7.json)). Error `0x4153203B` (`1095966779`) is `PaymentExpired`, and `0x41532038` (`1095966776`) is `InvalidDeliveryCarrier`.

| Pool | Case | Error | CU | State unchanged | Signature |
|---|---|---|---:|---|---|
| SOL | `expiry` | `1095966779` (`0x4153203B`) | `14,037` | yes | [`2XgEmSMHi33y9SxA…`](https://explorer.solana.com/tx/2XgEmSMHi33y9SxARqMDR4SyfurjSr86TpUZsC5LmeDQ1UQh6gc3uPynh9q2DpFX2CtHJ8UZmZA64x1Q46BnJED4?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SOL | `wrong_carrier` | `1095966776` (`0x41532038`) | `17,467` | yes | [`LmyQChMxrygbCVeJ…`](https://explorer.solana.com/tx/LmyQChMxrygbCVeJXVCK4T7MVXZc2WbsbMyHpewk7JcGTxWfmmVDLTQ9PHqXKgCAGL9FKndX2Y8dyULPxGmHM4d?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SOL | `old_noop_carrier` | `ProgramAccountNotFound` | `0` | yes | [`2mXz1bbkcTkkGjag…`](https://explorer.solana.com/tx/2mXz1bbkcTkkGjagra57TKjjfvzq33mRas2sEHD3vPMWwxS7dpHRobDZgJrHgeVwtHEj93Hj4HTxnLEYqnRvVuyY?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SPL | `expiry` | `1095966779` (`0x4153203B`) | `14,037` | yes | [`2u4razr7x2vRo43Q…`](https://explorer.solana.com/tx/2u4razr7x2vRo43Qv9i5qSfERFHnUY1ThCMcrr9hFqjB9Gid1f2ZH9M6nwmfwoFtX7DgLNMPiHRVXP39zX8SJYYJ?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SPL | `wrong_carrier` | `1095966776` (`0x41532038`) | `17,451` | yes | [`519h78bt24JnMZCc…`](https://explorer.solana.com/tx/519h78bt24JnMZCcQnYE8ZwGq65su6uzoE5xfeWjFf6crYe98mmxBiMbBwhtuEQ3Ac4Y7ckPJUCDqoAvyK8q8rAc?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| SPL | `old_noop_carrier` | `ProgramAccountNotFound` | `0` | yes | [`29CFuKVYqKHTKHZ7…`](https://explorer.solana.com/tx/29CFuKVYqKHTKHZ7dqH1SShR3EFcPqesS7jUBC8GPgBeScc8m1euo8NP7rBoxuTyvN6KFKEChtGEpR4oCysrJU4T?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |

Retired width-8 instructions ran on chain against the SOL pool and the verifier through [edgenet7/retired7.py](edgenet7/retired7.py) ([edgenet7/retired7.json](edgenet7/retired7.json)). All seven cases failed with `InvalidInstructionData` and left protected accounts unchanged.

| Case | Error | CU | State unchanged | Signature |
|---|---|---:|---|---|
| `retired_pool_as8i` | `InvalidInstructionData` | `2,578` | yes | [`43wsmLLHods8pnGg…`](https://explorer.solana.com/tx/43wsmLLHods8pnGgZNr7Cn8RY1hoS7Ak2YkwsjFQh92688z8YTFJ5VZXuWxvvMt8QoNouc6kcSmGePXbWuy6Hgvz?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| `retired_pool_as8c` | `InvalidInstructionData` | `2,594` | yes | [`rXWxT2fSQ6Na72yL…`](https://explorer.solana.com/tx/rXWxT2fSQ6Na72yLBBxPJcBXm3SLJvmqWqZ9gACE6q3JHXqczQ8h3k1kap5WGxaXarJBgTUu9Rmkj3WLrPZnWVK?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| `retired_pool_as8d` | `InvalidInstructionData` | `1,518` | yes | [`5RmB9q5QzkmRujGY…`](https://explorer.solana.com/tx/5RmB9q5QzkmRujGYeXfr386nySUYtpvENbdR1Lj7dpaNMAvSWrzC9ZSSZqrAPYY8oKweq3j2u3HgxKhEnsDsNTVb?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| `retired_pool_asq8` | `InvalidInstructionData` | `3,124` | yes | [`3Urftt5sD8juR9Ex…`](https://explorer.solana.com/tx/3Urftt5sD8juR9ExKz14xUk4WXFULAJYqEVTX45DfvnQ1wBq5i3XpVVk6autLccEU7NhXHcuaW1shanhiyY9xXSv?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| `retired_verifier_stage1_3_10` | `InvalidInstructionData` | `28` | yes | [`37X57TXM3xzT6Xw5…`](https://explorer.solana.com/tx/37X57TXM3xzT6Xw5wJrtd3RWMossz551YL17jwGdVBUG9La4n9P5J1zQznsBbNxvbupiXcAfgcAbCde1yVR4NnQ9?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| `retired_verifier_stage1_3_11` | `InvalidInstructionData` | `28` | yes | [`3hD5MPHJKkS8ist9…`](https://explorer.solana.com/tx/3hD5MPHJKkS8ist9WD7NhFATuTwknVDtZSNeb9m8vXQqzfN9PTBBhVENJUbsCkEydjKqy1JCkRJhVmPHwHZB8GKU?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |
| `retired_verifier_asq8` | `InvalidInstructionData` | `36` | yes | [`XtmheCYMVm9khbRp…`](https://explorer.solana.com/tx/XtmheCYMVm9khbRpewoXCaDArP88kbehXdAhMDG3Yq84r6XKyH7bmRKN4CKyyHJQqtT3wcZHUYbxWe1ArXHPeXK?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |

No new on-chain code path was introduced relative to V2-PIN-7 (the Pool and verifier differ from the pinned binaries only in compiled constants). The remaining on-chain checks of V2-PIN-7 are covered in LiteSVM ([V2-PIN-7.md](V2-PIN-7.md)) and on devnet ([DEVNET7.md](DEVNET7.md)).

## 6. Program metadata

The Program Metadata program (`ProgM6JCCvbYkfKqJYHePx4xxSUSqJp7rh8Lyv7nk7S`) is deployed on Edgenet. Each of the five programs received a canonical `security` metadata account written with the upgrade authority via `@solana-program/program-metadata` 0.11.2, containing the program name, `project_url` (`https://github.com/DJBarker87/aspisZK`), `source_code` (`https://github.com/DJBarker87/aspisZK/tree/main`), `contacts` (owner email, on-chain only), `policy` (repository URL), and `preferred_languages` (`en`). The metadata JSON files stay in the run directory outside the repository. Every account was read back with `program-metadata fetch`, decoded cleanly, and matched the written JSON; re-dumping all six program ELFs confirmed no binary changed.

| Program | Name on chain | Metadata account |
|---|---|---|
| Verifier | Aspis V2 Verifier (Edgenet test) | `3MDiNiBqvEuBahmrCKnwKVNGHxLhrbPXWhomU1kC5qAn` |
| Pool | Aspis V2 Pool (Edgenet test) | `6i1Fwb6qfiVEKi1pGr5SQGjKVdmup7nRSnWo8tpk4LTY` |
| Registry | Aspis V2 Registry (Edgenet test) | `5t7CxHKYNzc2qm6zmdYWwotcnz4cYiVVjSyUoUmeEN9w` |
| Upload | Aspis V2 Upload (Edgenet test) | `2zZ2SYYHpzwzTF2L7EaaYvmLRj6ECWrzfeSetGgJDxM3` |
| Carrier | Aspis V2 Carrier (Edgenet test) | `4wEJbf6yviiAYNJTA11tBstejxWc8yUx8f6Ry2a77WN5` |

## 7. SOL used

The throwaway payer received 300 SOL from the Edgenet faucet (three requests of 100 SOL). After the main run, negatives, retired-instruction checks, and metadata writes, the seven throwaway wallets hold 286.40 SOL in total (payer 204.587030, governance 3.000000, funding 39.988520, user 37.399990, payout 1.074000, destination 0 at 0.150000, destination 37 at 0.200000), so 13.60 SOL went to rent, fees, and pool vaults. Program and ProgramData accounts hold 10.616 SOL in total (Pool 2.185781, Verifier 6.822978, Registry 1.250357, Upload 0.138149, Carrier 0.109585, and the second no-op copy 0.109585 SOL), all left open and upgradeable.

## 8. Scope and provenance

This run does not cover the browser wallet, Registry V2 (which requires immutable programs and precludes writing metadata through an upgrade authority), or altered-proof, replay, and wrong-destination transactions on Edgenet (which the relayer refuses before submission; those negatives are covered on devnet in [DEVNET7.md](DEVNET7.md)).

Branch `v2-128-deploy7`, base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. SBF builds used `cargo-build-sbf` tools v1.57, arch v3, `--offline --locked -j 2` (Pool 45.77 s, 655,896 KiB peak RSS; ID-bound verifier 43.38 s, 649,036 KiB peak RSS; zero swaps); services and CLI used Rust 1.94.1, `--release --locked --offline -j 2` (services 90.95 s, 546,072 KiB; CLI 100.53 s, 568,672 KiB; negative relayer 89.05 s, 545,940 KiB; zero swaps). All keys were fresh throwaway keys generated for this run. Build target directories on `BUILD_HOST` were deleted after compilation. Drivers and collectors: [edgenet7/run_edgenet7.py](edgenet7/run_edgenet7.py), [edgenet7/collect_edgenet7.py](edgenet7/collect_edgenet7.py), [edgenet7/neg7.py](edgenet7/neg7.py), [edgenet7/retired7.py](edgenet7/retired7.py).
