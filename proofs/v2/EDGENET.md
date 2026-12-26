# Aspis V2-PIN-5 on Anza's Edgenet: deployment, and the settlement blocker

On 23 December 2026 we deployed the four V2-PIN-5 sBPFv3 programs to Edgenet, Anza's public test cluster for post-quantum work, initialised a native-SOL pool and an SPL pool, and ran deposits and checkpoints on both. The eight-payment matrix did not run. The first settlement transaction was rejected at load with `ProgramAccountNotFound` because the cluster has no SPL Noop program at `noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV`, which V2-PIN-5 uses as its delivery-carrier program in every settlement transaction. We did not change any Rust source or any pinned ELF to get around this, so there are no payment, negative-test or ML-DSA results. The payment matrix on Edgenet is open, and the missing obligation is a decision on how to supply a carrier program.

All figures are measured from the `BUILD_HOST` run unless marked otherwise. The cluster was reached only through the public endpoint `https://edgenet.solana.com`, with throwaway keypairs created for this job and funded by `requestAirdrop`. Nothing was sent to mainnet or devnet.

## 1. What we checked about the cluster

| Item | Result |
|---|---|
| RPC version | `solana-core 5.0.0-alpha.2`, feature set `1495167912` |
| Genesis hash | `wnK3YuJPu95kQmNkCsSNZVphQBANPDxqXVrwBQndFWk` |
| Faucet | `requestAirdrop` answered at 10, 100 and 1,000 SOL; the payer reached 1,110 SOL. A 5,000 SOL request did not credit. |
| Rent | `getMinimumBalanceForRentExemption(1000)` = `7,850,880` lamports, i.e. `6,960` lamports per byte-year as on mainnet (devnet uses `2,575`). |
| BPF Loader Upgradeable | present; deployment through `solana program deploy` works |
| Loader v4 | absent |
| sBPFv3 ELFs | accepted: the 22 KB upload program deployed first, then all four programs |
| Transaction V1 (the format used for settlement) | accepted: pool initialisation, registry and deposit transactions all landed |
| SPL Token, Token-2022, ATA, Memo | present |
| SPL Noop `noopb9bk...` | **absent** (`getAccountInfo` returns null) |

We did not test v2 (SIMD-0759) transactions; see section 5.

## 2. Programs

Deployed upgradeable (authority: the throwaway payer `Ebv5VHbcd3sKLjr8PmTYCLtwFmyvcPARNy37ZS9xakpG`), `--max-len` equal to the ELF length, using the unchanged DEVNET5 `ops/deploy_v2.py`. Pool, Registry and Upload ELFs match the pinned hashes. The verifier was rebuilt from the pinned tree (`sha256sum -c pin5-sources.sha256` 11/11 OK) twice: without program IDs, which reproduced the pinned hash `722567136051d4bf...` (`1,761,064` bytes, `83.0` s, `634,988` KiB peak RSS), and with the new Pool and Registry IDs bound, which gave `dca63330bbb58e62...` (`2.2` s incremental, `214,840` KiB). The two ELFs differ in `124` bytes, and each bound ID occurs twice in the ID-bound ELF. All builds ran inside `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` scopes with `-j3`.

| Program | Program ID | ProgramData | ELF bytes | SHA-256 | ProgramData rent (lamports) |
|---|---|---|---:|---|---:|
| `aspis_registry` | `7HpZYXNdcjPp7zQ3u3evHtXx5kphnd4XhyzoQRHreCHQ` | `7vc1BD8pp4jAigfeQ2tjV6zhgCLqWCAySika2aeQggiA` | `182,736` | `c0327271...` | `1,273,046,640` |
| `aspis_upload` | `5voxUji6ULmdAXMiPHxtAaRr8TEKLGLGhdVexS182nNr` | `3VCHdfxT3sQYYCWwtpqAU18X2Mae2nPhBN72jg4PBE4C` | `22,152` | `aea11f3e...` | `155,382,000` |
| `aspis_pool` | `6wX7iorxHrJQWCJeBysxdu8tssuTyigZFMsJu8hn9LpY` | `9waR1PkdXFu8JpQRbBk76f3vBqqGs6uMs1UWdXZ3CJkS` | `505,272` | `48502802...` | `3,517,897,200` |
| `aspis_r1_cost_probe_program` (verifier, ID-bound) | `AUhLVmKtV89wJABvDJgSHALepcW292o6vXBWDXo1Vv9c` | `8xYaLTDR7SFFRNktURAjnYmtPEUjRPjS5KZoPDDossj2` | `1,761,064` | `dca63330...` | `12,258,209,520` |

The four programs cost `17.22` SOL of faucet money including buffers' transaction fees (payer balance `1,109.843` to `1,092.622` SOL). An earlier preflight deployment of the upload ELF alone, to confirm that sBPFv3 loads, is at `Pomf7RXgyL15WVZnutXwgTMe4UeHACT41fyPwiZCYWN` (deploy signature `3h4zHKcsT7K1ZjSyQbyVfSVahnfwEoqd6gcD17xdkthMBmNwaSewTpKQkbZiBJqeXm8zyp1vAKKQU1ip4j7FLRYB`); it is unused by the run, and the run deployed a second upload program because the deployment script does not reuse an upgradeable program.

## 3. Pools, registry and deposits

Both pools use the Registry V1 branch with upgradeable programs, as in DEVNET5. SPL mint `5dQAbxpqWcfrdHD4UMr4QvFCyhzfVXswiv9ESkv6UecL` (6 decimals, `asset_id = 77`); SPL master `95hKfQcBv1tyzMJsndCQScdcQHTpeu2eKPor7M2cjPiR`; SOL master (`asset_id = 1`) `CADxto75yTtQSdEGsDJTKRxEDc6jidFuWKGUd3vu6EKc`. `authorities.py --registry-v1` snapshot and verification passed for both pools.

| Operation | Edgenet CU | DEVNET5 CU (devnet) | Signature |
|---|---:|---:|---|
| `AS2I` SPL | `91,818` | `117,318` | `3i4m54oR6mxBG9sHVZdErisifLi8GPDTz17SscNDpn9RAFUYpaxm9N9gbbzwatsxsYn7iQZvw3JbxaBaDhzhyDb` |
| `AS2I` SOL | `88,586` | `96,086` | `57PF5yi6VFeSKsVr19Z2i8TFcGHQqaDd4Bn9zb5RtgaL5eq2LvAqJyJ2jWDYMKQr7pwSR6rMYYri8hzjybSZ7w72` |
| Registry V1 Init / Schedule / Activate / Freeze, SPL | `6,239` / `9,049` / `5,092` / `2,646` | `10,739` / `16,549` / `12,592` / `7,146` | not recorded by the runner |
| Registry V1 Init / Schedule / Activate / Freeze, SOL | `7,739` / `12,049` / `8,092` / `4,146` | `7,739` / `10,549` / `6,592` / `4,146` | not recorded by the runner |
| `AS2D` v2 x8, peak, SPL | `755,101` | `753,573` | not recorded |
| `AS2D` v2 x8, peak, SOL | `743,055` | `746,049` | not recorded |
| `AS2C` checkpoint 0, SPL | `265,482` | `266,982` | `5y2aW98Ne4i5449EibQNxZuJBs9jHz7Vw4t4oC4nkrDnVvMagfQbS47h7eZKNXyymgB8aoMvDfextVaSiyxVYEMw` |
| `AS2C` checkpoint 0, SOL | `274,466` | `271,466` | `233Z3hVVGSRqxbNddPfgNbLcCRYSzhdaZ1sbgY1y9nm5P99niAc2xVqs9oQckBE1eZnA6FN5LaiMUgKAGf1nw7XW` |

The differences from devnet are of a few thousand CU in both directions (the SPL `AS2I` and the registry transactions are lower on Edgenet, `AS2D` and `AS2C` differ by up to `3,000`). We did not investigate their cause; both clusters run different Agave versions (`5.0.0-alpha.2` against `4.5.0`) and the runner records no per-instruction breakdown.

## 4. Payment matrix: blocked

The runner generated the first proof (`SPL-transfer-fee0`, `65,372`-byte proof, `66,220` bytes staged, prover `5.47` s) and staged it through `19` transactions in `7.66` s using two upload workers (devnet needed `38`-`43` s through its rate limiter; Edgenet applied no rate limiting at `0.1` s request spacing). The settlement transaction is a Transaction V1 transaction whose first instruction is addressed to the delivery-carrier program `noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV` (`helper` `settle_ixs: [carrier_ix, pool_ix]`; the address is `POOL_V1_DELIVERY_CARRIER_PROGRAM` in the pinned Pool). Simulation failed on every one of four attempts with

```
Transaction simulation failed: Attempt to load a program that does not exist (ProgramAccountNotFound)
```

Every instruction in a settlement transaction therefore fails on Edgenet whatever the proof, so the eight payments, the twelve negative tests, and the CU, signature and headroom figures for settlement are not available. We did not send negative transactions, since a rejection for a missing program would say nothing about the Aspis checks.

The address cannot be created on a running cluster: deploying a program at it needs the keypair of that address, which nobody holds, and Edgenet's genesis did not include it. A search of the four ELFs for the 32-byte decoding of that address found no literal occurrence, so a binary patch is not a simple constant replacement, and in any case a patched Pool or helper is a different artifact from the pinned one. Options for the lead, none taken here: (a) a variant pin with a configurable carrier program ID, in the way the verifier already binds the Pool and Registry IDs through `option_env!`, with its own equivalence and negative-test gates; (b) asking the Edgenet operators to add SPL Noop at its canonical address; (c) no Edgenet payments until one of those exists. Option (b) needs no change to our artifacts.

The leftover state on Edgenet (programs, both pools, deposited lanes, SPL mint, staging account for the first proof) is public and unrecoverable by anyone but the throwaway payer; the staging account was not closed because the runner stopped on the error. We recovered no SOL, because the faucet supplies it freely.

## 5. Stretch goals

- ML-DSA-44 signing through a v2 transaction: not attempted. A web search found no public tooling for SIMD-0759 transactions (CLI or SDK), and without a working settlement transaction there was no Aspis payment to sign. Whether Edgenet accepts v2 transactions is unverified.
- Staging the proof in fewer, larger transactions: not attempted. Staging already finished in `7.7` s with `19` transactions, and the upload program's per-write limit was not tested above the current chunk size.

## 6. The PQ angle

The Aspis verifier checks a Circle STARK over M31 whose security rests on SHA-256 and Poseidon2 hashing and on algebraic bounds, with no elliptic-curve or pairing assumptions, so the proof system itself carries no pre-quantum assumption. Signing of the Solana transaction that carries a payment is a separate matter: on this cluster the transaction was signed with Ed25519, and the V2 note-encryption notes (X-Wing, a hybrid X25519/ML-KEM-768 key encapsulation) are carried as opaque bytes through the carrier instruction. We tested no ML-DSA-signed transaction, so nothing here shows an end-to-end post-quantum payment path.

## 7. Provenance

`edgenet/run1.log` is the runner log with the working directory replaced by `WORKDIR`; `edgenet/deploy_manifest.json` the deployment manifest; `edgenet/run_edgenet.sh.txt` the command line. The runner is the unchanged `devnet5/run_devnet5.py` with `--allow-devnet`, which in that script is the flag that permits any non-mainnet, non-loopback endpoint. The helper was built from the unchanged `devnet5/v2_devnet5_helper.rs` with toolchain `1.94.1`, features `r1p-check,aspis`, in a harness crate whose only change from the earlier harness is an added `aspis` feature forwarding to the cost-probe crate in its `Cargo.toml`. Build outputs on `BUILD_HOST` were deleted afterwards; the keypairs, ELFs and logs remain in a `0700` directory.
