# Devnet runs the HVZK verifier: fresh Pool program id, 10 December 2026

Owner decisions of 10 December 2026, relayed by the lead: (a) deploy the HVZK verifier with a fresh Pool program id: the
unchanged Pool binary, a new verifier, a new registry entry and master; rehearse on a local validator first; (b) close the
old Pool program `4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1` and recover its rent to the upgrade authority. The old
verifier `EEw9HFDbfkenXE4KzrjMgWbofZbeMcdM4Lxr8GmL5GsQ` is immutable and stays deployed. Later instruction (coordinator, the
owner): do not let a proof recompile gate the deploy; re-emit `AspisX1` and recompile its importers last, as bookkeeping.

Source: branch `codex/devnet-hvzk-20261210` from the main candidate `659b1fa527a` (archive
`codex/main-candidate-hvzk-20261210b`). The build tree for every artifact below is `e4dd9c58366` (git archive).

This is a deployment record. Nothing is proved here.

## 1. What changed in the source

| File | Change |
|---|---|
| `build/programs/build-programs.sh` | `ASPIS_R1_POOL_PROGRAM_ID` = `FWWkFSxs9ZnbxLaqEmvCZYRRE9SZT9SJWV2tDADYr15t`; verifier hash of record `47b183cd…` to `2399123a14f5974c909c9e187de184f68f53cdaa53f45d13ea285b9898328cc9` |
| `build/programs/build-programs-devnet.sh` | the same Pool id; now also builds the verifier as sBPFv3 (`--arch v3`, features `aspis`): `e3af63e4f6c93632988d99852bb1d61b6f05a1e88b8dd406ad8e877ce48e6340` |
| `build/proofs/emission/config/verifier.json` | the same Pool id in `extra_env` |
| `crates/aspis-wallet/src/bin/setup_sol.rs` | default Pool and verifier ids; `VERIFIER_HASH` = `e3af63e4…` (the registry hashes the ProgramData bytes after the loader header; the verifier is deployed with `--max-len` equal to its ELF size, so this is the ELF hash) |
| `crates/aspis-wallet/examples/relayer_devnet.rs` | the same Pool id and `VERIFIER_HASH` |

The registry program id `9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q` is unchanged. Only the verifier reads
`ASPIS_R1_POOL_PROGRAM_ID` (`programs/r1-cost-probe/src/r1_pool_adapter.rs`, `option_env!`), so the Pool binary does not
change. The page reads the deployment from `demo.json` (`demo-solflare-browser/src/local_payment.rs`, `deployment`), so the
page wasm does not change; its compiled-in default ids are not used on devnet.

A new sBPFv3 verifier build was needed because devnet enforces SIMD-0500 (no new sBPFv0 deployments); the verifier of
record `47b183cd…`/`2399123a…` is the sBPFv0 build of the same source.

## 2. Builds (build host, each step in its own scope: MemoryHigh 6G, MemoryMax 8G, swap 0; logs in `devnet/`)

| Artifact | Toolchain | SHA-256 | Size |
|---|---|---|---:|
| Verifier v0 (record) | Solana 3.1.13, platform-tools v1.52 | `2399123a14f5974c909c9e187de184f68f53cdaa53f45d13ea285b9898328cc9` | 969,088 |
| Pool v0, Registry, upload (record) | same | `7066b088…`, `5e128d77…`, `9b2ab3d4…` (unchanged) | |
| Pool sBPFv3 (devnet) | Agave 4.4.2, platform-tools v1.57 | `31ad377c21a8e5451a241cd288657af06d7d555c79592ebf338cb05b43529cba` (unchanged) | 365,376 |
| Verifier sBPFv3 (devnet) | same | `e3af63e4f6c93632988d99852bb1d61b6f05a1e88b8dd406ad8e877ce48e6340` | 901,184 |
| relayer (release-quick) | cargo 1.94.1 | `636a30cd365af21343302df71c568ec8c3f131445a68f5391316c27de4f1b134` | |
| setup_sol (release-quick) | cargo 1.94.1 | `a394befe2dad1d260355f4c623e6ef23f8b4ad139f43ecf2acd1c6e28227a1e4` | |
| page wasm (fixed path) | nightly-2026-09-17, wasm-bindgen 0.2.130 | `c1aaff1a1d560827a295365432709b98fcc5374dd16554af9982079106e3d916` (JS `77a89e42…`), as at the landing | |
| demo_server.py | (source) | `a994d589…` (unchanged) | |

Byte comparison of the v0 verifiers: the new `2399123a…` and the landing's `47b183cd…` have the same length and differ in
exactly 32 bytes (offsets 937,465 to 937,496); replacing the 32 bytes of the old Pool id by those of the new id in the old
binary gives the new binary exactly. The old id occurs once in the old binary and not in the new; the new id once in the new.

## 3. Local validator rehearsal (build host, `rehearsal/`, scripts in `scripts/rehearsal/`)

`solana-test-validator` (Agave 4.4.2) with the registry, upload and noop programs as cloned devnet accounts (9 December),
warped to the devnet slot, devnet rent (2,575 lamports per byte, rent features pending as on 9 December), and the 27
features active locally but not on devnet deactivated (`rehearsal/deactivate.txt`, from `feat_local.json` and
`feat_devnet.json`). Two first attempts failed for rehearsal reasons, not product reasons, and were fixed before the run
recorded here: the local `TestFeature1` ("disables execution of SBPFv0") blocked the v0 registry, and without the warp the
cloned registry ProgramData was deployed "in the future" (both gave `ProgramCacheHitMaxLimit` on `registry-init`).

The new Pool and verifier were loaded at their real ids under a local test authority (no real key left the Mac); the
devnet command shapes were rehearsed on throwaway ids. Results (`rehearsal/step_deploy.log`, `setup.log`, `drive-hvzk.log`,
`drive-diag.log`, `audit.log`):

- deploy Pool (`--max-len 365376`) and verifier (`--max-len 901184`), verifier `--final`, dumps `31ad377c…` and
  `e3af63e4…`: PASS; `program close` of a Pool reclaims 0.941288675 SOL: PASS;
- `setup_sol setup` (registry-init, schedule with hash `e3af63e4…`, activate, freeze, pool-init, 8 provisions) and
  checkpoint 0: PASS (65.9 s);
- page (headless Chromium, test provider, page wasm `c1aaff1a…`): deposit 0.100; private sends 0.030 and 0.020 to `acct:1`
  (the second spends the change of the first); scans; two equal public withdrawals of 0.010 to two empty accounts (each
  received 10,000,000 lamports): all PASS, each payment about 15 s;
- notes afterwards: `acct:0` 18 units (100, 67, 44, 31 spent; 18 unspent), `acct:1` 50 units (30 and 20 unspent);
- audit: 4 relayer transactions, 0 failed, no test user key in any; vault 76,329,600 = 329,600 + 76 x 10^6 (8 keeper
  units + 18 + 50).

## 4. Devnet

Cluster checked by genesis hash `EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG`. Program steps from the Mac with Agave
4.4.2 (`scripts/deploy-hvzk.sh`, key files passed by path only); registry and pool steps from the build host with
`setup_sol` and the service keys (`scripts/devnet-setup.sh`); service swap `scripts/swap.sh`.

### 4.1 Addresses

| Item | Address |
|---|---|
| Pool program (upgradeable, authority `CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t`) | `FWWkFSxs9ZnbxLaqEmvCZYRRE9SZT9SJWV2tDADYr15t` |
| Pool ProgramData | `37hF5MWYdTcMSASPKRdtFqcakAGnJr42QCJ48jPk36bu` (365,376 bytes, 0.941288675 SOL) |
| Verifier program (immutable, authority none) | `ADhVUQiTAL9uYcWS2qCr7z5dYTGWSAmRasQnE3GJc2iq` |
| Verifier ProgramData | `CaAdCwsv1NbykJasC9VioEKnzqGrnMYbAfzmrQJgHKtJ` (901,184 bytes, 2.320994275 SOL) |
| Registry program (unchanged, immutable) | `9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q` |
| Registry account (v2, frozen) | `8kjsPeAUzvxjtQzsFRRPXgTWz7oAL4fSfZcTNz6VNs8g` |
| Registry entry (names the new verifier, hash `e3af63e4…`) | `CvhRDvY7jCjt1n69RBJFsMY3Hop7mUk5Xi8XrBKcSyPq` |
| Native-SOL master (pool account) | `CuQyJ9rW79FXNDMhX4WxfcKNUYrhTK3viZEmKgn6i7dx` |
| Native vault | `9aLM8fqpAYmxozgHMRxfCzJ7prgfwPg1ZvbqNuRhz22s` |
| Checkpoint 0 | `HnD1tXrtAX9S42qiCTFNjrqe4mff3QGMLACTzoVUVvtt` |
| Upload program (unchanged) | `9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5` |
| Lanes | as in `demo.json` on the host (`devnet/devnet-setup.log`) |

### 4.2 Transactions (UTC 10 December 2026)

| Step | Signature |
|---|---|
| Pool deploy (12:43:29) | `2oudcNkqSWoged5eASbWCqTgSZBzLRFt51kka1goxyPkVEGyDZmpBTCS3enFHydkCG1Lh6mv9pniPWhpnyNt9rA7` |
| Verifier deploy (12:44:18) | `43oc3nZDTSfAHq3ZuiCFpgR1Kuw8qpjEdXvJWhgfG2uz49wPno2CfZ17EsgTGBRzygsxkJKyYqgZmubB7eGLg29j` |
| Verifier upgrade authority removed (12:44:20) | `5KF6tKsJ3i7BdfFkjk1cmv3isbtxb8AknGipgAEtaU5NwXT7xQ4rPrdWRWhR7uvu3ihsDyn23tspMDsbCP2zULTM` |
| registry-init | `3XT1FaoNFAtcvsrimdCKQspfhYXaXgcfRiU8cz1Phxrm4XZCsgwvJxthz4vpvNhL13YWyWGZUo275Lqrird6NbZp` |
| registry-schedule (activation slot 531,546,792) | `65J5wzw87Qh9aUBVQ9r4nMCD69hG5BKtC3aPPn5R6koBU6LSwmPqT6bme7FKaSr2MtEffLRiikfJBAahMW5ETuTo` |
| registry-activate | `586fRRzcN1fiwnD4JvpWTUXqMXSgQz2YCLVE2t4aL74b2oud6feFiNx2eE8i4zZ8vBx7bKY8UXLMq8KsjGyGgw3u` |
| registry-freeze | `5WGASsaPxxfKrRdzEwX31upR3GPtTofsFNqTAP8dpebZZh4S5LMpZRASdWqFQpQ58YefUZfi9ZnGXLAb6GPESUaF` |
| pool-init | `3dv9oK8ArtwUbtc49FaGThX7v9twhgBonGsUbz2qGJ5udtQKz3cqz7BLdSrc7w3o3mbpXEPBg9LMu4vBkYsjqjGU` |
| provision-0 … 7 | `4erx8mLK…`, `4KcHH3QE…`, `5jX4Nymk…`, `NVVzq2bq…`, `3U3m8498…`, `3wKaWqoA…`, `qJkM5e17…`, `5RVViaTR…` (full in `devnet/devnet-setup.log`) |
| checkpoint 0 (12:45:30) | `33iBZy5vUkRnpqsRMPVm2RHzpAcyePyeetBz2iR9Bkh2KCAz9c5naabGjpkd1PU8cCYkZ3Kz3HMocMHTGszntGaE` |
| Old Pool `4hxEyoU8…` closed, rent to the authority (12:45:37) | `33KENMkHcHFpSZCJZL6ZX1GaNuiMopXbijtipEkxQ3hp2suPAShGWkMxW4JP1HLPmZhNY7Twmd3EH45A8Jam7CBa` |

Dump hashes after deployment: Pool `31ad377c…`, verifier `e3af63e4…` (`devnet/deploy-programs-2.log`). No buffer of the
authority remains open.

Failed attempts, kept for the record. The first `program deploy` of the Pool (12:28, public RPC, `--use-rpc`) and two
`write-buffer` attempts without `--use-rpc` (12:34 to 12:40) ended with "Data writes to account failed: Max retries
exceeded"; nothing was deployed. The first attempt's ephemeral buffer `DraUQhaVLFcW4AZgPYEyC22YwJCRA5KS9o715qLmJJSv` was
closed and refunded (`devnet/close-failed-buffer.log`; net cost 195,000 lamports); the buffer of the next attempts
(`6tjqhQw4…`, own key file) was completed through the keyed RPC of the services and consumed by the deploy. The deploy
script now writes to a buffer whose key file it owns, so a failed write resumes on the same buffer.

### 4.3 Balances (lamports)

| Account | Before | After |
|---|---:|---:|
| Authority `CVZJcAv9…` | 10,324,858,706 | 7,996,509,831 |
| Service payer `AFvNNjAb…` | 1,268,770,600 | 1,064,898,200 after setup and checkpoint 0 |
| Old Pool ProgramData `HQYymGAS…` | 941,288,675 | closed |

Authority: spent 2,328,348,875 = Pool ProgramData 941,288,675 + verifier ProgramData 2,320,994,275 − rent recovered from the
old Pool 941,283,675 (941,288,675 less the 5,000 fee) + 7,349,600 in fees (including the failed attempts).

Rent recovered from the old Pool: 0.941283675 SOL net (0.941288675 SOL reclaimed).

Consequence of the close, as decided: the old Pool's vault `8WEENWDcFpbfgypvTLyfCqLj98mbRm1SuWyZ4gKToQkV` holds
8,106,329,600 lamports (8.106 SOL of devnet SOL) that no program can move any more, and every note of the old pool is now
unspendable. The old master, lanes, registry account and entry also keep their rent.

### 4.4 Host services

Before the swap the current files were kept as `bin/relayer.pre-hvzk`, `bin/setup_sol.pre-hvzk`, `svc/relayer.json.pre-hvzk`,
`run/public/demo.json.pre-hvzk`, `web.pre-hvzk`. Installed: relayer `636a30cd…`, setup_sol `a394befe…`, web with page wasm
`c1aaff1a…` (the page JS was already the candidate's, including the wallet fix `a323335c43d`), `relayer.json` with the new
`pool` and `verifier`, `demo.json` written by `setup_sol --record-dir`. The old keeper-lane notes in the service key directory
were renamed `*.pre-hvzk`. The relayer, demo and RPC forwarder are active (12:45:45); the public page serves wasm
`c1aaff1a…` (`devnet/swap.log`).

### 4.5 Solflare acceptance

Requested from zk-de at 12:46 UTC (accept.mjs, profile 4: deposit, two private sends, a scan, two equal public withdrawals,
balance). zk-de's verdict goes to the lead's session and is not in this record. On chain, the new master shows 12 transactions
from 12:46:52 to 12:50:15 UTC after checkpoint 0, all without error (first `4tYfSWRe…`, last `2kMxb6wK…`), and the vault
went from 8 to 86 units; that is consistent with the requested sequence but is not the acceptance verdict.

## 5. Bookkeeping: the verifier translation and its importers

Re-emission (`scripts/emit.sh`, the emission tools of record, wall 2:43.6, peak RSS 2,535,456 KiB): of the verifier package,
only `src/AspisX1/Funs.lean` changes (`cd85f828…` to `3ee4abbf91cdddd2da1b6468a39f1b7eed959b8149458a033917112b3f6a8ecf`), and
it changes in one line, the base58 literal of the irreducible definition `r1_pool_adapter.AUDIT_POOL_PROGRAM`:

```
35778c35778
<     "4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1")) a
---
>     "FWWkFSxs9ZnbxLaqEmvCZYRRE9SZT9SJWV2tDADYr15t")) a
```

No hand-written Lean module names the old id or `AUDIT_POOL_PROGRAM`. The seven modules that use
`r1_pool_adapter.pool_program_id` (`AspisAdapterPoolIdentity`, `AspisAdapterRegistry`, `AspisAdapterRuntimeE1d`,
`AspisAdapterRuntimeE1dS2Entry`, `AspisBlitzRustNV4Defs`, `AspisBlitzRustNV5Consistent`, `AspisPaymentResult`) take it as
`r1_pool_adapter.pool_program_id = .ok poolId` for a variable `poolId`. The re-emitted file is not committed to
`proofs/extracted/` by this branch; the lead decides whether the main commit carries it.

Recompile of the importers (not a gate): `AspisX1.Funs` and the 3,343 modules that import it transitively (3,344, the
`proofmap impact` count plus the module itself), on hard-linked copies of the landing replay's sources and objects
(revision `1fe32599635`) with those 3,344 objects removed, 2 workers, each compile in its own scope (MemoryHigh 6G,
MemoryMax 8G, swap 0), walker `replay_walk_pin3.py`. Work dir `OFFLOADS/devhvzk-20261210/recompile` (`SUMMARY.txt`,
`walk.outer.log`, `receipts/`). Result: see section 6.

## 6. Recompile result

RUNNING at the time of this record (started 12:50 UTC; at 12:57 UTC 175 of 3,344 done, 0 failed, 0 blocked; expected
about 3.5 hours at 2 workers). Log: `OFFLOADS/devhvzk-20261210/recompile/SUMMARY.txt` and `walk.outer.log`. Any failure there
is a finding (only a string literal inside an irreducible definition changed) and must be reported, not repaired.
