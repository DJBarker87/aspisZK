# Aspis V2-PIN-5R local operations tooling and H1–H5 hardening modules

This document records the re-targeting of the parameterised deployment, authority-audit, and recovery scripts under [docs/v2-128/ops/](ops/README.md) from `V2-PIN-2` to the relocated `V2-PIN-5R` workspace ([V2-PIN-5R.md](V2-PIN-5R.md)), the full end-to-end validation run against a local Agave `4.4.2` `solana-test-validator` using fresh throwaway keypairs, and the standalone H1–H5 hardening crate under [docs/v2-128/hardening/](hardening/README.md) modelled on Aspis V1. No deployment to devnet or mainnet was executed, no existing wallet or simulator key files were read or modified, and zero files outside `docs/v2-128/` were edited.

Target not yet established for the complete Aspis V2 objective of more than 128 bits of classical attack-work security without grinding within 1,300,000 compute units (CU) for verification and settlement in one Solana transaction after proof staging. Local operations tooling and client-hardening modules address deployment discipline, authority verification, rent recovery, and `PARITY2.md` items H1 through H5; remaining formal obligations sit in [V2-PIN-5.md](V2-PIN-5.md) and [PARITY2.md](PARITY2.md), including prover-to-model refinement, multi-submission campaign soundness over shared hash logs, `PairLeafCR` and `PairLeafZeroPreimage` bounds, and correspondence with the compiled SBF binaries and Solana runtime.

## Changes from `V2-PIN-2` to `V2-PIN-5R`

Every script under `docs/v2-128/ops/` keeps runtime parameterisation with zero hardcoded addresses, endpoints, or paths. Both `deploy_v2.py` and `recover.py` now refuse non-loopback RPC hosts unless `--allow-devnet` is explicitly supplied, in addition to refusing mainnet genesis unconditionally and refusing devnet genesis without `--allow-devnet`.

Inside `v2_ops_helper.rs`, four protocol changes align the host helper with `V2-PIN-5R`. First, `action_build_deposit_w24` uses `AS2D` v2, taking a depositor-selected `lane_id < 8` and `expected_leaf_index < 2^20`, deriving the deposit salt via `derive_deposit_salt_24(lane_id, leaf_index)`, and emitting the `64`-byte header format. Second, `action_prove_payment` derives output salts via Faerie Gold D1 parallel squeezes (`derive_output_salts_24(&nk, &in_salt)`) and constructs `OutputNoteWitness24` without a caller-chosen `salt` field; it also accepts `all_lanes_data_hex` so `run_local_e2e.py` avoids proving twice when the derived output lane differs from lane `0`. Third, `prove_f5w24_fixture_with_ranks` uses the `V2-PIN-5R` four-argument signature behind `deterministic-test-seed`. Fourth, `PROFILE` and `RELEASE` match the `V2-PIN-5` Option B3 deployment bindings in `programs/r1-cost-probe/src/r1_pool_adapter_w24.rs` (`0xdb, 0x47, ...` and `0x84, 0x7c, ...`). During bring-up, the first run with stale `V2-PIN-2` bindings was rejected on-chain by the verifier adapter with `InvalidInstructionData` at `2,086` CU, confirming cross-pin isolation. In `run_local_e2e.py`, a four-attempt retry loop handles transient `LeaderTpuCacheService` startup errors during the deliberate abandoned-buffer `solana program write-buffer` test.

## Local Agave `4.4.2` validation on `V2-PIN-5R` (**measured**)

All builds and validator runs executed inside capped `systemd-run --user --scope` cgroups with `MemorySwapMax=0` on `BUILD_HOST` (`MemoryHigh=6G`, `MemoryMax=8G` for builds; `MemoryHigh=3G`, `MemoryMax=4G` for `solana-test-validator`). The ID-bound verifier ELF compiled from the unchanged relocated `programs/r1-cost-probe/` tree with fresh throwaway Pool and Registry IDs in `45.40` s at `636,360` KiB peak RSS (`0` swaps), producing a `1,761,064`-byte sBPFv3 ELF (`0beffbcbea0ae894c02c5ac55461036b039500775d83b3007f14787d2c3c85cb`), matching the byte length of the pinned `V2-PIN-5R` verifier ELF (`72256713...`). `v2_ops_helper` compiled in `1.76` s at `260,500` KiB peak RSS (`0` swaps). The Pool used the exact pinned `V2-PIN-5R` ELF `48502802b3051d76cdd08fbdfe09f8b60b3e3608550210ca6843060d634d7765` (`505,272` bytes), alongside the unchanged `aspis_registry.so` (`c0327271...`, `182,736` bytes) and `aspis_upload.so` (`aea11f3e...`, `22,152` bytes).

| Step | Measured CU | Limit | Result |
|---|---:|---:|---|
| `AS2I` native SOL pool initialise | `88,590` | `300,000` | Master, 8 lanes, and vault initialised |
| Registry V2 `InitializeV2` | `106,083` | `600,000` | Verifies immutable registry ELF SHA-256 on-chain |
| Registry V2 `ScheduleProfileV2` | `899,901` | `1,400,000` | Hashes `1,761,064`-byte verifier ELF on-chain |
| Registry V2 `ActivateV2` | `13,152` | `200,000` | Activates verifier entry |
| Registry V2 `FreezeV2` | `8,968` | `200,000` | Sets `IMMUTABLE` flag and zeroes authority |
| `AS2D` v2 deposit (32 B payload, lane `0`) | `740,045` | `900,000` | Pool-derived deposit salt; all 8 lanes populated |
| `AS2C` checkpoint 0 | `265,466` | `500,000` | Commits 8-lane global root |
| `ASQ2` native SOL withdrawal, fee 37 (single TxV1) | `1,247,182` | `1,299,999` | `+52,817` CU headroom; `888`-byte `ASR24V01` (`978f99a7...`); `48`-byte `ASNF24V1` marker |

Proof generation for the fresh withdrawal took `5,327` ms (`65,372`-byte proof staged to `66,220` bytes through `18` `aspis-upload` writes). `authorities.py` passed positive snapshot write and verification, confirming `upgradeAuthority: null` on the verifier, registry, and upload programs, retained upgrade authority on `aspis_pool`, and frozen Registry V2 authority, and rejected all three negative tests (wrong expected hash, tampered snapshot, and wrong Pool authority). On-chain `wrong_destination`, `altered_proof`, and `replay` transactions were rejected with vault state unchanged.

### Before/after lamport accounting (**measured**, local rate `6,960` lamports/byte)

Deliberate leftovers before recovery matched the earlier test: open `66,220`-byte upload staging account (`461,782,080` lamports), open `1,768`-byte verifier checkpoint (`13,196,160` lamports), abandoned `22,152`-byte deploy buffer (`155,326,320` lamports), and three funded throwaway test SOL accounts. Running `recover.py --close-programs` twice produced exact zero-delta reconciliation:

- Starting authority balance: `50,000,000,000` lamports.
- Balance after `deploy_v2.py`: `32,778,583,880` lamports.
- Balance before recovery: `30,049,621,120` lamports.
- Balance after recovery pass 1 and pass 2: `34,514,772,880` lamports (`+4,465,151,760` recovered, `idempotent_delta = 0`, `open_buffers_remaining = 0`).
- Net spent: `50,000,000,000 - 34,514,772,880 = 15,485,227,120` lamports.
- Locked and spent sum: `13,690,062,480` (immutable registry, upload, and verifier) + `1,141,440` (closed `aspis_pool` 36-byte shell) + `368,323,200` (unrecoverable Pool and Registry PDAs) + `1,413,000,000` (vault deposited change) + `12,700,000` (exact transaction fees) = `15,485,227,120` lamports (`unexplained_lamports = 0`).

Full redacted outputs sit in [ops-evidence/v2_ops_pin5r_local_e2e.json](ops-evidence/v2_ops_pin5r_local_e2e.json) and [ops-evidence/authorities_pin5r_local_sample.json](ops-evidence/authorities_pin5r_local_sample.json).

## Standalone H1–H5 hardening crate (`PARITY2.md`)

Because `v2-wallet-service/` files are pinned in `docs/v2-128/pin6/pin6-sources.sha256`, `PARITY2.md` items H1 through H5 are implemented as a standalone library crate at [docs/v2-128/hardening/](hardening/README.md) modelled directly on Aspis V1 under `crates/aspis-pool-wallet-v1/src/`. Integrating these modules into `v2-wallet-service` and `v2-browser-wallet` can happen in a future pin cut without altering the `V2-PIN-5R` source pin today.

- **H1 (`rpc_quorum.rs`):** enforces `https://` endpoints (allowing loopback HTTP only behind an explicit test flag), rejects embedded userinfo, queries, fragments, and zero ports, generates monotonic JSON-RPC request IDs with overflow checking, computes canonical two-provider set and request-binding SHA-256 digests, and requires exact payload agreement above `startup_checkpoint_slot`.
- **H2 (`unix_signer.rs`):** validates private `0600` Unix domain sockets (rejecting symlinks, group/other permissions, and group/world-writable parent directories) and exchanges bounded `ASH2`/`ASR2` framed messages with constant-time SHA-256 checksum and request-digest verification.
- **H3 (`execution_journal.rs`):** maintains an append-only SHA-256 hash-chained JSONL execution journal enforcing `Simulated -> Signed -> Submitted -> FinalizedSuccess | FinalizedFailure | ExpiredBeforeLand` (blocking `FinalizedFailure` to `ExpiredBeforeLand` conversion) and joins finalized status hints to agreed block/ingest receipts across startup receipt, provider set, landed slot, signature, and outcome.
- **H4 (`tls_ratelimit.rs`):** validates TLS termination configuration (mode `0600` key, TLS 1.2 or 1.3 minimum, body and timeout caps, and trusted-proxy-only `X-Forwarded-For` resolution) and provides persistent fixed-window per-IP and global rate limiting with fail-closed table saturation.
- **H5 (`note_store_v2.rs`):** implements an `ASN2` v2 XChaCha20-Poly1305 encrypted CLI note store for canonical width-24 `M31^10` note openings and Option B3 pair-leaf slot indices, binding pool, master, lane, leaf index, slot index, access class, and commitment in AEAD associated data, with `ZeroizeOnDrop` wrappers, key rotation, and mode `0600` atomic file writes.

Compiling and running `cargo +1.94.1 test --release -j3` on `BUILD_HOST` inside a `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` scope passed `9` of `9` unit tests in `2.18` s at `222,736` KiB peak RSS with zero swaps (**measured**).

## Where this comes from

All `V2-PIN-5R` operations scripts, redacted local-validator evidence, and H1–H5 modules live under `docs/v2-128/ops/`, `docs/v2-128/ops-evidence/`, and `docs/v2-128/hardening/` on branch `v2-128-fuzzops`. All temporary build outputs, target directories, throwaway keypairs, and validator ledgers on `BUILD_HOST` were deleted after collecting evidence.
