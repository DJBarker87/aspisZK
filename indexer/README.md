# Aspis V2 standalone finalised indexer (`docs/v2-128/indexer/`)

Standalone Rust indexer for Aspis `V2-PIN-5R` (`PARITY2.md` item C3), modelled on Aspis V1's `crates/aspis-pool-wallet-v1/src/finalized_indexer.rs` and `scan_state.rs`. It stays under `docs/v2-128/indexer/` so every file pinned by `docs/v2-128/pin6/pin6-sources.sha256` remains byte-identical.

## Components

- `src/types.rs`: commitment policy (`RpcCommitmentV2::Finalized` only; `Processed` and `Confirmed` fail closed), Option B3 width-24 pair-leaf records (`second_occupied` bit in lane 22, zero commitments accepted in either slot), checkpoint/marker/root-page records, and wallet-rescan bundle layout compatible with `v2-browser-wallet`'s `flow_balance`.
- `src/decoder.rs`: strict bounded base58/base64 decoding, `AS2I`/`AS2D` v2/`AS2C`/`ASQ2` instruction decoding, `ASPF24L1` v3 lane (`928` B), `ASPF24C3` checkpoint (`200` B), `ASP2` root page (`5,184` B), and deterministic B1 `ASNF24V1` marker (`48` B) authentication, plus `ASC8` v2 delivery carrier validation.
- `src/state.rs`: transactional `IndexerStateV2` state machine with clone-based rollback on failure, duplicate-signature and slot-regression refusal, full 8-lane root and `lane_sequences` checkpoint verification, bidirectional marker reconciliation, multi-master filtering, and domain-separated SHA-256 checksummed atomic `0o600` persistence.
- `src/rpc.rs`: finalised-only JSON-RPC client (HTTPS required unless `allow_loopback_http` is set for loopback testing; query/fragment/userinfo forbidden; URLs omitted from error strings).
- `src/bin/indexer_v2.rs`: CLI/daemon supporting `sync`, `snapshot`, and `serve` (`/health`, `/status`, `/lanes`, `/checkpoints`, `/markers`, `/events`, `/wallet-rescan`).
- `overlays/`: reproducible Python overlays (tested on `BUILD_HOST` in a scratch copy without modifying `V2-PIN-5R` pinned files) for:
  - `workspace_unify.py` (`PARITY2.md` A15): moves `crates/aspis-pq-notes`, `crates/aspis-wallet`, `v2-browser-wallet`, and `v2-wallet-service` into the root Cargo workspace.
  - `hardening_integrate.py` (`PARITY2.md` H1–H5): integrates `docs/v2-128/hardening/` into `v2-wallet-service` (`lib.rs`, `relayer_v2.rs`, `keeper_v2.rs`, `cosigner_v2.rs`).
- `test_indexer_local.py`: end-to-end local Agave `4.4.2` `solana-test-validator` test deploying the V2-PIN-5R programs with fresh throwaway keys, executing `AS2I`/`AS2D` v2/`AS2C`/`ASQ2`, running `indexer_v2 sync` and `snapshot`, verifying negative checks, and reconciling the wallet rescan bundle against on-chain balances and roots.
