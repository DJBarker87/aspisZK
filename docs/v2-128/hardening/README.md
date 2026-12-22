# Aspis V2-PIN-5R hardening modules (`PARITY2.md` H1–H5)

Standalone crate implementing `PARITY2.md` items H1 through H5 for Aspis V2-PIN-5R, modelled on the V1 modules under `crates/aspis-pool-wallet-v1/src/` while leaving every file pinned by `docs/v2-128/pin6/pin6-sources.sha256` untouched:

- `rpc_quorum.rs` (H1): HTTPS URL enforcement (loopback HTTP allowed only with an explicit test flag), monotonic JSON-RPC request IDs, canonical two-provider set digest, request-binding SHA-256, and strict agreement checks with checkpoint-slot monotonicity.
- `unix_signer.rs` (H2): private `0600` Unix domain socket validation (no symlinks, no group/other permissions, non-group/world-writable parent directory) and bounded `ASH2`/`ASR2` framed signing with constant-time SHA-256 checksum and request-digest verification.
- `execution_journal.rs` (H3): append-only SHA-256 hash-chained JSONL execution journal enforcing `Simulated -> Signed -> Submitted -> FinalizedSuccess | FinalizedFailure | ExpiredBeforeLand` (never converting `FinalizedFailure` into expiry) and exact finality join across startup receipt, provider set, block request binding, landed slot, signature, and outcome.
- `tls_ratelimit.rs` (H4): TLS proxy configuration validation (mode `0600` key, TLS 1.2/1.3 minimum, body/timeout bounds, trusted-proxy-only `X-Forwarded-For` resolution) and persistent fixed-window per-IP plus global rate limiting with fail-closed table saturation.
- `note_store_v2.rs` (H5): XChaCha20-Poly1305 encrypted CLI note store (`ASN2` v2) for width-24 canonical `M31^10` note openings and Option B3 pair-leaf slot indexing, binding pool, master, lane, leaf index, slot index, access class, and commitment in AAD, with `ZeroizeOnDrop` wrappers, key rotation, and mode `0600` atomic writes.
