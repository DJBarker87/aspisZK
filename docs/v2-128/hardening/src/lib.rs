//! Aspis V2-PIN-5R hardening modules (`PARITY2.md` items H1 through H5),
//! modelled on the Aspis V1 implementations under `crates/aspis-pool-wallet-v1/src/`.
//!
//! Kept standalone under `docs/v2-128/hardening/` so `V2-PIN-5R` pinned crate
//! hashes under `docs/v2-128/pin6/pin6-sources.sha256` remain byte-identical.

pub mod execution_journal;
pub mod note_store_v2;
pub mod rpc_quorum;
pub mod tls_ratelimit;
#[cfg(unix)]
pub mod unix_signer;
