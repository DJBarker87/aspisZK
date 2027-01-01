//! Aspis V2 browser wallet crate (width-24 notes, 65,372-byte Circle STARK proofs,
//! V2-PIN-5 Pool `AS2I`/`AS2D` v2/`AS2C`/`ASQ2`, deterministic B1 nullifier markers,
//! Faerie Gold derived output and deposit salts, Option B3 pair-leaf occupancy bit
//! with unconditional canonical commitment acceptance, unbiased rejection-sampled
//! key derivation, X-Wing post-quantum envelopes, and Q6 A duplicate-nullifier deduplication).
//!
//! Compiled natively for unit tests (`rlib`) and to `wasm32-unknown-unknown` with
//! `+simd128,+bulk-memory` (`cdylib`) for the browser Web Worker.

pub mod balance_summary_v2;
pub mod deposit_limits_v2;
pub mod envelope_v2;
pub mod history_v2;
pub mod keys_v2;
pub mod local_payment_v2;
pub mod note_format_v2;
pub mod pq_address_v2;
pub mod received_v2;
pub mod scan_resolve_v2;
pub mod self_submit_v1;

#[cfg(target_arch = "wasm32")]
mod balance_v2;
#[cfg(target_arch = "wasm32")]
mod browser_flow_v2;
#[cfg(target_arch = "wasm32")]
mod browser_keys_v2;
#[cfg(target_arch = "wasm32")]
mod browser_payment_v2;
#[cfg(target_arch = "wasm32")]
mod rpc_bridge;
