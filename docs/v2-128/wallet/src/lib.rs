//! Aspis V2 browser wallet crate (width-24 notes, 65,372-byte Circle STARK proofs,
//! V2-PIN-2 Pool `AS2I`/`AS2D`/`AS2C`/`ASQ2`, deterministic B1 nullifier markers,
//! X-Wing post-quantum envelopes, and Faerie Gold duplicate-nullifier deduplication).
//!
//! Compiled natively for unit tests (`rlib`) and to `wasm32-unknown-unknown` with
//! `+simd128,+bulk-memory` (`cdylib`) for the browser Web Worker.

pub mod balance_summary_v2;
pub mod envelope_v2;
pub mod local_payment_v2;
pub mod note_format_v2;
pub mod pq_address_v2;
pub mod received_v2;

#[cfg(target_arch = "wasm32")]
mod balance_v2;
#[cfg(target_arch = "wasm32")]
mod browser_flow_v2;
#[cfg(target_arch = "wasm32")]
mod browser_payment_v2;
#[cfg(target_arch = "wasm32")]
mod rpc_bridge;
