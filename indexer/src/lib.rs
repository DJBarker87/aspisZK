//! Standalone finalised indexer for Aspis V2 (`V2-PIN-5R`).
//!
//! Modelled on V1's `crates/aspis-pool-wallet-v1/src/finalized_indexer.rs` and
//! `scan_state.rs`, adapted to the width-24 Pool (`ASM8` v4 master, `ASPF24L1`
//! v3 lanes, `ASPF24C3` checkpoints, `ASP2` root pages, `ASNF24V1` markers,
//! `AS2D` v2 Pool-derived deposit salts, Option B3 pair-leaf compression with
//! explicit second-slot occupancy bit in lane 22, and `ASC8` v2 delivery
//! carriers).
//!
//! Kept standalone under `docs/v2-128/indexer/` so every file pinned by
//! `docs/v2-128/pin6/pin6-sources.sha256` remains byte-identical.

pub mod decoder;
pub mod rpc;
pub mod state;
pub mod types;
