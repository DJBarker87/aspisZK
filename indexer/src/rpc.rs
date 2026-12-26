//! Finalised-only JSON-RPC client for the Aspis V2 standalone indexer.
//!
//! Every RPC method hardcodes `"commitment": "finalized"`. Error messages
//! never include the endpoint URL or any query string / credential.

use crate::types::IndexerError;
use serde_json::{json, Value};
use std::io::Write;
use std::process::{Command, Stdio};

pub struct FinalizedRpcClientV2 {
    endpoint: String,
    allow_loopback_http: bool,
}

impl FinalizedRpcClientV2 {
    pub fn new(endpoint: String, allow_loopback_http: bool) -> Result<Self, IndexerError> {
        let trimmed = endpoint.trim();
        let (rest, is_http) = if let Some(r) = trimmed.strip_prefix("https://") {
            (r, false)
        } else if let Some(r) = trimmed.strip_prefix("http://") {
            if !allow_loopback_http {
                return Err(IndexerError::Rpc(
                    "plain http rejected without allow_loopback_http".into(),
                ));
            }
            (r, true)
        } else {
            return Err(IndexerError::Rpc("unsupported RPC scheme".into()));
        };
        if rest.contains('?') || rest.contains('#') {
            return Err(IndexerError::Rpc("RPC URL query/fragment forbidden".into()));
        }
        let authority = rest.split('/').next().unwrap_or("");
        if authority.contains('@') {
            return Err(IndexerError::Rpc("RPC URL userinfo forbidden".into()));
        }
        let host = if let Some(after) = authority.strip_prefix('[') {
            after.split(']').next().unwrap_or("")
        } else {
            authority.split(':').next().unwrap_or("")
        };
        if is_http && !matches!(host, "127.0.0.1" | "localhost" | "::1") {
            return Err(IndexerError::Rpc(
                "non-loopback http RPC endpoint rejected".into(),
            ));
        }
        Ok(Self {
            endpoint: trimmed.to_owned(),
            allow_loopback_http,
        })
    }

    pub fn allow_loopback_http(&self) -> bool {
        self.allow_loopback_http
    }

    fn call_raw(&self, method: &str, params: Value) -> Result<Value, IndexerError> {
        let body =
            json!({ "jsonrpc": "2.0", "id": 1, "method": method, "params": params }).to_string();
        let mut child = Command::new("curl")
            .args([
                "-sS",
                "--max-time",
                "45",
                "-H",
                "Content-Type: application/json",
                "--data-binary",
                "@-",
                &self.endpoint,
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| IndexerError::Rpc(format!("spawn curl for {method}: {e}")))?;
        if let Some(stdin) = child.stdin.as_mut() {
            stdin
                .write_all(body.as_bytes())
                .map_err(|e| IndexerError::Rpc(format!("write curl stdin: {e}")))?;
        }
        let out = child
            .wait_with_output()
            .map_err(|e| IndexerError::Rpc(format!("wait curl for {method}: {e}")))?;
        if !out.status.success() {
            // Never echo stderr verbatim because curl stderr can include the URL.
            return Err(IndexerError::Rpc(format!(
                "RPC transport failure for {method} (exit {:?})",
                out.status.code()
            )));
        }
        let v: Value = serde_json::from_slice(&out.stdout)
            .map_err(|e| IndexerError::Rpc(format!("RPC JSON decode for {method}: {e}")))?;
        if !v["error"].is_null() {
            return Err(IndexerError::Rpc(format!("RPC error for {method}: {}", v["error"])));
        }
        Ok(v["result"].clone())
    }

    pub fn get_finalized_slot(&self) -> Result<u64, IndexerError> {
        self.call_raw("getSlot", json!([{ "commitment": "finalized" }]))?
            .as_u64()
            .ok_or_else(|| IndexerError::Rpc("getSlot non-u64".into()))
    }

    pub fn get_finalized_signatures_for_address(
        &self,
        address: &str,
        until: Option<&str>,
        before: Option<&str>,
        limit: usize,
    ) -> Result<Vec<Value>, IndexerError> {
        let mut opts = json!({
            "commitment": "finalized",
            "limit": limit.clamp(1, 1000),
        });
        if let Some(u) = until {
            opts["until"] = json!(u);
        }
        if let Some(b) = before {
            opts["before"] = json!(b);
        }
        self.call_raw("getSignaturesForAddress", json!([address, opts]))?
            .as_array()
            .cloned()
            .ok_or_else(|| IndexerError::Rpc("getSignaturesForAddress non-array".into()))
    }

    /// Fetch ALL finalized signatures since `until` (exclusive) in ascending
    /// ledger order `(slot, reverse page order)`.
    pub fn fetch_all_finalized_signatures(
        &self,
        address: &str,
        until: Option<&str>,
    ) -> Result<Vec<(String, u64)>, IndexerError> {
        let mut rows = Vec::new();
        let mut before: Option<String> = None;
        loop {
            let page =
                self.get_finalized_signatures_for_address(address, until, before.as_deref(), 1000)?;
            if page.is_empty() {
                break;
            }
            let done = page.len() < 1000;
            before = page
                .last()
                .and_then(|r| r["signature"].as_str())
                .map(str::to_owned);
            for r in page {
                let sig = r["signature"]
                    .as_str()
                    .ok_or_else(|| IndexerError::Rpc("missing signature in page".into()))?
                    .to_owned();
                let slot = r["slot"]
                    .as_u64()
                    .ok_or_else(|| IndexerError::Rpc("missing slot in page".into()))?;
                rows.push((sig, slot));
            }
            if done {
                break;
            }
        }
        // `getSignaturesForAddress` returns newest-first; reversing gives exact chronological order.
        rows.reverse();
        Ok(rows)
    }

    pub fn get_finalized_transaction(&self, signature: &str) -> Result<Value, IndexerError> {
        let tx = self.call_raw(
            "getTransaction",
            json!([
                signature,
                {
                    "encoding": "json",
                    "commitment": "finalized",
                    "maxSupportedTransactionVersion": 1
                }
            ]),
        )?;
        if tx.is_null() {
            return Err(IndexerError::MissingMeta(format!(
                "finalized tx missing: {signature}"
            )));
        }
        Ok(tx)
    }

    /// Fetch all finalized accounts owned by `program_id` with base64 encoding.
    pub fn get_finalized_program_accounts(&self, program_id: &str) -> Result<Vec<Value>, IndexerError> {
        self.call_raw(
            "getProgramAccounts",
            json!([
                program_id,
                {
                    "commitment": "finalized",
                    "encoding": "base64"
                }
            ]),
        )?
        .as_array()
        .cloned()
        .ok_or_else(|| IndexerError::Rpc("getProgramAccounts non-array".into()))
    }
}
