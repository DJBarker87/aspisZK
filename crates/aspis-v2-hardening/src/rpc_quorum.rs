//! H1: Two-provider JSON-RPC quorum and HTTPS endpoint composition for Aspis V2.
//!
//! Modelled on V1 `relayer_rpc_quorum.rs`, `relayer_https_rpc.rs`,
//! `relayer_rpc_composition.rs`, and `relayer_rpc_request_id.rs`.

use serde_json::Value;
use sha2::{Digest as _, Sha256};

pub const PROVIDER_SET_DOMAIN_V2: &[u8] = b"aspis:v2:provider-set:sha256:v1";
pub const RPC_REQUEST_BINDING_DOMAIN_V2: &[u8] =
    b"aspis:v2:relayer-rpc-two-provider-request:sha256:v1";
pub const MAX_RPC_RESPONSE_BYTES_V2: usize = 4 * 1024 * 1024;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum RelayerRpcEndpointV2 {
    FinalizedLatestBlockhash = 1,
    FinalizedAddressLookupTables = 2,
    ExactSimulation = 3,
    FinalizedFeeForMessage = 4,
    ExactSendTransaction = 5,
    SignatureStatuses = 6,
    FinalizedBlockHeight = 7,
    GetBlock = 8,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RpcQuorumErrorV2 {
    InsecureScheme,
    UserInfoForbidden,
    QueryOrFragmentForbidden,
    InvalidHost,
    InvalidPort,
    NonCanonicalProviderIds,
    ProviderSetDigestMismatch,
    RequestIdOverflow,
    WrongProviderOrder { provider_index: u8 },
    WrongRequestBytes { provider_index: u8 },
    ResponseTooLarge { provider_index: u8 },
    InvalidJson { provider_index: u8 },
    JsonRpcVersionMismatch { provider_index: u8 },
    JsonRpcIdMismatch { provider_index: u8 },
    RpcError { provider_index: u8 },
    MissingResult { provider_index: u8 },
    MissingContextSlot { provider_index: u8 },
    ResponseBelowCheckpoint { provider_index: u8 },
    ProviderDisagreement,
}

/// Validated RPC endpoint URL enforcing HTTPS (loopback HTTP allowed only when
/// `allow_loopback_http` is explicitly set for local validator testing).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidatedRpcUrlV2 {
    url: String,
    is_loopback_http: bool,
}

impl ValidatedRpcUrlV2 {
    pub fn parse(raw: &str, allow_loopback_http: bool) -> Result<Self, RpcQuorumErrorV2> {
        let trimmed = raw.trim();
        let (rest, is_loopback_http) = if let Some(r) = trimmed.strip_prefix("https://") {
            (r, false)
        } else if let Some(r) = trimmed.strip_prefix("http://") {
            if !allow_loopback_http {
                return Err(RpcQuorumErrorV2::InsecureScheme);
            }
            (r, true)
        } else {
            return Err(RpcQuorumErrorV2::InsecureScheme);
        };
        if rest.contains('?') || rest.contains('#') {
            return Err(RpcQuorumErrorV2::QueryOrFragmentForbidden);
        }
        let authority = rest.split('/').next().unwrap_or("");
        if authority.is_empty() {
            return Err(RpcQuorumErrorV2::InvalidHost);
        }
        if authority.contains('@') {
            return Err(RpcQuorumErrorV2::UserInfoForbidden);
        }
        let (host, port_opt) = if let Some(after_open) = authority.strip_prefix('[') {
            let close = after_open
                .find(']')
                .ok_or(RpcQuorumErrorV2::InvalidHost)?;
            let h = &after_open[..close];
            let tail = &after_open[close + 1..];
            if tail.is_empty() {
                (h, None)
            } else if let Some(p) = tail.strip_prefix(':') {
                (h, Some(p))
            } else {
                return Err(RpcQuorumErrorV2::InvalidPort);
            }
        } else if let Some((h, p)) = authority.rsplit_once(':') {
            (h, Some(p))
        } else {
            (authority, None)
        };
        if host.is_empty() || host.contains(char::is_whitespace) {
            return Err(RpcQuorumErrorV2::InvalidHost);
        }
        if let Some(p) = port_opt {
            let parsed: u16 = p.parse().map_err(|_| RpcQuorumErrorV2::InvalidPort)?;
            if parsed == 0 {
                return Err(RpcQuorumErrorV2::InvalidPort);
            }
        }
        if is_loopback_http && !matches!(host, "127.0.0.1" | "localhost" | "::1") {
            return Err(RpcQuorumErrorV2::InsecureScheme);
        }
        Ok(Self {
            url: trimmed.to_owned(),
            is_loopback_http,
        })
    }

    pub fn as_str(&self) -> &str {
        &self.url
    }

    pub fn is_loopback_http(&self) -> bool {
        self.is_loopback_http
    }
}

/// Strictly monotonic JSON-RPC request ID generator.
#[derive(Clone, Debug)]
pub struct RequestIdSequenceV2 {
    next: u64,
}

impl RequestIdSequenceV2 {
    pub fn new(start: u64) -> Self {
        Self { next: start }
    }

    pub fn next_id(&mut self) -> Result<u64, RpcQuorumErrorV2> {
        let id = self.next;
        self.next = self
            .next
            .checked_add(1)
            .ok_or(RpcQuorumErrorV2::RequestIdOverflow)?;
        Ok(id)
    }
}

pub fn provider_set_digest_v2(provider_ids: &[[u8; 32]; 2]) -> Result<[u8; 32], RpcQuorumErrorV2> {
    if provider_ids[0] >= provider_ids[1] {
        return Err(RpcQuorumErrorV2::NonCanonicalProviderIds);
    }
    let mut h = Sha256::new();
    h.update(PROVIDER_SET_DOMAIN_V2);
    h.update(provider_ids[0]);
    h.update(provider_ids[1]);
    Ok(h.finalize().into())
}

pub fn request_binding_digest_v2(
    endpoint: RelayerRpcEndpointV2,
    startup_receipt_digest: &[u8; 32],
    provider_set_digest: &[u8; 32],
    request_id: u64,
    min_context_slot: Option<u64>,
    request_json: &[u8],
) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(RPC_REQUEST_BINDING_DOMAIN_V2);
    h.update([endpoint as u8]);
    h.update(startup_receipt_digest);
    h.update(provider_set_digest);
    h.update(request_id.to_le_bytes());
    match min_context_slot {
        Some(s) => {
            h.update([1u8]);
            h.update(s.to_le_bytes());
        }
        None => h.update([0u8]),
    }
    h.update((request_json.len() as u64).to_le_bytes());
    h.update(request_json);
    h.finalize().into()
}

#[derive(Clone, Copy, Debug)]
pub struct ProviderRpcExchangeV2<'a> {
    pub provider_id: [u8; 32],
    pub request_json: &'a [u8],
    pub response_json: &'a [u8],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RpcAgreementV2 {
    pub endpoint: RelayerRpcEndpointV2,
    pub provider_ids: [[u8; 32]; 2],
    pub provider_set_digest: [u8; 32],
    pub startup_receipt_digest: [u8; 32],
    pub request_id: u64,
    pub context_slot: Option<u64>,
    pub request_binding_sha256: [u8; 32],
    pub agreed_value_json: String,
}

pub struct TwoProviderRpcQuorumV2 {
    provider_ids: [[u8; 32]; 2],
    provider_set_digest: [u8; 32],
    startup_receipt_digest: [u8; 32],
    startup_checkpoint_slot: u64,
}

impl TwoProviderRpcQuorumV2 {
    pub fn new(
        provider_ids: [[u8; 32]; 2],
        expected_provider_set_digest: [u8; 32],
        startup_receipt_digest: [u8; 32],
        startup_checkpoint_slot: u64,
    ) -> Result<Self, RpcQuorumErrorV2> {
        let computed = provider_set_digest_v2(&provider_ids)?;
        if computed != expected_provider_set_digest {
            return Err(RpcQuorumErrorV2::ProviderSetDigestMismatch);
        }
        Ok(Self {
            provider_ids,
            provider_set_digest: computed,
            startup_receipt_digest,
            startup_checkpoint_slot,
        })
    }

    pub fn agree(
        &self,
        endpoint: RelayerRpcEndpointV2,
        request_id: u64,
        min_context_slot: Option<u64>,
        expected_request_json: &[u8],
        require_context_slot: bool,
        exchanges: [ProviderRpcExchangeV2<'_>; 2],
    ) -> Result<RpcAgreementV2, RpcQuorumErrorV2> {
        let mut decoded_vals: Vec<(Value, Option<u64>)> = Vec::with_capacity(2);
        for (i, ex) in exchanges.iter().enumerate() {
            let idx = i as u8;
            if ex.provider_id != self.provider_ids[i] {
                return Err(RpcQuorumErrorV2::WrongProviderOrder {
                    provider_index: idx,
                });
            }
            if ex.request_json != expected_request_json {
                return Err(RpcQuorumErrorV2::WrongRequestBytes {
                    provider_index: idx,
                });
            }
            if ex.response_json.len() > MAX_RPC_RESPONSE_BYTES_V2 {
                return Err(RpcQuorumErrorV2::ResponseTooLarge {
                    provider_index: idx,
                });
            }
            let val: Value = serde_json::from_slice(ex.response_json).map_err(|_| {
                RpcQuorumErrorV2::InvalidJson {
                    provider_index: idx,
                }
            })?;
            let obj = val.as_object().ok_or(RpcQuorumErrorV2::InvalidJson {
                provider_index: idx,
            })?;
            if obj.get("jsonrpc").and_then(Value::as_str) != Some("2.0") {
                return Err(RpcQuorumErrorV2::JsonRpcVersionMismatch {
                    provider_index: idx,
                });
            }
            if obj.get("id").and_then(Value::as_u64) != Some(request_id) {
                return Err(RpcQuorumErrorV2::JsonRpcIdMismatch {
                    provider_index: idx,
                });
            }
            if obj.get("error").is_some_and(|e| !e.is_null()) {
                return Err(RpcQuorumErrorV2::RpcError {
                    provider_index: idx,
                });
            }
            let result = obj
                .get("result")
                .ok_or(RpcQuorumErrorV2::MissingResult {
                    provider_index: idx,
                })?
                .clone();
            let slot_opt = result
                .get("context")
                .and_then(|c| c.get("slot"))
                .and_then(Value::as_u64);
            if require_context_slot {
                let slot = slot_opt.ok_or(RpcQuorumErrorV2::MissingContextSlot {
                    provider_index: idx,
                })?;
                if slot < self.startup_checkpoint_slot {
                    return Err(RpcQuorumErrorV2::ResponseBelowCheckpoint {
                        provider_index: idx,
                    });
                }
            }
            decoded_vals.push((result, slot_opt));
        }

        if decoded_vals[0].0 != decoded_vals[1].0 || decoded_vals[0].1 != decoded_vals[1].1 {
            return Err(RpcQuorumErrorV2::ProviderDisagreement);
        }
        let binding = request_binding_digest_v2(
            endpoint,
            &self.startup_receipt_digest,
            &self.provider_set_digest,
            request_id,
            min_context_slot,
            expected_request_json,
        );
        let agreed_value_json = serde_json::to_string(&decoded_vals[0].0)
            .map_err(|_| RpcQuorumErrorV2::ProviderDisagreement)?;
        Ok(RpcAgreementV2 {
            endpoint,
            provider_ids: self.provider_ids,
            provider_set_digest: self.provider_set_digest,
            startup_receipt_digest: self.startup_receipt_digest,
            request_id,
            context_slot: decoded_vals[0].1,
            request_binding_sha256: binding,
            agreed_value_json,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_quorum() -> TwoProviderRpcQuorumV2 {
        let ids = [[1u8; 32], [2u8; 32]];
        let psd = provider_set_digest_v2(&ids).unwrap();
        TwoProviderRpcQuorumV2::new(ids, psd, [9u8; 32], 100).unwrap()
    }

    #[test]
    fn url_policy_enforces_https_and_rejects_smuggling() {
        assert!(ValidatedRpcUrlV2::parse("https://rpc.example.invalid:8899", false).is_ok());
        assert!(ValidatedRpcUrlV2::parse("http://rpc.example.invalid", false).is_err());
        assert!(ValidatedRpcUrlV2::parse("http://rpc.example.invalid", true).is_err());
        assert!(ValidatedRpcUrlV2::parse("http://127.0.0.1:8899", false).is_err());
        assert!(ValidatedRpcUrlV2::parse("http://127.0.0.1:8899", true)
            .unwrap()
            .is_loopback_http());
        assert!(ValidatedRpcUrlV2::parse("https://user:pw@rpc.example.invalid", false).is_err());
        assert!(ValidatedRpcUrlV2::parse("https://rpc.example.invalid?k=v", false).is_err());
        assert!(ValidatedRpcUrlV2::parse("https://rpc.example.invalid:0", false).is_err());
    }

    #[test]
    fn quorum_accepts_exact_agreement_and_rejects_divergence() {
        let q = mk_quorum();
        let req = br#"{"jsonrpc":"2.0","id":7,"method":"getLatestBlockhash","params":[{"commitment":"finalized"}]}"#;
        let ok_resp = br#"{"jsonrpc":"2.0","id":7,"result":{"context":{"slot":105},"value":{"blockhash":"abc"}}}"#;
        let bad_resp = br#"{"jsonrpc":"2.0","id":7,"result":{"context":{"slot":105},"value":{"blockhash":"xyz"}}}"#;
        let stale_resp = br#"{"jsonrpc":"2.0","id":7,"result":{"context":{"slot":99},"value":{"blockhash":"abc"}}}"#;

        let agreed = q
            .agree(
                RelayerRpcEndpointV2::FinalizedLatestBlockhash,
                7,
                Some(100),
                req,
                true,
                [
                    ProviderRpcExchangeV2 {
                        provider_id: [1u8; 32],
                        request_json: req,
                        response_json: ok_resp,
                    },
                    ProviderRpcExchangeV2 {
                        provider_id: [2u8; 32],
                        request_json: req,
                        response_json: ok_resp,
                    },
                ],
            )
            .unwrap();
        assert_eq!(agreed.context_slot, Some(105));

        assert_eq!(
            q.agree(
                RelayerRpcEndpointV2::FinalizedLatestBlockhash,
                7,
                Some(100),
                req,
                true,
                [
                    ProviderRpcExchangeV2 {
                        provider_id: [1u8; 32],
                        request_json: req,
                        response_json: ok_resp,
                    },
                    ProviderRpcExchangeV2 {
                        provider_id: [2u8; 32],
                        request_json: req,
                        response_json: bad_resp,
                    },
                ],
            )
            .unwrap_err(),
            RpcQuorumErrorV2::ProviderDisagreement
        );

        assert_eq!(
            q.agree(
                RelayerRpcEndpointV2::FinalizedLatestBlockhash,
                7,
                Some(100),
                req,
                true,
                [
                    ProviderRpcExchangeV2 {
                        provider_id: [1u8; 32],
                        request_json: req,
                        response_json: stale_resp,
                    },
                    ProviderRpcExchangeV2 {
                        provider_id: [2u8; 32],
                        request_json: req,
                        response_json: stale_resp,
                    },
                ],
            )
            .unwrap_err(),
            RpcQuorumErrorV2::ResponseBelowCheckpoint { provider_index: 0 }
        );

        // Wrong provider order
        assert_eq!(
            q.agree(
                RelayerRpcEndpointV2::FinalizedLatestBlockhash,
                7,
                Some(100),
                req,
                true,
                [
                    ProviderRpcExchangeV2 {
                        provider_id: [2u8; 32],
                        request_json: req,
                        response_json: ok_resp,
                    },
                    ProviderRpcExchangeV2 {
                        provider_id: [1u8; 32],
                        request_json: req,
                        response_json: ok_resp,
                    },
                ],
            )
            .unwrap_err(),
            RpcQuorumErrorV2::WrongProviderOrder { provider_index: 0 }
        );

        // Modified request bytes
        assert_eq!(
            q.agree(
                RelayerRpcEndpointV2::FinalizedLatestBlockhash,
                7,
                Some(100),
                req,
                true,
                [
                    ProviderRpcExchangeV2 {
                        provider_id: [1u8; 32],
                        request_json: req,
                        response_json: ok_resp,
                    },
                    ProviderRpcExchangeV2 {
                        provider_id: [2u8; 32],
                        request_json: b"{}",
                        response_json: ok_resp,
                    },
                ],
            )
            .unwrap_err(),
            RpcQuorumErrorV2::WrongRequestBytes { provider_index: 1 }
        );

        // Non-canonical provider IDs
        assert_eq!(
            provider_set_digest_v2(&[[2u8; 32], [1u8; 32]]).unwrap_err(),
            RpcQuorumErrorV2::NonCanonicalProviderIds
        );
    }

    #[test]
    fn request_id_sequence_is_monotonic_and_checked() {
        let mut seq = RequestIdSequenceV2::new(u64::MAX - 1);
        assert_eq!(seq.next_id().unwrap(), u64::MAX - 1);
        assert_eq!(seq.next_id().unwrap_err(), RpcQuorumErrorV2::RequestIdOverflow);
    }
}
