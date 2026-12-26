#!/usr/bin/env python3
"""Reproducible overlay: integrate docs/v2-128/hardening (H1-H5) into v2-wallet-service.

Wires `aspis-v2-hardening` into `v2-wallet-service/Cargo.toml`, `src/lib.rs`,
`src/bin/relayer_v2.rs`, and `src/bin/cosigner_v2.rs` without editing the
V2-PIN-5R pinned tree in place. Apply ONLY to a fresh copy of the repository
when cutting a future pin.
"""
import argparse
from pathlib import Path

LIB_RS_ADDITION = """
// ============================================================================
// H1-H5 hardening integration (docs/v2-128/hardening)
// ============================================================================

pub use aspis_v2_hardening as hardening;

/// Validate an RPC endpoint with H1 rules (HTTPS required unless
/// `allow_loopback_http` is explicitly enabled for local validator tests).
/// Never includes the URL in the returned error message.
pub fn validate_service_rpc_url(
    raw: &str,
    allow_loopback_http: bool,
) -> Result<hardening::rpc_quorum::ValidatedRpcUrlV2, String> {
    hardening::rpc_quorum::ValidatedRpcUrlV2::parse(raw, allow_loopback_http)
        .map_err(|e| format!("rpc endpoint rejected: {e:?}"))
}

/// Call JSON-RPC after enforcing H1 endpoint scheme/host/query/userinfo policy.
pub fn rpc_call_validated(
    endpoint: &hardening::rpc_quorum::ValidatedRpcUrlV2,
    method: &str,
    params: Value,
) -> Result<Value, String> {
    rpc_call(endpoint.as_str(), method, params)
}

/// Validate an optional H2 private Unix-domain signer socket path (`0600`, no symlinks).
#[cfg(unix)]
pub fn validate_service_signer_socket(path: &Path) -> Result<(), String> {
    hardening::unix_signer::validate_private_socket_v2(path)
        .map_err(|e| format!("unix signer socket rejected: {e:?}"))
}

#[cfg(test)]
mod hardening_integration_tests {
    use super::*;
    use hardening::execution_journal::{ExecutionJournalV2, ExecutionPhaseV2};
    use hardening::note_store_v2::{
        open_note_v2, seal_note_v2, NoteAccessV2, NoteOpeningV2, NotePositionV2, NoteStoreCipherV2,
    };
    use hardening::rpc_quorum::{
        provider_set_digest_v2, request_binding_digest_v2, RelayerRpcEndpointV2, RequestIdSequenceV2,
    };
    use hardening::tls_ratelimit::{PerIpRateLimiterV2, RateLimitDenyV2};
    use std::net::IpAddr;

    #[test]
    fn h1_validates_https_and_rejects_plain_remote_http() {
        assert!(validate_service_rpc_url("https://rpc.example.invalid", false).is_ok());
        assert!(validate_service_rpc_url("http://rpc.example.invalid", true).is_err());
        assert!(validate_service_rpc_url("http://127.0.0.1:8899", false).is_err());
        assert!(validate_service_rpc_url("http://127.0.0.1:8899", true).is_ok());
        let pset = provider_set_digest_v2(&[[1u8; 32], [2u8; 32]]).unwrap();
        let mut seq = RequestIdSequenceV2::new(1);
        let id = seq.next_id().unwrap();
        assert_eq!(id, 1);
        let _ = request_binding_digest_v2(
            RelayerRpcEndpointV2::GetBlock,
            &[3u8; 32],
            &pset,
            id,
            Some(10),
            b"{}",
        );
    }

    #[test]
    fn h3_journal_blocks_finalized_failure_to_expiry() {
        let mut j = ExecutionJournalV2::empty();
        let nf = "00".repeat(40);
        j.append(nf.clone(), None, ExecutionPhaseV2::Simulated, [1u8; 32]).unwrap();
        j.append(nf.clone(), None, ExecutionPhaseV2::Signed, [2u8; 32]).unwrap();
        j.append(nf.clone(), Some("sig1".into()), ExecutionPhaseV2::Submitted, [3u8; 32]).unwrap();
        j.append(nf.clone(), Some("sig1".into()), ExecutionPhaseV2::FinalizedFailure, [4u8; 32]).unwrap();
        assert!(j.append(nf, Some("sig1".into()), ExecutionPhaseV2::ExpiredBeforeLand, [5u8; 32]).is_err());
    }

    #[test]
    fn h4_per_ip_limiter_enforces_quota() {
        let mut lim = PerIpRateLimiterV2::new(60, 1, 10, 16);
        let ip: IpAddr = "127.0.0.1".parse().unwrap();
        assert!(lim.check_and_record(ip, 1000).is_ok());
        assert_eq!(lim.check_and_record(ip, 1001), Err(RateLimitDenyV2::PerIpLimitExceeded));
    }

    #[test]
    fn h5_note_store_roundtrip_under_service_reexport() {
        let cipher = NoteStoreCipherV2::from_key_bytes([0x42; 32]).unwrap();
        let pos = NotePositionV2 {
            pool: [1u8; 32],
            master: [2u8; 32],
            lane_id: 0,
            leaf_index: 3,
            slot_index: 1,
            commitment: [0u8; 40],
        };
        let opening = NoteOpeningV2 {
            owner_key: [0u8; 40],
            salt: [0u8; 40],
            value: 77,
            asset_id: 0,
            second_occupied: true,
            nullifier_key: [0u8; 40],
        };
        let sealed = seal_note_v2(&cipher, &pos, NoteAccessV2::Spendable, &opening).unwrap();
        let opened = open_note_v2(&cipher, &pos, NoteAccessV2::Spendable, &sealed).unwrap();
        assert_eq!(opened.value, 77);
    }
}
"""


def apply(repo: Path, check_only: bool = False) -> None:
    svc_toml = repo / "v2-wallet-service/Cargo.toml"
    lib_rs = repo / "v2-wallet-service/src/lib.rs"
    rel_rs = repo / "v2-wallet-service/src/bin/relayer_v2.rs"
    cos_rs = repo / "v2-wallet-service/src/bin/cosigner_v2.rs"

    toml_src = svc_toml.read_text()
    dep_anchor = 'aspis-wallet = { path = "../crates/aspis-wallet" }\n'
    if dep_anchor not in toml_src:
        raise SystemExit("v2-wallet-service/Cargo.toml anchor not found")
    toml_upd = toml_src.replace(
        dep_anchor,
        dep_anchor + 'aspis-v2-hardening = { path = "../docs/v2-128/hardening" }\n',
        1,
    )

    lib_src = lib_rs.read_text()
    if "pub use aspis_v2_hardening as hardening;" in lib_src:
        raise SystemExit("hardening already integrated in v2-wallet-service/src/lib.rs")
    lib_upd = lib_src.rstrip() + "\n" + LIB_RS_ADDITION

    rel_src = rel_rs.read_text()
    rel_anchor = '        rpc_url: v["rpc_url"].as_str().unwrap().to_string(),'
    if rel_anchor not in rel_src:
        raise SystemExit("relayer_v2.rs rpc_url anchor not found")
    rel_repl = (
        '        rpc_url: v2_wallet_service::validate_service_rpc_url(\n'
        '            v["rpc_url"].as_str().unwrap(),\n'
        '            v.get("allow_loopback_http").and_then(Value::as_bool).unwrap_or(false),\n'
        '        ).expect("validate relayer rpc_url").as_str().to_string(),'
    )
    rel_upd = rel_src.replace(rel_anchor, rel_repl, 1)

    cos_src = cos_rs.read_text()
    cos_anchor = '        rpc_url: v["rpc_url"].as_str().expect("rpc_url required").to_string(),'
    if cos_anchor not in cos_src:
        raise SystemExit("cosigner_v2.rs rpc_url anchor not found")
    cos_repl = (
        '        rpc_url: v2_wallet_service::validate_service_rpc_url(\n'
        '            v["rpc_url"].as_str().expect("rpc_url required"),\n'
        '            v.get("allow_loopback_http").and_then(Value::as_bool).unwrap_or(false),\n'
        '        ).expect("validate cosigner rpc_url").as_str().to_string(),'
    )
    cos_upd = cos_src.replace(cos_anchor, cos_repl, 1)

    if check_only:
        print("check ok: all anchors matched for H1-H5 hardening integration overlay")
        return

    svc_toml.write_text(toml_upd)
    lib_rs.write_text(lib_upd)
    rel_rs.write_text(rel_upd)
    cos_rs.write_text(cos_upd)
    print("applied H1-H5 hardening integration overlay to v2-wallet-service")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("repo", type=Path)
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    apply(args.repo, check_only=args.check)


if __name__ == "__main__":
    main()
