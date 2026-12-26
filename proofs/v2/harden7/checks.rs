//! Boundary tests for the public service configuration, HTTP framing and quorum routing.
use crate::hardened::{self, testkit::{Handler, MockCluster}, QuorumRpc, ServiceGuards};
use crate::{read_http_request_ex, rpc_call};
use serde_json::{json, Value};
use std::{io::Cursor, sync::Arc, time::Duration};

fn settings() -> Value {
    json!({"rpc_urls":["https://a.invalid", "https://b.invalid"]})
}

#[test]
fn reject_ambiguous_provider_configuration() {
    for threshold in [json!(null), json!("2"), json!(0), json!(3)] {
        let mut cfg = settings();
        cfg["rpc_threshold"] = threshold;
        assert!(hardened::parse_quorum_settings(&cfg).is_err());
    }
    for alias in ["https://A.invalid./path", "https://a.invalid:443"] {
        let mut cfg = settings();
        cfg["rpc_urls"][1] = json!(alias);
        assert!(hardened::parse_quorum_settings(&cfg).is_err());
    }
    let urls: Vec<_> = (0..17).map(|n| format!("https://p{n}.invalid")).collect();
    assert!(hardened::parse_quorum_settings(&json!({"rpc_urls": urls})).is_err());
}

fn register(a: Value, b: Value) -> (String, Arc<MockCluster>) {
    let handler = |v: Value| -> Handler {
        Box::new(move |m, _| Ok(match m {
            "getGenesisHash" => json!("G"),
            "getSlot" => json!(20),
            _ => v.clone(),
        }))
    };
    let cluster = Arc::new(MockCluster::new(vec![
        ("https://a.invalid".into(), handler(a)),
        ("https://b.invalid".into(), handler(b)),
    ]));
    let q = QuorumRpc::new(&hardened::parse_quorum_settings(&settings()).unwrap(), cluster.clone())
        .with_retry(1, Duration::ZERO);
    q.startup().unwrap();
    (hardened::register_quorum(Arc::new(q)), cluster)
}

#[test]
fn require_two_reads_for_each_method_and_refuse_unregistered_endpoints() {
    let ctx = |value: Value| json!({"context":{"slot":25},"value":value});
    for (m, a, b) in [
        ("getAccountInfo", ctx(Value::Null), ctx(json!({"lamports":1}))),
        ("getMultipleAccounts", ctx(json!([null])), ctx(json!([{}]))),
        ("getBalance", ctx(json!(0)), ctx(json!(1))),
        ("getMinimumBalanceForRentExemption", json!(1), json!(2)),
        ("getLatestBlockhash", ctx(json!({"blockhash":"A","lastValidBlockHeight":100})),
            ctx(json!({"blockhash":"B","lastValidBlockHeight":100}))),
        ("getSignatureStatuses", ctx(json!([null])), ctx(json!([{"slot":22,"err":null}]))),
        ("getTransaction", Value::Null,
            json!({"slot":22,"meta":{"err":null},"transaction":{"signatures":["S"]}})),
        ("simulateTransaction", ctx(json!({"err":null})), ctx(json!({"err":"rejected"}))),
        ("getBlockHeight", json!(20), json!(30)),
    ] {
        let (ep, c) = register(a, b);
        assert!(rpc_call(&ep, m, json!([])).unwrap_err().contains("disagreement"), "{m}");
        assert_eq!(c.calls(m), 2);
        assert_eq!(c.calls("getGenesisHash"), 2);
        assert_eq!(c.calls("getSlot"), 2);
        assert_eq!(c.calls("sendTransaction"), 0);
        let (ep, _) = register(json!({}), json!({}));
        assert!(rpc_call(&ep, m, json!([])).is_err(), "{m}");
    }
    for ep in ["aspis-quorum://missing", "http://127.0.0.1:1"] {
        assert_eq!(rpc_call(ep, "getBalance", json!([])).unwrap_err(), "unregistered RPC quorum");
    }
}

#[test]
fn use_lower_agreed_context_and_reject_stale_or_incomplete_replies() {
    let reply = |slot| json!({"context":{"slot":slot},"value":null});
    let (ep, _) = register(reply(30), reply(25));
    assert_eq!(rpc_call(&ep, "getAccountInfo", json!([])).unwrap()["context"]["slot"], 25);
    for bad in [reply(19), json!({"value":null}), json!({"context":{"slot":25}})] {
        let (ep, _) = register(reply(25), bad);
        assert!(rpc_call(&ep, "getAccountInfo", json!([])).is_err());
    }
    let (ep, _) = register(json!(99), json!(101));
    let q = hardened::quorum_for_endpoint(&ep).unwrap();
    assert!(!q.height_exceeds(100).unwrap());
    assert!(q.height_exceeds(98).unwrap());
}

#[test]
fn reject_invalid_length_or_truncated_body() {
    for fields in ["Content-Length: 3", "Content-Length: 1\r\nContent-Length: 2",
                   "Content-Length: -1", "Transfer-Encoding: chunked", "Content-Length: 20"] {
        let data = format!("POST / HTTP/1.1\r\n{fields}\r\n\r\nab").into_bytes();
        assert!(read_http_request_ex(&mut Cursor::new(data), 10).is_none());
    }
    let mut data = Cursor::new(b"POST / HTTP/1.1\r\nContent-Length: 2\r\n\r\nab".to_vec());
    assert_eq!(read_http_request_ex(&mut data, 2).unwrap().body, b"ab");
}

#[test]
fn reject_invalid_rate_policy_and_fail_closed_on_persistence_error() {
    let dir = std::env::temp_dir().join(format!("rate-check-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let file = dir.join("empty");
    std::os::unix::fs::OpenOptionsExt::mode(std::fs::File::options().write(true).create_new(true), 0o600)
        .open(&file).unwrap();
    let mut cfg = json!({"tls_terminator":{"cert_path":file,"key_path":file,"min_tls_version":"1.3",
        "max_body_bytes":10,"request_timeout_secs":1,"trusted_proxy_peers":[]}});
    let guards = |c: &Value| ServiceGuards::from_config(c, "127.0.0.1:0", &dir, "test");
    let g = guards(&cfg).unwrap();
    let peer = "127.0.0.1".parse().unwrap();
    g.check(peer, None, true, 100).unwrap();
    for bad in [json!({"per_ip_post":21}), json!({"unknown":2}), json!({"per_ip_get":0}),
                json!({"global_post":4294967296u64}), json!([])] {
        cfg["rate_limit"] = bad;
        assert!(guards(&cfg).is_err());
    }
    std::fs::create_dir(dir.join("ratelimit-test-post.tmp")).unwrap();
    assert!(g.check(peer, None, true, 100).is_err());
    std::fs::remove_dir_all(dir).unwrap();
}
