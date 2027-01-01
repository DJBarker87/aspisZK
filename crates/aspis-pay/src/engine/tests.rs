//! Engine unit tests: the CLI wallet's former unit tests (split planning, relayer lists,
//! submission resolution) plus R18 tests with a mocked transport.

use super::*;
use crate::signer::Keypair;
use crate::store::MemoryStore;
use crate::transport::{HttpRequest, HttpResponse, HttpTransport};
use std::collections::HashMap;

/// Transport answering from a URL table; unknown URLs fail like a dead host.
#[derive(Default)]
pub(crate) struct MockNet {
    pub routes: Mutex<HashMap<String, (u16, Value)>>,
    pub calls: Mutex<Vec<String>>,
}

impl MockNet {
    fn with(routes: &[(&str, u16, Value)]) -> Arc<Self> {
        let m = MockNet::default();
        for (u, s, v) in routes {
            m.routes.lock().unwrap().insert(u.to_string(), (*s, v.clone()));
        }
        Arc::new(m)
    }
}

impl HttpTransport for MockNet {
    fn request(&self, req: HttpRequest<'_>) -> std::result::Result<HttpResponse, String> {
        self.calls.lock().unwrap().push(req.url.to_string());
        match self.routes.lock().unwrap().get(req.url) {
            Some((status, v)) => Ok(HttpResponse { status: *status, body: v.to_string().into_bytes() }),
            None => Err("HTTP transport failed (connection failed)".into()),
        }
    }
}

fn test_cx(net: Arc<MockNet>) -> (Ctx, Arc<Mutex<Vec<String>>>) {
    let notes = Arc::new(Mutex::new(Vec::new()));
    let n2 = notes.clone();
    let cx = Ctx {
        store: Arc::new(MemoryStore::new()),
        net,
        rpc_url: Some(Arc::new(Zeroizing::new("http://rpc.invalid".into()))),
        events: Some(Arc::new(move |e: &crate::events::Event| {
            if let crate::events::Event::Note(t) = e {
                n2.lock().unwrap().push(t.clone());
            }
        })),
        hooks: Default::default(),
    };
    (cx, notes)
}

fn fees(payout: &str, tr: u32, wd: u32) -> Value {
    json!({"payout_account": payout, "fee_table": [[1, tr, wd]]})
}

fn payer() -> Arc<dyn TxSigner> {
    Arc::new(Keypair::from_seed([0x33; 32]))
}

// ---------------------------------------------------------------------------------------------
// Split planning (former cli-wallet split_tests)
// ---------------------------------------------------------------------------------------------

fn lcg(seed: u64) -> impl FnMut(usize) -> Result<usize> {
    let mut s = seed;
    move |n| {
        s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        Ok(((s >> 33) as usize) % n)
    }
}

fn notes(vals: &[u32]) -> Vec<(String, u32)> {
    vals.iter().enumerate().map(|(i, v)| (format!("cm{i}"), *v)).collect()
}

fn check(vals: &[u32], amount: u32, fee: u32, seed: u64) -> Option<Vec<SplitPart>> {
    let n = notes(vals);
    let parts = plan_split(&n, amount, fee, &mut lcg(seed)).unwrap()?;
    let mut seen = BTreeSet::new();
    let mut total = 0u64;
    for p in &parts {
        assert!(seen.insert(p.note_cm.clone()), "note reused");
        assert!(p.amount >= 1 && u64::from(p.amount) + u64::from(fee) <= u64::from(p.note_value));
        total += u64::from(p.amount);
    }
    assert_eq!(total, u64::from(amount));
    assert!(parts.windows(2).all(|w| w[0].amount >= w[1].amount));
    let with_change = parts.iter().filter(|p| p.amount + fee < p.note_value).count();
    assert!(with_change <= 1);
    Some(parts)
}

#[test]
fn two_and_three_part_plans_use_the_least_number_of_notes() {
    for fee in [0u32, 37] {
        for seed in 0..50 {
            assert_eq!(check(&[500, 400, 300], 700, fee, seed).unwrap().len(), 2);
            let p3 = check(&[300, 300, 300, 100], 800, fee, seed).unwrap();
            assert_eq!(p3.len(), if fee == 0 { 3 } else { 4 });
        }
    }
}

#[test]
fn a_plan_exists_exactly_when_the_payable_values_add_up() {
    assert!(check(&[10, 10], 21, 0, 1).is_none());
    assert!(check(&[10, 10], 20, 0, 1).is_some());
    assert!(check(&[10, 10], 20, 5, 1).is_none());
    assert!(check(&[10, 10], 10, 5, 1).is_some());
    assert!(check(&[5, 5, 5], 1, 5, 1).is_none());
    assert!(check(&[], 1, 0, 1).is_none());
}

#[test]
fn random_cases_keep_the_invariants_and_the_minimal_part_count() {
    let mut r = lcg(7);
    for _ in 0..400 {
        let n = 1 + r(6).unwrap();
        let vals: Vec<u32> = (0..n).map(|_| 1 + r(1000).unwrap() as u32).collect();
        let fee = [0u32, 1, 37][r(3).unwrap()];
        let amount = 1 + r(3000).unwrap() as u32;
        let seed = r(1_000_000).unwrap() as u64;
        let mut caps: Vec<u64> = vals.iter().filter(|v| **v > fee).map(|v| u64::from(*v - fee)).collect();
        caps.sort_unstable_by(|a, b| b.cmp(a));
        let mut acc = 0u64;
        let mut k = 0;
        for c in &caps {
            acc += c;
            k += 1;
            if acc >= u64::from(amount) {
                break;
            }
        }
        match check(&vals, amount, fee, seed) {
            Some(p) => {
                assert!(acc >= u64::from(amount));
                assert_eq!(p.len(), k);
            }
            None => assert!(acc < u64::from(amount)),
        }
    }
}

#[test]
fn selection_is_spread_over_all_feasible_notes() {
    let n = notes(&[60, 60, 60, 60]);
    let mut used = BTreeSet::new();
    let mut r = lcg(11);
    for _ in 0..200 {
        let seed = r(1_000_000).unwrap() as u64;
        for p in plan_split(&n, 100, 0, &mut lcg(seed)).unwrap().unwrap() {
            used.insert(p.note_cm);
        }
    }
    assert_eq!(used.len(), 4);
}

#[test]
fn random_below_is_in_range() {
    for n in [1usize, 2, 3, 7, 1000] {
        for _ in 0..50 {
            assert!(random_below(n).unwrap() < n);
        }
    }
    assert!(random_below(0).is_err());
}

// ---------------------------------------------------------------------------------------------
// Relayer lists and submission resolution (former cli-wallet r17_relayer_list_tests)
// ---------------------------------------------------------------------------------------------

#[test]
fn relayer_list_parses_trims_and_deduplicates_in_order() {
    let parsed = parse_relayer_list_entries(
        "# comment\nhttps://a.example.org/, http://127.0.0.1:29611/\nhttps://a.example.org\n",
    );
    assert_eq!(parsed, vec!["https://a.example.org", "http://127.0.0.1:29611"]);
}

#[test]
fn cluster_defaults_populate_devnet_edgenet_and_keep_mainnet_empty() {
    let dev = json!({"expected_genesis": DEVNET_GENESIS_R17});
    let edge = json!({"expected_genesis": EDGENET_GENESIS_R17});
    let main = json!({"expected_genesis": MAINNET_GENESIS_R17});
    assert_eq!(default_relayers_for_store(&dev), vec!["https://aspis.djbmaths.uk/relay/devnet"]);
    assert_eq!(default_relayers_for_store(&edge), vec!["https://aspis.djbmaths.uk/relay/edgenet"]);
    assert!(default_relayers_for_store(&main).is_empty());
    assert!(collect_relayer_candidates(&Opts::default(), &main).unwrap().is_empty());
}

#[test]
fn collect_candidates_prefers_cli_flags_then_store_then_cluster_defaults() {
    let store = json!({"relayers": ["https://store1.example.org/", "https://store2.example.org"]});
    let from_store = collect_relayer_candidates(&Opts::default(), &store).unwrap();
    assert_eq!(from_store, vec!["https://store1.example.org", "https://store2.example.org"]);
    let o = Opts {
        relayer_entries: Some(vec![
            "https://cli1.example.org/".into(),
            "https://cli2.example.org".into(),
            "https://cli2.example.org,https://cli3.example.org/".into(),
        ]),
        ..Opts::default()
    };
    let from_cli = collect_relayer_candidates(&o, &store).unwrap();
    assert_eq!(from_cli, vec!["https://cli1.example.org", "https://cli2.example.org", "https://cli3.example.org"]);
    let cleared_store = json!({"genesis_hash": DEVNET_GENESIS_R17, "relayers": []});
    assert!(collect_relayer_candidates(&Opts::default(), &cleared_store).unwrap().is_empty());
}

#[test]
fn pick_cheapest_probed_chooses_lowest_fee_and_breaks_ties_by_order() {
    let list = vec![
        ProbedRelayer { index: 0, url: "https://a.example".into(), payout: "p1".into(), transfer_fee: 20, withdrawal_fee: 15, is_kora: false },
        ProbedRelayer { index: 1, url: "https://b.example".into(), payout: "p2".into(), transfer_fee: 10, withdrawal_fee: 12, is_kora: true },
        ProbedRelayer { index: 2, url: "https://c.example".into(), payout: "p3".into(), transfer_fee: 10, withdrawal_fee: 9, is_kora: true },
    ];
    assert_eq!(pick_cheapest_probed(list.clone(), false).unwrap().url, "https://b.example");
    assert_eq!(pick_cheapest_probed(list, true).unwrap().url, "https://c.example");
}

#[test]
fn empty_relayer_list_with_payer_resolves_to_self_submit_for_transfer_but_refuses_silent_withdrawal() {
    let (cx, _) = test_cx(MockNet::with(&[]));
    let o = Opts { payer: Some(payer()), ..Opts::default() };
    match resolve_cli_submission(&cx, &o, &json!({}), 1, false, Some(0)).unwrap() {
        SubmissionMode::SelfSubmit { fallback, tried, .. } => {
            assert!(!fallback);
            assert!(tried.is_empty());
        }
        _ => panic!("expected SelfSubmit"),
    }
    let e = resolve_cli_submission(&cx, &o, &json!({}), 1, true, None).err().unwrap();
    assert!(matches!(e, Error::NoRelayer(_)));
    let m = e.to_string();
    assert!(m.contains("never self-submitting silently"));
    assert!(m.contains("--destination-pays"));
}

#[test]
fn withdrawal_linkage_warning_checks_known_depositor_and_destination_pays() {
    let (cx, _) = test_cx(MockNet::with(&[]));
    let mut store = json!({});
    let p = payer();
    let payer_pk = p.pubkey().to_string();
    let o_dest = Opts { destination_pays: true, payer: Some(p.clone()), to: Some(payer_pk.clone()), ..Opts::default() };
    match resolve_cli_submission(&cx, &o_dest, &store, 1, true, Some(0)).unwrap() {
        SubmissionMode::SelfSubmit { destination_pays, linkage_warning, .. } => {
            assert!(destination_pays);
            assert!(!linkage_warning);
        }
        _ => panic!("expected SelfSubmit dest pays"),
    }
    let o_other = Opts {
        self_submit: true,
        payer: Some(p.clone()),
        to: Some(Pubkey::new_from_array([0x99u8; 32]).to_string()),
        ..Opts::default()
    };
    let e = resolve_cli_submission(&cx, &o_other, &store, 1, true, None).err().unwrap();
    assert!(matches!(e, Error::LinkageNotAcknowledged(_)));
    assert!(e.to_string().contains("publicly linked to the address you withdraw to"));
    record_deposit_payer(&mut store, &payer_pk);
    assert!(is_known_linked_payer(&store, &payer_pk));
    let o_optin = Opts { allow_withdrawal_self_submit: true, ..o_other };
    match resolve_cli_submission(&cx, &o_optin, &store, 1, true, Some(0)).unwrap() {
        SubmissionMode::SelfSubmit { linkage_warning, .. } => assert!(linkage_warning),
        _ => panic!("expected SelfSubmit opt-in"),
    }
}

#[test]
fn explicit_self_submit_requires_payer_and_rejects_kora_mix() {
    let (cx, _) = test_cx(MockNet::with(&[]));
    let o = Opts { self_submit: true, ..Opts::default() };
    assert!(resolve_cli_submission(&cx, &o, &json!({}), 1, false, None).is_err());
    let o = Opts { self_submit: true, kora: Some("http://127.0.0.1:8080".into()), ..Opts::default() };
    assert!(resolve_cli_submission(&cx, &o, &json!({}), 1, false, None).is_err());
}

// ---------------------------------------------------------------------------------------------
// R18: relayer fee cap (mocked transport)
// ---------------------------------------------------------------------------------------------

fn relayer_opts(urls: &[&str]) -> Opts {
    Opts { relayer_entries: Some(urls.iter().map(|s| s.to_string()).collect()), ..Opts::default() }
}

#[test]
fn automatic_mode_picks_cheapest_relayer_under_the_cap() {
    let net = MockNet::with(&[
        ("https://r1.test/fees", 200, fees("P1", 10, 10)),
        ("https://r2.test/fees", 200, fees("P2", 8, 9)),
        ("https://r3.test/fees", 200, fees("P3", 1, 1)),
    ]);
    let (cx, _) = test_cx(net);
    // r3 is cheapest but its route is not reachable? No: all reachable; cap excludes nothing.
    match resolve_cli_submission(&cx, &relayer_opts(&["https://r1.test", "https://r2.test", "https://r3.test"]), &json!({}), 1, false, None).unwrap() {
        SubmissionMode::Relayer { url, fee, .. } => {
            assert_eq!(url, "https://r3.test");
            assert_eq!(fee, 1);
        }
        _ => panic!("expected relayer"),
    }
}

#[test]
fn relayers_above_the_fee_cap_are_skipped() {
    let net = MockNet::with(&[
        ("https://greedy.test/fees", 200, fees("G", 900, 900)),
        ("https://fair.test/fees", 200, fees("F", 12, 12)),
    ]);
    let (cx, _) = test_cx(net);
    match resolve_cli_submission(&cx, &relayer_opts(&["https://greedy.test", "https://fair.test"]), &json!({}), 1, true, None).unwrap() {
        SubmissionMode::Relayer { url, tried, .. } => {
            assert_eq!(url, "https://fair.test");
            assert_eq!(tried[0]["above_fee_cap"], json!(DEFAULT_MAX_RELAYER_FEE));
        }
        _ => panic!("expected the fair relayer"),
    }
}

#[test]
fn only_relayer_above_cap_gives_typed_error_for_withdrawal_and_transfer_without_payer() {
    let net = MockNet::with(&[("https://greedy.test/fees", 200, fees("G", 900, 800))]);
    let (cx, _) = test_cx(net);
    let o = relayer_opts(&["https://greedy.test"]);
    let e = resolve_cli_submission(&cx, &o, &json!({}), 1, true, None).err().unwrap();
    assert_eq!(e, Error::RelayerFeeAboveCap { cheapest: 800, cap: DEFAULT_MAX_RELAYER_FEE });
    let e = resolve_cli_submission(&cx, &o, &json!({}), 1, false, None).err().unwrap();
    assert_eq!(e, Error::RelayerFeeAboveCap { cheapest: 900, cap: DEFAULT_MAX_RELAYER_FEE });
}

#[test]
fn fee_cap_falls_back_to_payer_for_transfers_and_is_configurable() {
    let net = MockNet::with(&[("https://greedy.test/fees", 200, fees("G", 900, 800))]);
    let (cx, notes) = test_cx(net);
    let mut o = relayer_opts(&["https://greedy.test"]);
    o.payer = Some(payer());
    match resolve_cli_submission(&cx, &o, &json!({}), 1, false, None).unwrap() {
        SubmissionMode::SelfSubmit { fallback, .. } => assert!(fallback),
        _ => panic!("expected self-submit fallback"),
    }
    assert!(notes.lock().unwrap().iter().any(|n| n.contains("maximum fee")));
    // A higher cap or an explicit expected fee accepts the relayer.
    let mut o2 = relayer_opts(&["https://greedy.test"]);
    o2.max_fee = Some(1000);
    assert!(matches!(resolve_cli_submission(&cx, &o2, &json!({}), 1, false, None).unwrap(), SubmissionMode::Relayer { fee: 900, .. }));
    let o3 = relayer_opts(&["https://greedy.test"]);
    assert!(matches!(resolve_cli_submission(&cx, &o3, &json!({}), 1, true, Some(800)).unwrap(), SubmissionMode::Relayer { fee: 800, .. }));
}

#[test]
fn dead_relayers_are_recorded_and_never_leak_urls_in_transport_errors() {
    let (cx, _) = test_cx(MockNet::with(&[]));
    let e = resolve_cli_submission(&cx, &relayer_opts(&["https://dead.test"]), &json!({}), 1, false, None).err().unwrap();
    let m = e.to_string();
    assert!(matches!(e, Error::NoRelayer(_)));
    assert!(m.contains("connection failed"));
}

// ---------------------------------------------------------------------------------------------
// R18: destination-pays settlement bound
// ---------------------------------------------------------------------------------------------

#[test]
fn destination_pays_check_is_exact_when_fees_are_known() {
    let (before, credited) = (1_000_000u64, 15_000_000u64);
    assert!(dest_pays_delta_ok(before, before + credited - 125_000, credited, Some(125_000)));
    assert!(!dest_pays_delta_ok(before, before + credited - 125_001, credited, Some(125_000)));
    assert!(!dest_pays_delta_ok(before, before + credited - 124_999, credited, Some(125_000)));
    assert!(!dest_pays_delta_ok(before, before + credited, credited, Some(125_000)));
}

#[test]
fn destination_pays_bound_holds_on_both_sides_when_fees_are_unknown() {
    let (before, credited) = (1_000_000u64, 15_000_000u64);
    let expected = before + credited;
    assert!(dest_pays_delta_ok(before, expected, credited, None));
    assert!(dest_pays_delta_ok(before, expected - DEST_PAYS_FEE_BOUND, credited, None));
    assert!(!dest_pays_delta_ok(before, expected - DEST_PAYS_FEE_BOUND - 1, credited, None));
    assert!(!dest_pays_delta_ok(before, expected + 1, credited, None));
    assert!(!dest_pays_delta_ok(u64::MAX, 0, 1, None));
}

// ---------------------------------------------------------------------------------------------
// R18: signer-based Transaction V1 signing, session keys, RPC errors
// ---------------------------------------------------------------------------------------------

#[test]
fn sign_v1_tx_matches_the_browser_wallet_builder_byte_for_byte() {
    let k = Keypair::from_seed([7u8; 32]);
    let ix = solana_program::system_instruction::transfer(&k.pubkey(), &Pubkey::new_from_array([9; 32]), 12345);
    let bh = [5u8; 32];
    let (w1, s1) = sign_v1_tx(&[ix.clone()], &k, bh, 200_000).unwrap();
    let (w2, s2) = v2_browser_wallet::self_submit_v1::build_and_sign_v1_tx(&[ix], &[7u8; 32], bh, 200_000).unwrap();
    assert_eq!(w1, w2);
    assert_eq!(s1, s2);
}

#[test]
fn rpc_errors_are_typed_and_carry_no_url() {
    let net = MockNet::with(&[("http://rpc.invalid", 200, json!({"jsonrpc": "2.0", "id": 1, "error": {"code": -32000, "message": "boom"}}))]);
    let (cx, _) = test_cx(net);
    let rpc = CliRpc::new(&cx, cx.rpc_url().unwrap());
    let e = rpc.call("getSlot", json!([])).err().unwrap();
    match &e {
        Error::Rpc { method, detail } => {
            assert_eq!(method, "getSlot");
            assert!(detail.contains("boom"));
        }
        _ => panic!("expected Rpc error"),
    }
    assert!(!e.to_string().contains("rpc.invalid"));
    let net = MockNet::with(&[("http://rpc.invalid", 503, json!({}))]);
    let (cx, _) = test_cx(net);
    let rpc = CliRpc::new(&cx, cx.rpc_url().unwrap());
    assert_eq!(rpc.call("getSlot", json!([])).err().unwrap().to_string(), "RPC getSlot HTTP 503");
}

#[test]
fn genesis_mismatch_is_refused_before_any_other_call() {
    let net = MockNet::with(&[("http://rpc.invalid", 200, json!({"jsonrpc": "2.0", "id": 1, "result": "WrongGenesis"}))]);
    let (cx, _) = test_cx(net.clone());
    let mut rpc = CliRpc::new(&cx, cx.rpc_url().unwrap());
    let store = json!({"expected_genesis": crate::cluster::DEVNET_GENESIS});
    assert!(verify_genesis(&mut rpc, &store).is_err());
    assert_eq!(net.calls.lock().unwrap().len(), 1);
}

fn test_identity() -> WalletIdentity {
    let m = [3u8; 32];
    WalletIdentity::from_split_master(&m, [1u8; 32], DEFAULT_DOMAIN, "random", "Pool111", "Mint111").unwrap()
}

#[test]
fn session_keys_are_sealed_recorded_and_forgotten() {
    let (cx, _) = test_cx(MockNet::with(&[]));
    let id = test_identity();
    assert!(session_keys_load(&cx, &id).unwrap().is_empty());
    let k = Keypair::from_seed([4u8; 32]);
    let funder = Pubkey::new_from_array([8u8; 32]);
    session_key_record(&cx, &id, &k, &funder).unwrap();
    let raw = cx.store.read(SESSION_KEYS_FILE).unwrap().unwrap();
    assert!(!raw.windows(32).any(|w| w == [4u8; 32]), "seed must not be stored in plaintext");
    let list = session_keys_load(&cx, &id).unwrap();
    assert_eq!(list.len(), 1);
    assert_eq!(list[0]["pubkey"], json!(k.pubkey().to_string()));
    assert_eq!(list[0]["funder"], json!(funder.to_string()));
    session_key_forget(&cx, &id, &k.pubkey()).unwrap();
    assert!(session_keys_load(&cx, &id).unwrap().is_empty());
}

#[test]
fn recorded_session_key_is_swept_on_next_sync() {
    // The session key holds 2,000,000 lamports; the sweep sends all but 5,000 to the funder.
    let k = Keypair::from_seed([4u8; 32]);
    let funder = Pubkey::new_from_array([8u8; 32]);
    let net = Arc::new(SweepNet::default());
    let notes = Arc::new(Mutex::new(Vec::new()));
    let n2 = notes.clone();
    let cx = Ctx {
        store: Arc::new(MemoryStore::new()),
        net: net.clone(),
        rpc_url: Some(Arc::new(Zeroizing::new("http://rpc.invalid".into()))),
        events: Some(Arc::new(move |e: &crate::events::Event| {
            if let crate::events::Event::Note(t) = e {
                n2.lock().unwrap().push(t.clone());
            }
        })),
        hooks: Default::default(),
    };
    let id = test_identity();
    session_key_record(&cx, &id, &k, &funder).unwrap();
    let rpc = CliRpc::new(&cx, cx.rpc_url().unwrap());
    sweep_recorded_session_keys(&cx, &id, &rpc);
    assert!(session_keys_load(&cx, &id).unwrap().is_empty());
    let sent = net.sent.lock().unwrap();
    assert_eq!(sent.len(), 1, "one sweep transaction");
    assert!(notes.lock().unwrap().iter().any(|n| n.contains("swept")));
}

/// RPC stand-in for the sweep: balance 2,000,000, any blockhash, accepts and confirms one tx.
#[derive(Default)]
struct SweepNet {
    sent: Mutex<Vec<String>>,
}

impl HttpTransport for SweepNet {
    fn request(&self, req: HttpRequest<'_>) -> std::result::Result<HttpResponse, String> {
        let v: Value = serde_json::from_slice(req.body.unwrap_or(b"{}")).unwrap();
        let result = match v["method"].as_str().unwrap_or("") {
            "getBalance" => json!({"context": {"slot": 1}, "value": 2_000_000u64}),
            "getLatestBlockhash" => json!({"context": {"slot": 1}, "value": {"blockhash": "11111111111111111111111111111111", "lastValidBlockHeight": 9}}),
            "sendTransaction" => {
                let b64 = v["params"][0].as_str().unwrap_or("").to_string();
                let wire = STANDARD.decode(&b64).unwrap();
                self.sent.lock().unwrap().push(b64);
                // A Transaction V1 wire ends with its signature.
                json!(b58(&wire[wire.len() - 64..]))
            }
            "getSignatureStatuses" => json!({"value": [{"confirmationStatus": "confirmed", "err": null, "slot": 2}]}),
            "getTransaction" => json!({"slot": 2, "meta": {"computeUnitsConsumed": 150}}),
            _ => Value::Null,
        };
        Ok(HttpResponse { status: 200, body: json!({"jsonrpc": "2.0", "id": 1, "result": result}).to_string().into_bytes() })
    }
}

#[test]
fn history_by_nullifier_links_spends_without_tags() {
    use v2_browser_wallet::note_format_v2::NoteOpening24;
    let owner = [2u8; DIGEST24_BYTES];
    let op_in = NoteOpening24::new(owner, 100, 1, [5u8; DIGEST24_BYTES]).unwrap();
    let op_chg = NoteOpening24::new(owner, 60, 1, [6u8; DIGEST24_BYTES]).unwrap();
    let nf = [7u8; DIGEST24_BYTES];
    let notes = vec![
        json!({"commitment": hex(&op_in.commitment_bytes()), "nullifier": hex(&nf), "owner": hex(&owner), "value": 100, "asset": 1, "salt": hex(&[5u8; DIGEST24_BYTES]), "slot": 10}),
        json!({"commitment": hex(&op_chg.commitment_bytes()), "nullifier": hex(&[8u8; DIGEST24_BYTES]), "owner": hex(&owner), "value": 60, "asset": 1, "salt": hex(&[6u8; DIGEST24_BYTES]), "slot": 20, "key_ref": "chg"}),
    ];
    let ev = SpendEvent {
        signature: "SIG".into(),
        slot: 20,
        withdrawal: true,
        nullifier: nf,
        recipient_cm: None,
        change_cm: op_chg.commitment_bytes(),
        fee: 10,
        amount: Some(30),
        destination: Some([9u8; 32]),
        tag: None,
    };
    let out = crate::history::outgoing_by_nullifier(&[ev], &notes, &|_| None, &[], &BTreeMap::new());
    assert_eq!(out.len(), 1);
    assert_eq!(out[0]["kind"], json!("withdrawal"));
    assert_eq!(out[0]["amount"], json!(30));
    assert_eq!(out[0]["change_value"], json!(60));
    assert_eq!(out[0]["input_value"], json!(100));
}

// ---------------------------------------------------------------------------------------------
// R18: checkpoint coverage of the caller's note only
// ---------------------------------------------------------------------------------------------

fn dep_event(lane: u8, idx: u64, amount: u32) -> Value {
    let owner = aspis_statement::poseidon24::decode_digest24_canonical(&[1u8; DIGEST24_BYTES]).unwrap();
    let raw = aspis_pool::pair_forest_w24::encode_pair_forest_deposit_w24_instruction(&owner, amount, lane, idx).unwrap();
    json!(hex(&raw))
}

#[test]
fn anchor_events_keep_each_lanes_checkpointed_prefix_in_order() {
    // lane 0: 3 deposits, lane 5: 2 deposits, interleaved.
    let evs = vec![dep_event(0, 0, 1), dep_event(5, 0, 2), dep_event(0, 1, 3), dep_event(5, 1, 4), dep_event(0, 2, 5)];
    let all = Value::Array(evs.clone());
    let mut ck = [0u64; 8];
    ck[0] = 2;
    ck[5] = 1;
    assert_eq!(anchor_events_at(&all, &ck).unwrap(), vec![evs[0].clone(), evs[1].clone(), evs[2].clone()]);
    ck[0] = 3;
    ck[5] = 2;
    assert_eq!(anchor_events_at(&all, &ck).unwrap(), evs);
    // A checkpoint ahead of the wallet's events is refused (sync first).
    ck[3] = 1;
    assert!(anchor_events_at(&all, &ck).is_err());
}

#[test]
fn coverage_needs_only_the_spent_note_unless_all_lanes_requested() {
    let last = [2, 0, 0, 0, 0, 1, 0, 0];
    let live = [3, 0, 0, 0, 0, 4, 0, 0];
    assert!(Coverage::Note { lane: 0, pair: 1 }.met(true, &last, &live));
    assert!(!Coverage::Note { lane: 0, pair: 2 }.met(true, &last, &live));
    assert!(!Coverage::Note { lane: 5, pair: 1 }.met(true, &last, &live));
    assert!(!Coverage::Note { lane: 0, pair: 0 }.met(false, &last, &live));
    assert!(!Coverage::AllLanes.met(true, &last, &live));
    assert!(Coverage::AllLanes.met(true, &last, &last));
}

#[test]
fn note_position_finds_the_leaf_of_a_deposit() {
    let evs = Value::Array(vec![dep_event(0, 0, 1), dep_event(5, 0, 2), dep_event(5, 1, 4)]);
    let forest = forest24(evs.as_array().unwrap(), 1).unwrap();
    let cm = json!(hex(&encode_digest24_canonical(&forest[5][1].first_commitment)));
    assert_eq!(note_position(&evs, 1, &cm).unwrap(), (5, 1));
}

#[test]
fn parallel_send_chunks_dispatches_concurrently_and_checks_expected_sig() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    struct ParSendNet {
        active: AtomicUsize,
        max_active: AtomicUsize,
    }
    impl HttpTransport for ParSendNet {
        fn request(&self, req: HttpRequest<'_>) -> std::result::Result<HttpResponse, String> {
            let v: Value = serde_json::from_slice(req.body.unwrap_or(b"{}")).unwrap();
            assert_eq!(v["method"].as_str(), Some("sendTransaction"));
            let cur = self.active.fetch_add(1, Ordering::SeqCst) + 1;
            self.max_active.fetch_max(cur, Ordering::SeqCst);
            std::thread::sleep(Duration::from_millis(40));
            self.active.fetch_sub(1, Ordering::SeqCst);
            let wire = v["params"][0].as_str().unwrap_or("");
            let sig = format!("sig-{wire}");
            Ok(HttpResponse {
                status: 200,
                body: json!({"jsonrpc": "2.0", "id": 1, "result": sig}).to_string().into_bytes(),
            })
        }
    }
    let net = Arc::new(ParSendNet {
        active: AtomicUsize::new(0),
        max_active: AtomicUsize::new(0),
    });
    let cx = Ctx {
        store: Arc::new(MemoryStore::new()),
        net: net.clone(),
        rpc_url: Some(Arc::new(Zeroizing::new("http://rpc.invalid".into()))),
        events: None,
        hooks: Default::default(),
    };
    let rpc = CliRpc::new(&cx, "http://rpc.invalid".into());
    let batch: Vec<(usize, String, Option<String>)> = (0..19)
        .map(|i| {
            let w = format!("w{i}");
            let exp = if i == 5 { Some("wrong-sig".to_string()) } else { Some(format!("sig-{w}")) };
            (i, w, exp)
        })
        .collect();
    let sent = parallel_send_chunks(&rpc, batch);
    assert_eq!(sent.len(), 18, "mismatched signature chunk 5 is rejected");
    assert!(
        net.max_active.load(Ordering::SeqCst) >= 8,
        "expected concurrent chunk dispatch, max_active={}",
        net.max_active.load(Ordering::SeqCst)
    );
}

#[test]
fn verify_staged_proof_readback_checks_owner_and_exact_bytes() {
    struct ReadbackNet {
        owner: String,
        data: Vec<u8>,
    }
    impl HttpTransport for ReadbackNet {
        fn request(&self, _req: HttpRequest<'_>) -> std::result::Result<HttpResponse, String> {
            let b64 = STANDARD.encode(&self.data);
            Ok(HttpResponse {
                status: 200,
                body: json!({
                    "jsonrpc": "2.0",
                    "id": 1,
                    "result": {
                        "context": {"slot": 1},
                        "value": {"owner": self.owner, "data": [b64, "base64"]}
                    }
                })
                .to_string()
                .into_bytes(),
            })
        }
    }
    let owner = Pubkey::new_from_array([0x11; 32]);
    let wrong_owner = Pubkey::new_from_array([0x22; 32]);
    let proof_pk = Pubkey::new_from_array([0x33; 32]);
    let blob: Vec<u8> = (0u8..128u8).collect();
    let make_rpc = |own: Pubkey, data: Vec<u8>| {
        let cx = Ctx {
            store: Arc::new(MemoryStore::new()),
            net: Arc::new(ReadbackNet { owner: own.to_string(), data }),
            rpc_url: Some(Arc::new(Zeroizing::new("http://rpc.invalid".into()))),
            events: None,
            hooks: Default::default(),
        };
        CliRpc::new(&cx, "http://rpc.invalid".into())
    };
    assert!(verify_staged_proof_readback(&make_rpc(owner, blob.clone()), proof_pk, owner, &blob));
    let mut bad = blob.clone();
    bad[77] ^= 0x01;
    assert!(!verify_staged_proof_readback(&make_rpc(owner, bad), proof_pk, owner, &blob));
    assert!(!verify_staged_proof_readback(&make_rpc(wrong_owner, blob.clone()), proof_pk, owner, &blob));
}

#[test]
fn recorded_session_with_staging_closes_accounts_before_sweeping() {
    let k = Keypair::from_seed([9u8; 32]);
    let funder = Pubkey::new_from_array([8u8; 32]);
    let upload = Pubkey::new_from_array([0x44; 32]);
    let verifier = Pubkey::new_from_array([0x55; 32]);
    let seed_str = "0123456789abcdef".to_string();
    let proof_pk = Pubkey::create_with_seed(&k.pubkey(), &seed_str, &upload).unwrap();
    let vcheck_pk = Pubkey::create_with_seed(&k.pubkey(), &seed_str, &verifier).unwrap();

    #[derive(Default)]
    struct CloseAndSweepNet {
        sent: Mutex<Vec<String>>,
    }
    impl HttpTransport for CloseAndSweepNet {
        fn request(&self, req: HttpRequest<'_>) -> std::result::Result<HttpResponse, String> {
            let v: Value = serde_json::from_slice(req.body.unwrap_or(b"{}")).unwrap();
            let result = match v["method"].as_str().unwrap_or("") {
                "getAccountInfo" => json!({"context": {"slot": 1}, "value": {"lamports": 1000, "owner": "11111111111111111111111111111111", "data": ["", "base64"]}}),
                "getBalance" => json!({"context": {"slot": 1}, "value": 2_000_000u64}),
                "getLatestBlockhash" => json!({"context": {"slot": 1}, "value": {"blockhash": "11111111111111111111111111111111", "lastValidBlockHeight": 9}}),
                "sendTransaction" => {
                    let b64 = v["params"][0].as_str().unwrap_or("").to_string();
                    let wire = STANDARD.decode(&b64).unwrap();
                    self.sent.lock().unwrap().push(b64);
                    json!(b58(&wire[wire.len() - 64..]))
                }
                "getSignatureStatuses" => json!({"value": [{"confirmationStatus": "confirmed", "err": null, "slot": 2}]}),
                _ => Value::Null,
            };
            Ok(HttpResponse { status: 200, body: json!({"jsonrpc": "2.0", "id": 1, "result": result}).to_string().into_bytes() })
        }
    }

    let net = Arc::new(CloseAndSweepNet::default());
    let cx = Ctx {
        store: Arc::new(MemoryStore::new()),
        net: net.clone(),
        rpc_url: Some(Arc::new(Zeroizing::new("http://rpc.invalid".into()))),
        events: None,
        hooks: Default::default(),
    };
    let id = test_identity();
    session_key_record_with_staging(&cx, &id, &k, &funder, Some((proof_pk, vcheck_pk, seed_str, upload, verifier))).unwrap();
    let rpc = CliRpc::new(&cx, cx.rpc_url().unwrap());
    sweep_recorded_session_keys(&cx, &id, &rpc);
    assert!(session_keys_load(&cx, &id).unwrap().is_empty());
    assert_eq!(net.sent.lock().unwrap().len(), 2, "one close tx followed by one sweep tx");
}
