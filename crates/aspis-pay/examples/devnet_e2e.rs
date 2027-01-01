//! Live end-to-end run on the devnet V2-PIN-9 SOL pool through the public demo relayer.
//!
//! ```text
//! ASPIS_RPC_URL=<devnet RPC>  ASPIS_PAYER=<funded keypair.json>  [ASPIS_RECORD=<out.json>]
//! cargo run --release --example devnet_e2e
//! ```
//!
//! Steps: Alice deposits 60 units (0.06 SOL) from the payer; Alice pays Bob 25 units privately
//! (Automatic relayer selection; the payment waits for the pool keeper's checkpoint); Bob
//! withdraws 12 units to a freshly generated, empty address (Automatic); Alice's wallet is
//! restored from its backup phrase into a new store and its history must show the payment.
//! The record holds signatures, compute units, fees, wall times and balances, never the RPC URL.

use std::time::{Duration, Instant};

use aspis_pay::transport::{HttpRequest, HttpTransport, Method, UreqTransport};
use aspis_pay::*;
use serde_json::{json, Value};

fn rpc_call(url: &str, method: &str, params: Value) -> Value {
    let body = json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).to_string();
    let r = UreqTransport::new()
        .request(HttpRequest {
            method: Method::Post,
            url,
            content_type: Some("application/json"),
            body: Some(body.as_bytes()),
            timeout: Duration::from_secs(30),
        })
        .expect("rpc");
    serde_json::from_slice::<Value>(&r.body).expect("rpc json")["result"].clone()
}

fn lamports(url: &str, addr: &str) -> u64 {
    rpc_call(url, "getBalance", json!([addr, {"commitment": "confirmed"}]))["value"].as_u64().unwrap_or(0)
}

fn receipt_json(o: &PaymentOutcome) -> Value {
    Value::Array(
        o.receipts()
            .iter()
            .map(|r| {
                json!({
                    "verify_signature": r.verify_signature(),
                    "verify_compute_units": r.verify_compute_units(),
                    "fee_units": r.fee(),
                    "proof_seconds": r.proof_seconds(),
                    "relayer": r.relayer_used(),
                    "transactions": r.transactions(),
                })
            })
            .collect(),
    )
}

static NEWER_SEEN: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

fn log_events(who: &'static str, t0: Instant) -> impl Fn(&Event) + Send + Sync + 'static {
    move |e| {
        let t = t0.elapsed().as_secs_f64();
        match e {
            Event::Note(n) => {
                eprintln!("[{t:7.1}s {who}] {n}");
                if n.contains("newer pool notes are not checkpointed") {
                    NEWER_SEEN.store(true, std::sync::atomic::Ordering::Relaxed);
                }
            }
            Event::Sync { processed, total } => eprintln!("[{t:7.1}s {who}] sync {processed}/{total}"),
            other => eprintln!("[{t:7.1}s {who}] {other:?}"),
        }
    }
}

fn main() -> Result<()> {
    let rpc = std::env::var("ASPIS_RPC_URL").expect("ASPIS_RPC_URL");
    let payer = Keypair::from_file(std::env::var("ASPIS_PAYER").expect("ASPIS_PAYER").as_ref())?;
    let base = std::env::temp_dir().join(format!("aspis-pay-e2e-{}", std::process::id()));
    let t0 = Instant::now();
    let builder = |who: &'static str| -> Result<WalletBuilder> {
        Ok(Wallet::builder()
            .cluster(Cluster::Devnet, Asset::Sol)
            .rpc_url(rpc.clone())
            .file_store(base.join(who))?
            .unlock(Unlock::passphrase(format!("{who} store passphrase"))?)
            .on_event(log_events(who, t0)))
    };
    let mut rec = json!({"cluster": "devnet", "pool": Cluster::Devnet.deployment(Asset::Sol).pool.to_string(),
                         "relayers": Cluster::Devnet.relayers(), "payer": payer.pubkey().to_string()});

    block_on(async {
        let (alice, created) = builder("alice")?.create(SeedMode::Random).await?;
        let (bob, bob_created) = builder("bob")?.create(SeedMode::Random).await?;
        let phrase = created.backup_phrase.clone().expect("random wallet phrase");

        let t = Instant::now();
        let dep = alice.deposit(&payer, DepositOptions::units(60)).await?;
        rec["deposit"] = json!({"signature": dep.signature(), "compute_units": dep.compute_units(),
                                "lane": dep.lane(), "units": 60, "wall_seconds": t.elapsed().as_secs_f64()});

        // A second deposit (anyone's) right before the payment: the payment needs only its own
        // note checkpointed, so it must not wait for the keeper to cover this one.
        let dep2 = alice.deposit(&payer, DepositOptions { lane: Some((dep.lane().unwrap_or(0) as u8 + 1) % 8), ..DepositOptions::units(5) }).await?;
        rec["deposit_uncovered"] = json!({"signature": dep2.signature(), "compute_units": dep2.compute_units(),
                                          "lane": dep2.lane(), "units": 5});
        let t = Instant::now();
        let pay = alice
            .pay(&bob_created.info.address(), 25, PayOptions {
                settings: SpendSettings { note_commitment: None, ..SpendSettings::default() },
                ..PayOptions::default()
            })
            .await?;
        rec["pay"] = json!({"units": 25, "wall_seconds": t.elapsed().as_secs_f64(), "receipts": receipt_json(&pay),
                            "proceeded_with_newer_uncheckpointed_notes": NEWER_SEEN.load(std::sync::atomic::Ordering::Relaxed)});

        let fresh = Keypair::generate()?.pubkey().to_string();
        let before = lamports(&rpc, &fresh);
        let t = Instant::now();
        let wd = bob.withdraw(&fresh, 12, WithdrawOptions::default()).await?;
        let after = lamports(&rpc, &fresh);
        rec["withdraw"] = json!({"units": 12, "destination": fresh, "destination_lamports_before": before,
                                 "destination_lamports_after": after, "wall_seconds": t.elapsed().as_secs_f64(),
                                 "receipts": receipt_json(&wd)});
        assert_eq!(before, 0, "destination must be a brand-new empty address");
        assert_eq!(after, 12_000_000, "destination receives exactly 12 units");

        alice.sync().await?;
        bob.sync().await?;
        let (a, b) = (alice.balance().await?.units(1), bob.balance().await?.units(1));
        rec["balances_units"] = json!({"alice": a, "bob": b});

        // Restored wallet: history must show the outgoing payment without the original store.
        let t = Instant::now();
        let (restored, _) = builder("alice-restored")?.create(SeedMode::Phrase(phrase)).await?;
        restored.sync().await?;
        let h = restored.history(HistoryOptions::default()).await?;
        rec["restored_history"] = json!({"incoming": h.incoming().len(), "outgoing": h.outgoing(),
                                         "wall_seconds": t.elapsed().as_secs_f64()});
        assert!(!h.outgoing().is_empty(), "restored wallet shows the outgoing payment");
        assert_eq!(restored.balance().await?.units(1), a, "restored balance equals the original");
        assert_eq!(a, 60 + 5 - 25 - 10, "alice: deposits minus payment and fee");
        Ok::<_, Error>(())
    })?;
    rec["total_wall_seconds"] = json!(t0.elapsed().as_secs_f64());
    let text = serde_json::to_string_pretty(&rec).unwrap_or_default();
    match std::env::var("ASPIS_RECORD") {
        Ok(p) => std::fs::write(p, &text).expect("write record"),
        Err(_) => println!("{text}"),
    }
    Ok(())
}
