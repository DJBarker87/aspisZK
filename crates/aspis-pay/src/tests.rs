//! Public-API tests with an in-memory store and a mocked transport (no network).

use crate::store::MemoryStore;
use crate::transport::{HttpRequest, HttpResponse, HttpTransport};
use crate::*;
use std::sync::{Arc, Mutex};

/// Transport that answers `getGenesisHash` with a fixed value and records every method.
struct Genesis(&'static str, Mutex<Vec<String>>);

impl HttpTransport for Genesis {
    fn request(&self, req: HttpRequest<'_>) -> std::result::Result<HttpResponse, String> {
        let v: serde_json::Value = serde_json::from_slice(req.body.unwrap_or(b"{}")).unwrap();
        self.1.lock().unwrap().push(v["method"].as_str().unwrap_or("").to_string());
        let body = serde_json::json!({"jsonrpc": "2.0", "id": 1, "result": self.0}).to_string();
        Ok(HttpResponse { status: 200, body: body.into_bytes() })
    }
}

fn builder(store: &MemoryStore) -> WalletBuilder {
    Wallet::builder()
        .cluster(Cluster::Devnet, Asset::Sol)
        .store(store.clone())
        .unlock(Unlock::passphrase("test passphrase").unwrap())
        .kdf_rounds(crate::store::MIN_PBKDF2_ROUNDS)
}

#[test]
fn create_open_and_wrong_secret_with_memory_store() {
    let store = MemoryStore::new();
    let (w, created) = block_on(builder(&store).create(SeedMode::Random)).unwrap();
    let phrase = created.backup_phrase.clone().unwrap();
    assert_eq!(phrase.split(' ').count(), 24);
    let addr = created.info.address();
    assert!(addr.starts_with("aspis1"));
    // A second create on the same store is refused.
    assert!(block_on(builder(&store).create(SeedMode::Random)).is_err());
    // Reopen: same address.
    let w2 = block_on(builder(&store).open()).unwrap();
    assert_eq!(block_on(w2.info()).unwrap().address(), addr);
    // Wrong passphrase: typed error, nothing printed.
    let bad = builder(&store).unlock(Unlock::passphrase("wrong").unwrap());
    assert!(block_on(bad.open()).is_err());
    // Restoring the phrase elsewhere reproduces the address.
    let (_, restored) = block_on(builder(&MemoryStore::new()).create(SeedMode::Phrase(phrase))).unwrap();
    assert_eq!(restored.info.address(), addr);
    drop(w);
}

#[test]
fn default_and_custom_relayers() {
    let store = MemoryStore::new();
    let (w, _) = block_on(builder(&store).create(SeedMode::Random)).unwrap();
    assert_eq!(block_on(w.relayers()).unwrap().urls(), vec![cluster::DEVNET_RELAYER.to_string()]);
    let set = block_on(w.set_relayers(Some(vec!["https://r.example.org/".into()]))).unwrap();
    assert_eq!(set.urls(), vec!["https://r.example.org".to_string()]);
    let reset = block_on(w.set_relayers(None)).unwrap();
    assert_eq!(reset.urls(), vec![cluster::DEVNET_RELAYER.to_string()]);
}

#[test]
fn sync_refuses_a_wrong_genesis_through_the_transport() {
    let store = MemoryStore::new();
    let net = Arc::new(Genesis("SomeOtherCluster1111111111111111111111111111", Mutex::new(Vec::new())));
    let (w, _) = block_on(builder(&store).rpc_url("http://rpc.invalid").transport_arc(net.clone()).create(SeedMode::Random)).unwrap();
    let e = block_on(w.sync()).unwrap_err();
    assert!(e.to_string().contains("genesis"), "{e}");
    assert_eq!(net.1.lock().unwrap().as_slice(), ["getGenesisHash"]);
}

#[test]
fn network_calls_without_rpc_url_fail_typed() {
    let (w, _) = block_on(builder(&MemoryStore::new()).create(SeedMode::Random)).unwrap();
    assert!(matches!(block_on(w.sync()), Err(Error::InvalidInput(_))));
}

#[test]
fn edgenet_network_operations_are_unsupported_but_offline_ones_work() {
    let store = MemoryStore::new();
    let b = builder(&store).cluster(Cluster::Edgenet, Asset::Sol).rpc_url("http://rpc.invalid");
    let (w, created) = block_on(b.create(SeedMode::Random)).unwrap();
    assert!(created.info.address().starts_with("aspis1"));
    assert_eq!(block_on(w.relayers()).unwrap().urls(), vec![cluster::EDGENET_RELAYER.to_string()]);
    assert!(matches!(block_on(w.sync()), Err(Error::Unsupported(_))));
}

#[test]
fn pay_from_wallet_needs_the_linkage_acknowledgement() {
    let (w, _) = block_on(builder(&MemoryStore::new()).rpc_url("http://rpc.invalid").create(SeedMode::Random)).unwrap();
    let payer: Arc<dyn Signer> = Arc::new(Keypair::from_seed([5; 32]));
    let o = WithdrawOptions { mode: WithdrawMode::PayFromWallet { payer, acknowledge_linkage: false }, ..Default::default() };
    let e = block_on(w.withdraw(&Pubkey::new_from_array([9; 32]).to_string(), 1, o)).unwrap_err();
    assert!(matches!(e, Error::LinkageNotAcknowledged(_)), "{e:?}");
}

#[test]
fn viewing_keys_export_and_watch_only_wallets_refuse_spending() {
    let (w, _) = block_on(builder(&MemoryStore::new()).create(SeedMode::Random)).unwrap();
    let ivk = block_on(w.export_incoming_viewing_key(None)).unwrap();
    assert!(ivk.expose().starts_with("aspisivk2:"));
    assert!(!format!("{ivk:?}").contains("aspisivk2:"), "Debug must not print the key");
    let fvk = block_on(w.export_full_viewing_key(None)).unwrap();
    assert!(fvk.expose().starts_with("aspisfvk2:"));
    let (watch, info) = block_on(builder(&MemoryStore::new()).rpc_url("http://rpc.invalid").create(SeedMode::ViewingKey(zeroize::Zeroizing::new(fvk.expose().to_string())))).unwrap();
    assert!(info.info.watch_only());
    let payer = Keypair::from_seed([6; 32]);
    let e = block_on(watch.deposit(&payer, DepositOptions::units(1))).unwrap_err();
    assert!(matches!(e, Error::WatchOnly), "{e:?}");
}
