//! Small HTTP relay (several payments may run at once). No access log, wallet ID, or per-payment quote.
//! TLS termination may be provided by an operator; it also observes peer/time.
use aspis_wallet::{
    relayer::{FeeTable, PublicationRequest, MAX_REQUEST_BYTES},
    submission::{self, Finalized, Rpc},
    terminal::Deployment,
    upload::{RetainBase, SelectedUpload},
    Error,
};
use base64::{engine::general_purpose::STANDARD, Engine};
use ed25519_dalek::{Signer, SigningKey};
use serde_json::{json, Value};
use solana_program::{
    instruction::Instruction, message::AddressLookupTableAccount, pubkey::Pubkey,
};
use std::{
    cell::Cell,
    collections::BTreeMap,
    fs,
    io::{Read, Write},
    net::{TcpListener, TcpStream},
    os::unix::fs::{OpenOptionsExt, PermissionsExt},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    str::FromStr,
    sync::{atomic::{AtomicBool, Ordering}, Arc, Mutex},
    time::{Duration, Instant},
};

fn pk(v: &Value) -> Result<Pubkey, Error> {
    Pubkey::from_str(v.as_str().ok_or(Error::Failed)?).map_err(|_| Error::Failed)
}
fn durable(path: &Path, bytes: &[u8]) -> Result<(), Error> {
    let mut f = fs::OpenOptions::new()
        .create_new(true)
        .write(true)
        .mode(0o600)
        .open(path)
        .map_err(|_| Error::Failed)?;
    f.write_all(bytes)
        .and_then(|_| f.sync_all())
        .map_err(|_| Error::Failed)?;
    fs::File::open(path.parent().ok_or(Error::Failed)?)
        .and_then(|f| f.sync_all())
        .map_err(|_| Error::Failed)
}
struct Retain(PathBuf);
impl RetainBase for Retain {
    fn retain(&mut self, public: Pubkey, secret: &[u8; 32]) -> Result<(), Error> {
        durable(&self.0.join(public.to_string()), secret)
    }
}
/// Public progress of one publication, served at `GET /status/{id}`: stages, planned counts and each
/// transaction's state with its signature. No request bytes, peer address or timing is recorded.
#[derive(Default)]
struct Progress {
    plan: Vec<(String, usize)>,
    txs: Vec<(String, String, String)>, // stage, signature, state
    outcome: Option<&'static str>,
}
type Board = Arc<Mutex<BTreeMap<String, Progress>>>;
/// How long a stage waits. `Confirmed` is used for every transaction whose effect is checked again before the
/// payment's outcome is decided (funding, OPEN, proof writes) and for the close, which follows the decided outcome;
/// the terminal (verify) is always awaited to `Finalized`, and only its finalized result decides `settled`/`reprove`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Level {
    Confirmed,
    Finalized,
}
/// A transaction returned at `confirmed` whose signed bytes (`{sig}.wire`) stay in the recovery directory until the
/// background reconciler sees it finalized. Recovery after a crash is unchanged: every `.wire` without a matching
/// `.finalized` is an unknown outcome, reconciled by finalized status as before.
struct PendingTx {
    id: Option<String>,
    stage: String,
    signature: String,
    confirmed_ok: bool,
    since: Instant,
}
type Pending = Arc<Mutex<Vec<PendingTx>>>;
/// One payment in flight (admitted, not yet ended). `accounts` are the base, proof account and verifier buffer the
/// payment funds; they are recorded before the funding transaction is sent, so the lamports a payment holds are always
/// counted (see `Limits::admit_submit`).
struct Flight {
    id: String,
    accounts: Option<[Pubkey; 3]>,
}
type Flights = Arc<Mutex<Vec<Flight>>>;
/// State shared by every payment and request handler.
struct Shared {
    endpoint: String,
    funding: SigningKey,
    recovery: PathBuf,
    board: Board,
    pending: Pending,
    flights: Flights,
    verifier: Pubkey,
    /// Rent-exemption minimum per account size, refreshed after an hour.
    rent: Mutex<BTreeMap<usize, (u64, Instant)>>,
    /// The transaction-v1 feature account was read active once (a feature is never deactivated).
    v1_active: AtomicBool,
}
/// The chain transport of ONE payment. Several payments run at once, each with its own `Chain`,
/// its own fresh base key and accounts; only the funding key, the board and the recovery directory are shared.
struct Chain {
    shared: Arc<Shared>,
    endpoint: String,
    funding: SigningKey,
    recovery: PathBuf,
    board: Board,
    current: Option<String>,
    batch_no: Cell<u32>,
    pending: Pending,
    /// Start of the current lifecycle, for the optional timing log (`ASPIS_RELAYER_TIMING=1`).
    t0: Cell<Option<Instant>>,
    /// Set when the current payment's terminal finalized successfully: `settled` is then published at once and the
    /// close runs while the user is no longer waiting.
    settled_early: Cell<bool>,
}
impl Chain {
    fn new(shared: &Arc<Shared>, id: Option<String>) -> Self {
        Self {
            shared: shared.clone(),
            endpoint: shared.endpoint.clone(),
            funding: shared.funding.clone(),
            recovery: shared.recovery.clone(),
            board: shared.board.clone(),
            current: id,
            batch_no: Cell::new(0),
            pending: shared.pending.clone(),
            t0: Cell::new(None),
            settled_early: Cell::new(false),
        }
    }
}
/// Timing log (stderr, so the journal): one line per RPC call and per lifecycle mark, with the method name, the call's
/// duration, the time since the request was accepted and the payment's board id (several payments may interleave).
/// Never the endpoint, parameters, keys or peer.
fn timing_enabled() -> bool {
    std::env::var("ASPIS_RELAYER_TIMING").as_deref() == Ok("1")
}
fn timed_rpc(endpoint: &str, method: &str, params: Value, t0: Option<Instant>, id: Option<&str>) -> Result<Value, Error> {
    if !timing_enabled() {
        return rpc_call(endpoint, method, params);
    }
    let start = Instant::now();
    let out = rpc_call(endpoint, method, params);
    let since = t0.map(|t| t.elapsed().as_millis()).unwrap_or(0);
    eprintln!("timing rpc={method} ms={} at_ms={since} ok={} id={}", start.elapsed().as_millis(), out.is_ok(), id.unwrap_or("-"));
    out
}
/// Account data from one `getAccountInfo`/`getMultipleAccounts` value, if it exists and `owner` owns it.
fn owned_data(value: &Value, owner: Pubkey) -> Result<Vec<u8>, Error> {
    if value["owner"].as_str() != Some(&owner.to_string()) {
        return Err(Error::InvalidBinding);
    }
    STANDARD
        .decode(value["data"][0].as_str().ok_or(Error::Failed)?)
        .map_err(|_| Error::Failed)
}
/// Parallel `sendTransaction` calls for one stage (at most this many at once).
const SEND_WORKERS: usize = 8;
impl Chain {
    fn mark(&self, what: &str) {
        if timing_enabled() {
            let since = self.t0.get().map(|t| t.elapsed().as_millis()).unwrap_or(0);
            eprintln!("timing mark={what} at_ms={since} id={}", self.current.as_deref().unwrap_or("-"));
        }
    }
    fn plan(&self, stage: &str, n: usize) {
        if let Some(id) = &self.current {
            if let Ok(mut b) = self.board.lock() {
                if let Some(p) = b.get_mut(id) {
                    p.plan.push((stage.to_string(), n));
                }
            }
        }
    }
    fn note(&self, stage: &str, signature: &str, state: &str) {
        note_board(&self.board, self.current.as_deref(), stage, signature, state)
    }
}
fn note_board(board: &Board, id: Option<&str>, stage: &str, signature: &str, state: &str) {
    if let Some(id) = id {
        if let Ok(mut b) = board.lock() {
            if let Some(p) = b.get_mut(id) {
                match p.txs.iter_mut().find(|t| t.1 == signature) {
                    Some(t) => t.2 = state.to_string(),
                    None => p.txs.push((stage.to_string(), signature.to_string(), state.to_string())),
                }
            }
        }
    }
}
/// Background reconciliation of the transactions returned at `confirmed`: polls their statuses (one request for all
/// of them) until each is finalized, then records `{sig}.finalized` and drops `{sig}.wire`, exactly as the
/// synchronous path does. A transaction finalized with a different result from the one reported at `confirmed`
/// (a rolled-back fork) is recorded as `{sig}.mismatch` and its `.wire` kept; one not finalized within 300 s is
/// left for recovery (its `.wire` kept). Neither case changes an outcome already published: `settled` and
/// `reprove` come only from the terminal's finalized result.
fn reconcile_loop(endpoint: String, recovery: PathBuf, board: Board, pending: Pending) {
    loop {
        std::thread::sleep(Duration::from_millis(400));
        let batch: Vec<String> = match pending.lock() {
            Ok(p) if !p.is_empty() => p.iter().take(256).map(|t| t.signature.clone()).collect(),
            _ => continue,
        };
        let Ok(status) = rpc_call(
            &endpoint,
            "getSignatureStatuses",
            json!([batch, {"searchTransactionHistory": true}]),
        ) else {
            continue;
        };
        let Ok(mut p) = pending.lock() else { continue };
        for (i, signature) in batch.iter().enumerate() {
            let s = &status["value"][i];
            let Some(at) = p.iter().position(|t| &t.signature == signature) else { continue };
            if s["confirmationStatus"] == "finalized" {
                let t = p.remove(at);
                let ok = s["err"].is_null();
                if ok == t.confirmed_ok {
                    let _ = durable(&recovery.join(format!("{signature}.finalized")), s.to_string().as_bytes());
                    let _ = fs::remove_file(recovery.join(format!("{signature}.wire")));
                    note_board(&board, t.id.as_deref(), &t.stage, signature, "finalized");
                } else {
                    let _ = durable(&recovery.join(format!("{signature}.mismatch")), s.to_string().as_bytes());
                    note_board(&board, t.id.as_deref(), &t.stage, signature, "finalized-different");
                }
            } else if p[at].since.elapsed() > Duration::from_secs(300) {
                let t = p.remove(at);
                note_board(&board, t.id.as_deref(), &t.stage, signature, "unreconciled");
            }
        }
    }
}
fn rpc_call(endpoint: &str, method: &str, params: Value) -> Result<Value, Error> {
    // curl is an existing transport dependency, never installed at runtime.
    // stdin keeps RPC bodies and endpoints out of application logs.
    let mut child = Command::new("curl")
        .args([
            "--silent",
            "--show-error",
            "--fail",
            "--max-time",
            "30",
            "--noproxy",
            "*",
            "-H",
            "Content-Type: application/json",
            "--data-binary",
            "@-",
            endpoint,
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|_| Error::Failed)?;
    child
        .stdin
        .take()
        .ok_or(Error::Failed)?
        .write_all(
            json!({"jsonrpc":"2.0","id":1,"method":method,"params":params})
                .to_string()
                .as_bytes(),
        )
        .map_err(|_| Error::Failed)?;
    let out = child.wait_with_output().map_err(|_| Error::Failed)?;
    if !out.status.success() {
        return Err(Error::Failed);
    }
    let v: Value = serde_json::from_slice(&out.stdout).map_err(|_| Error::Failed)?;
    v.get("result").cloned().ok_or(Error::Failed)
}
impl Chain {
    fn rpc(&self, method: &str, params: Value) -> Result<Value, Error> {
        timed_rpc(&self.endpoint, method, params, self.t0.get(), self.current.as_deref())
    }
    fn blockhash(&self) -> Result<[u8; 32], Error> {
        let v = self.rpc("getLatestBlockhash", json!([{"commitment":"confirmed"}]))?;
        solana_program::hash::Hash::from_str(v["value"]["blockhash"].as_str().ok_or(Error::Failed)?)
            .map(|h| h.to_bytes())
            .map_err(|_| Error::Failed)
    }
    fn send(&self, wire: Vec<u8>, stage: &str, level: Level) -> Result<Finalized, Error> {
        let signature = self.submit_all(vec![wire], stage)?.remove(0);
        Ok(self.await_status(&[signature], stage, level)?.remove(0))
    }
    /// Records every transaction's signed bytes durably (`{sig}.wire`, all of them before the first is sent), then
    /// sends them, up to `SEND_WORKERS` at once, and returns their signatures in the given order without waiting for
    /// an outcome. The transactions of one call are independent (the proof writes go to fixed offsets of an account
    /// that already exists), so their order of arrival does not matter. If any send fails the call fails; the
    /// transactions already sent keep their `.wire` files, i.e. they are reconciled like any unknown outcome.
    fn submit_all(&self, wires: Vec<Vec<u8>>, stage: &str) -> Result<Vec<String>, Error> {
        let mut signatures = Vec::with_capacity(wires.len());
        let mut encoded = Vec::with_capacity(wires.len());
        for wire in &wires {
            let tx: solana_transaction_v1::versioned::VersionedTransaction =
                wincode::deserialize(wire).map_err(|_| Error::Failed)?;
            let signature = tx.signatures[0].to_string();
            durable(&self.recovery.join(format!("{signature}.wire")), wire)?;
            self.note(stage, &signature, "prepared");
            signatures.push(signature);
            encoded.push(STANDARD.encode(wire));
        }
        // Every transaction is sent even when it would fail (a rejection is then finalized and cleanup follows the
        // same unambiguous lifecycle), so the separate simulateTransaction call that used to precede the send decided
        // nothing: its result was discarded. It was removed (1 Dec 2026) to save one RPC round trip per transaction.
        let next = std::sync::atomic::AtomicUsize::new(0);
        let failed = AtomicBool::new(false);
        let (t0, id) = (self.t0.get(), self.current.as_deref());
        let (endpoint, board) = (&self.endpoint, &self.board);
        let (wire_b64, sigs) = (&encoded, &signatures);
        let (next, failed) = (&next, &failed);
        std::thread::scope(|scope| {
            for _ in 0..SEND_WORKERS.min(wire_b64.len()) {
                scope.spawn(move || loop {
                    let i = next.fetch_add(1, Ordering::SeqCst);
                    if i >= wire_b64.len() || failed.load(Ordering::SeqCst) {
                        break;
                    }
                    let sent = timed_rpc(
                        endpoint,
                        "sendTransaction",
                        json!([wire_b64[i],{"encoding":"base64","skipPreflight":true,"maxRetries":3}]),
                        t0,
                        id,
                    );
                    match sent {
                        Ok(v) if v.as_str() == Some(sigs[i].as_str()) => {
                            note_board(board, id, stage, &sigs[i], "sent")
                        }
                        _ => failed.store(true, Ordering::SeqCst),
                    }
                });
            }
        });
        if failed.load(Ordering::SeqCst) {
            return Err(Error::Failed);
        }
        Ok(signatures)
    }
    /// Waits until every signature reaches `level`, polling all of them in one status request, and returns the
    /// results in the order given. At `Finalized` the result is final and `.wire` is dropped. At `Confirmed` the
    /// result is the confirmed execution result (no error = Success); `.wire` is kept and the signature is handed
    /// to the background reconciler, which finalizes it. A caller treats a confirmed Success only as a reason to
    /// proceed, never as the payment's outcome.
    fn await_status(&self, signatures: &[String], stage: &str, level: Level) -> Result<Vec<Finalized>, Error> {
        let mut outcome: Vec<Option<Finalized>> = vec![None; signatures.len()];
        let mut confirmed = vec![false; signatures.len()];
        let start = Instant::now();
        while outcome.iter().any(Option::is_none) {
            let status = self.rpc(
                "getSignatureStatuses",
                json!([signatures,{"searchTransactionHistory":true}]),
            )?;
            for (i, signature) in signatures.iter().enumerate() {
                if outcome[i].is_some() {
                    continue;
                }
                let s = &status["value"][i];
                if s["confirmationStatus"] == "confirmed" && !confirmed[i] {
                    confirmed[i] = true;
                    self.note(stage, signature, "confirmed");
                }
                if s["confirmationStatus"] == "finalized" {
                    self.note(stage, signature, "finalized");
                    durable(
                        &self.recovery.join(format!("{signature}.finalized")),
                        s.to_string().as_bytes(),
                    )?;
                    // Finalized status is enough to reconcile this signature.
                    // Keep signed proof bytes only while their outcome is unknown.
                    fs::remove_file(self.recovery.join(format!("{signature}.wire")))
                        .map_err(|_| Error::Failed)?;
                    outcome[i] = Some(if s["err"].is_null() {
                        Finalized::Success
                    } else {
                        Finalized::Rejected
                    });
                } else if level == Level::Confirmed && s["confirmationStatus"] == "confirmed" {
                    let ok = s["err"].is_null();
                    if let Ok(mut p) = self.pending.lock() {
                        p.push(PendingTx {
                            id: self.current.clone(),
                            stage: stage.to_string(),
                            signature: signature.clone(),
                            confirmed_ok: ok,
                            since: Instant::now(),
                        });
                    } else {
                        return Err(Error::Failed);
                    }
                    outcome[i] = Some(if ok { Finalized::Success } else { Finalized::Rejected });
                }
            }
            if outcome.iter().all(Option::is_some) {
                break;
            }
            if start.elapsed() > Duration::from_secs(180) {
                return Err(Error::Failed);
            }
            std::thread::sleep(Duration::from_millis(200));
        }
        Ok(outcome.into_iter().map(|o| o.unwrap()).collect())
    }
}
impl Rpc for Chain {
    fn require_transaction_v1(&mut self) -> Result<(), Error> {
        // A feature, once active, is never deactivated, so one positive read per service run is enough.
        if self.shared.v1_active.load(Ordering::SeqCst) {
            return Ok(());
        }
        let bytes = self.read_owned(
            Pubkey::from_str("txv1aq4pp281K9um3tnPgkfX8UqtFT6wcVW3hNezGLL").unwrap(),
            Pubkey::from_str("Feature111111111111111111111111111111111111").unwrap(),
        )?;
        if bytes.len() != 9 || bytes[0] != 1 {
            return Err(Error::TransactionV1Unsupported);
        }
        self.shared.v1_active.store(true, Ordering::SeqCst);
        Ok(())
    }
    fn rent(&mut self, bytes: usize) -> Result<u64, Error> {
        // Rent-exemption minimums are cluster parameters; a cached value is reused for an hour. (If the cluster raised
        // them meanwhile, OPEN would be rejected before anything else is sent: an unknown/`reconcile` outcome with
        // nothing spent but fees, as for any failed OPEN.)
        if let Ok(cache) = self.shared.rent.lock() {
            if let Some((v, at)) = cache.get(&bytes) {
                if at.elapsed() < Duration::from_secs(3600) {
                    return Ok(*v);
                }
            }
        }
        let v = self
            .rpc("getMinimumBalanceForRentExemption", json!([bytes]))?
            .as_u64()
            .ok_or(Error::Failed)?;
        if let Ok(mut cache) = self.shared.rent.lock() {
            cache.insert(bytes, (v, Instant::now()));
        }
        Ok(v)
    }
    fn slot(&mut self) -> Result<u64, Error> {
        self.rpc("getSlot", json!([{"commitment":"confirmed"}]))?
            .as_u64()
            .ok_or(Error::Failed)
    }
    fn recent_slot(&mut self) -> Result<u64, Error> {
        self.rpc("getSlot", json!([{"commitment":"finalized"}]))?
            .as_u64()
            .ok_or(Error::Failed)
    }
    fn wait_until_slot(&mut self, slot: u64) -> Result<(), Error> {
        while self.slot()? < slot {
            std::thread::sleep(Duration::from_millis(200));
        }
        Ok(())
    }
    fn retain_plan(&mut self, instructions: &[Instruction]) -> Result<(), Error> {
        use sha2::{Digest, Sha256};
        let bytes: Vec<_> = instructions
            .iter()
            .flat_map(|i| i.accounts.iter().flat_map(|a| a.pubkey.to_bytes()))
            .collect();
        let name: String = Sha256::digest(&bytes)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        durable(&self.recovery.join(format!("{name}.accounts")), &bytes)?;
        // Preserve the public seed/owner as well as addresses: recovering a
        // seeded account must not depend on an archival RPC retaining OPEN.
        let plan: Vec<_> = instructions.iter().map(|ix| json!({
            "program": ix.program_id.to_string(),
            "accounts": ix.accounts.iter().map(|a| json!([a.pubkey.to_string(),a.is_signer,a.is_writable])).collect::<Vec<_>>(),
            "data_base64": STANDARD.encode(&ix.data),
        })).collect();
        durable(&self.recovery.join(format!("{name}.plan")), json!({
            "refund_destination": Pubkey::new_from_array(self.funding.verifying_key().to_bytes()).to_string(),
            "creates": plan,
        }).to_string().as_bytes())
    }
    fn approve_funding(
        &mut self,
        payer: Pubkey,
        _: &SelectedUpload,
        ixs: &[Instruction],
    ) -> Result<Finalized, Error> {
        if payer.to_bytes() != self.funding.verifying_key().to_bytes() {
            return Err(Error::InvalidBinding);
        }
        let message = aspis_wallet::transaction_v1::message(ixs, payer, self.blockhash()?)?;
        if message.header().num_required_signatures != 1 {
            return Err(Error::InvalidBinding);
        }
        let signature = self.funding.sign(&message.serialize()).to_bytes();
        self.batch_no.set(0);
        self.mark("fund-plan");
        self.plan("fund", 1);
        self.send(aspis_wallet::transaction_v1::wire(
            message,
            vec![signature],
        )?, "fund", Level::Confirmed)
    }
    fn execute_batch(
        &mut self,
        batches: &[Vec<Instruction>],
        signer: &SelectedUpload,
        lookup: Option<&AddressLookupTableAccount>,
    ) -> Result<Vec<Finalized>, Error> {
        let mut results = Vec::new();
        // Calls after funding: OPEN, the proof writes, the terminal, the close.
        let stage = ["upload", "upload", "verify", "close"][self.batch_no.get().min(3) as usize];
        self.batch_no.set(self.batch_no.get() + 1);
        self.mark(stage);
        self.plan(stage, batches.len());
        // The transactions of one call are independent (the proof writes go to
        // fixed offsets), so send them all, then wait for them together.
        let blockhash = self.blockhash()?;
        let wires = batches
            .iter()
            .map(|batch| submission::signed_transaction(batch, signer, blockhash, lookup))
            .collect::<Result<Vec<_>, Error>>()?;
        let signatures = self.submit_all(wires, stage)?;
        // Only the terminal decides the outcome, so only it waits for finalization (see `Level`).
        let level = if stage == "verify" { Level::Finalized } else { Level::Confirmed };
        results.extend(self.await_status(&signatures, stage, level)?);
        // The terminal's finalized success IS the payment's outcome (the close afterwards only returns rent), so
        // publish `settled` now instead of after the close.
        if stage == "verify" && !results.is_empty() && results.iter().all(|r| *r == Finalized::Success) {
            self.settled_early.set(true);
            self.mark("settled-published");
            if let (Some(id), Ok(mut b)) = (&self.current, self.board.lock()) {
                if let Some(p) = b.get_mut(id) {
                    p.outcome = Some("settled");
                }
            }
        }
        Ok(results)
    }
    /// Funding and OPEN in ONE transaction: the relayer's funding key is fee payer and first signer (the transfer to
    /// the base), the base second (its two creates and the proof tail). Same instructions, same order as the two
    /// transactions they replace, executed atomically; saves one confirmed round.
    fn fund_and_open(
        &mut self,
        payer: Pubkey,
        signer: &SelectedUpload,
        fund: &[Instruction],
        open: &[Instruction],
    ) -> Result<Finalized, Error> {
        if payer.to_bytes() != self.funding.verifying_key().to_bytes() {
            return Err(Error::InvalidBinding);
        }
        let mut ixs = fund.to_vec();
        ixs.extend_from_slice(open);
        let message = aspis_wallet::transaction_v1::message(&ixs, payer, self.blockhash()?)?;
        let keys = message.static_account_keys();
        if message.header().num_required_signatures != 2
            || keys[0].as_ref() != payer.as_ref()
            || keys[1].as_ref() != signer.base().as_ref()
        {
            return Err(Error::InvalidBinding);
        }
        let bytes = message.serialize();
        let signatures = vec![self.funding.sign(&bytes).to_bytes(), signer.sign(&bytes)];
        // Record the accounts this payment funds before the funding can land, so admission of other payments counts
        // the lamports they hold (see `Limits::admit_submit`).
        let checkpoint = Pubkey::create_with_seed(&signer.base(), signer.seed(), &self.shared.verifier)
            .map_err(|_| Error::InvalidBinding)?;
        if let (Some(id), Ok(mut flights)) = (&self.current, self.shared.flights.lock()) {
            if let Some(f) = flights.iter_mut().find(|f| &f.id == id) {
                f.accounts = Some([signer.base(), signer.address(), checkpoint]);
            }
        }
        // The next execute_batch call is the proof writes ("upload"), then the terminal, then the close.
        self.batch_no.set(1);
        self.mark("fund-open");
        self.plan("upload", 1);
        match self.send(aspis_wallet::transaction_v1::wire(message, signatures)?, "upload", Level::Confirmed)? {
            Finalized::Success => Ok(Finalized::Success),
            Finalized::Rejected => Err(Error::Failed),
        }
    }
    fn read_owned(&mut self, address: Pubkey, owner: Pubkey) -> Result<Vec<u8>, Error> {
        let v = self.rpc(
            "getAccountInfo",
            json!([address.to_string(),{"encoding":"base64","commitment":"confirmed"}]),
        )?;
        owned_data(&v["value"], owner)
    }
    /// One `getMultipleAccounts` request (same commitment, one slot) instead of one `getAccountInfo` per account; each
    /// result is checked exactly as `read_owned` checks it. A failed request fails every account.
    fn read_owned_many(&mut self, addresses: &[Pubkey], owner: Pubkey) -> Vec<Result<Vec<u8>, Error>> {
        let keys: Vec<String> = addresses.iter().map(ToString::to_string).collect();
        match self.rpc(
            "getMultipleAccounts",
            json!([keys,{"encoding":"base64","commitment":"confirmed"}]),
        ) {
            Ok(v) if v["value"].as_array().map(Vec::len) == Some(addresses.len()) => {
                (0..addresses.len()).map(|i| owned_data(&v["value"][i], owner)).collect()
            }
            _ => addresses.iter().map(|_| Err(Error::Failed)).collect(),
        }
    }
    fn balance(&mut self, address: Pubkey) -> Result<u64, Error> {
        self.rpc(
            "getBalance",
            json!([address.to_string(),{"commitment":"confirmed"}]),
        )?["value"]
            .as_u64()
            .ok_or(Error::Failed)
    }
    fn fee(&mut self, ixs: &[Instruction], payer: Pubkey) -> Result<u64, Error> {
        let message = aspis_wallet::transaction_v1::message(ixs, payer, self.blockhash()?)?;
        self.rpc(
            "getFeeForMessage",
            json!([STANDARD.encode(message.serialize()),{"commitment":"confirmed"}]),
        )?["value"]
            .as_u64()
            .ok_or(Error::Failed)
    }
}
fn read_http(stream: &mut TcpStream) -> Result<(String, Vec<u8>), Error> {
    stream
        .set_read_timeout(Some(Duration::from_secs(10)))
        .map_err(|_| Error::Failed)?;
    let mut header = Vec::new();
    while !header.ends_with(b"\r\n\r\n") {
        if header.len() >= 4096 {
            return Err(Error::Failed);
        }
        let mut b = [0];
        stream.read_exact(&mut b).map_err(|_| Error::Failed)?;
        header.push(b[0]);
    }
    let text = std::str::from_utf8(&header).map_err(|_| Error::Failed)?;
    let mut lines = text.split("\r\n");
    let first = lines.next().ok_or(Error::Failed)?.to_string();
    let mut length = None;
    for line in lines {
        if let Some((k, v)) = line.split_once(':') {
            if k.eq_ignore_ascii_case("transfer-encoding") {
                return Err(Error::Failed);
            }
            if k.eq_ignore_ascii_case("content-length") {
                if length.is_some() {
                    return Err(Error::Failed);
                }
                length = Some(v.trim().parse::<usize>().map_err(|_| Error::Failed)?);
            }
        }
    }
    let n = length.unwrap_or(0);
    if n > MAX_REQUEST_BYTES {
        return Err(Error::Failed);
    }
    let mut body = vec![0; n];
    stream.read_exact(&mut body).map_err(|_| Error::Failed)?;
    Ok((first, body))
}
fn response(stream: &mut TcpStream, code: &str, body: &[u8]) {
    let _=write!(stream,"HTTP/1.1 {code}\r\nContent-Type: application/octet-stream\r\nContent-Length: {}\r\nCache-Control: no-store\r\nConnection: close\r\n\r\n",body.len());
    let _ = stream.write_all(body);
}
fn run() -> Result<(), Error> {
    let path = std::env::args().nth(1).ok_or(Error::Failed)?;
    let config: Value = serde_json::from_slice(&fs::read(path).map_err(|_| Error::Failed)?)
        .map_err(|_| Error::Failed)?;
    let key_path = Path::new(config["funding_key_path"].as_str().ok_or(Error::Failed)?);
    if fs::metadata(key_path)
        .map_err(|_| Error::Failed)?
        .permissions()
        .mode()
        & 0o077
        != 0
    {
        return Err(Error::Failed);
    }
    let key = zeroize::Zeroizing::new(fs::read(key_path).map_err(|_| Error::Failed)?);
    let secret =
        zeroize::Zeroizing::new(<[u8; 32]>::try_from(key.as_slice()).map_err(|_| Error::Failed)?);
    let funding = SigningKey::from_bytes(&secret);
    let funding_public = Pubkey::new_from_array(funding.verifying_key().to_bytes());
    let payout_key = match config.get("payout_account").and_then(Value::as_str) {
        Some(s) => Pubkey::from_str(s).map_err(|_| Error::Failed)?,
        None => funding_public,
    };
    let fee_rows: Value = config
        .get("fee_table")
        .cloned()
        .unwrap_or_else(|| json!([[77, 2, 2]]));
    let table = FeeTable {
        payout: payout_key.to_bytes(),
        assets: fee_rows
            .as_array()
            .ok_or(Error::Failed)?
            .iter()
            .map(|r| {
                Ok((
                    u32::try_from(r[0].as_u64().ok_or(Error::Failed)?)
                        .map_err(|_| Error::Failed)?,
                    u32::try_from(r[1].as_u64().ok_or(Error::Failed)?)
                        .map_err(|_| Error::Failed)?,
                    u32::try_from(r[2].as_u64().ok_or(Error::Failed)?)
                        .map_err(|_| Error::Failed)?,
                ))
            })
            .collect::<Result<_, Error>>()?,
    };
    for row in &table.assets {
        table.fee(row.0, false)?;
    }
    let published = json!({
        "payout_account": payout_key.to_string(),
        "fee_table": fee_rows
    })
    .to_string();
    let d = Deployment {
        pool: pk(&config["pool"])?,
        mint: match config.get("mint").and_then(Value::as_str) {
            Some(s) => Pubkey::from_str(s).map_err(|_| Error::Failed)?,
            None => aspis_wallet::native::NATIVE_ASSET_MINT,
        },
        registry_program: pk(&config["registry_program"])?,
        verifier: pk(&config["verifier"])?,
        token_program: match config.get("token_program").and_then(Value::as_str) {
            Some(s) => Pubkey::from_str(s).map_err(|_| Error::Failed)?,
            None => aspis_wallet::native::NATIVE_TOKEN_PROGRAM_ID,
        },
    };
    let recovery = PathBuf::from(config["recovery_directory"].as_str().ok_or(Error::Failed)?);
    if fs::metadata(&recovery)
        .map_err(|_| Error::Failed)?
        .permissions()
        .mode()
        & 0o077
        != 0
    {
        return Err(Error::Failed);
    }
    let board: Board = Arc::new(Mutex::new(BTreeMap::new()));
    let pending: Pending = Arc::new(Mutex::new(Vec::new()));
    let endpoint: String = config["rpc_url"].as_str().ok_or(Error::Failed)?.into();
    {
        let (endpoint, recovery, board, pending) = (endpoint.clone(), recovery.clone(), board.clone(), pending.clone());
        std::thread::spawn(move || reconcile_loop(endpoint, recovery, board, pending));
    }
    let shared = Arc::new(Shared {
        endpoint,
        funding,
        recovery,
        board,
        pending,
        flights: Arc::new(Mutex::new(Vec::new())),
        verifier: d.verifier,
        rent: Mutex::new(BTreeMap::new()),
        v1_active: AtomicBool::new(false),
    });
    let listener = TcpListener::bind(config["listen"].as_str().ok_or(Error::Failed)?)
        .map_err(|_| Error::Failed)?;
    // Payments in flight at once (default 1). Each needs its own proof-buffer rent and reserve from the funding key
    // while it runs; admission refuses (503 busy) when the funding key cannot cover one more.
    let max_in_flight = match config.get("max_in_flight") {
        None => 1,
        Some(v) => usize::try_from(v.as_u64().ok_or(Error::Failed)?).map_err(|_| Error::Failed)?.clamp(1, 8),
    };
    let ctx = Arc::new(Ctx {
        limits: Limits::from_config(&config["limits"])?,
        table,
        d,
        upload: pk(&config["upload_program"])?,
        funding_public,
        published,
        shared,
        max_in_flight,
    });
    for incoming in listener.incoming() {
        let Ok(stream) = incoming else { continue };
        // No peer address/time is written. HTTP necessarily sees both.
        let ctx = ctx.clone();
        std::thread::spawn(move || handle(stream, ctx));
    }
    Ok(())
}
/// The reserve each relayed payment's base receives on top of the two accounts' rent (fees of writes, terminal, close).
const RESERVE: u64 = 5_000_000;
/// Global admission limits for the spending endpoints (devnet demo). Counts reset every hour. The spend cap compares the
/// lamports the relayer controls (the funding key plus what in-flight payments hold in their own accounts, read in one
/// request at one slot) with the same quantity at the start of the hour, so lamports parked in a running payment's
/// proof buffer are not counted as spent, while fees, marker rent and anything not returned are. Per-IP limits are
/// applied by the front proxy, which is the only route to this service (it listens on loopback).
struct Limits {
    submit_per_hour: u32,
    spend_lamports_per_hour: u64,
    window: Mutex<LimitWindow>,
}
struct LimitWindow {
    start: Instant,
    start_total: Option<u64>,
    submits: u32,
}
/// One snapshot (one `getMultipleAccounts`, confirmed): the funding key's lamports, the lamports in-flight payments
/// hold in their funded accounts, and what in-flight payments may still draw from the funding key (per payment, `need`
/// minus what its accounts hold; a payment whose funding has not landed counts in full).
fn snapshot(endpoint: &str, funding: Pubkey, flights: &[Flight], need: u64) -> Result<(u64, u64, u64), &'static str> {
    let mut keys = vec![funding.to_string()];
    for f in flights {
        if let Some(a) = &f.accounts {
            keys.extend(a.iter().map(ToString::to_string));
        }
    }
    let v = rpc_call(endpoint, "getMultipleAccounts", json!([keys, {"commitment": "confirmed", "encoding": "base64", "dataSlice": {"offset": 0, "length": 0}}]))
        .map_err(|_| "balance unavailable")?;
    let values = v["value"].as_array().filter(|a| a.len() == keys.len()).ok_or("balance unavailable")?;
    let lamports = |i: usize| if values[i].is_null() { Some(0) } else { values[i]["lamports"].as_u64() };
    let funding_balance = lamports(0).ok_or("balance unavailable")?;
    let (mut held, mut outstanding, mut at) = (0u64, 0u64, 1usize);
    for f in flights {
        let mut h = 0u64;
        if f.accounts.is_some() {
            for i in at..at + 3 {
                h = h.saturating_add(lamports(i).ok_or("balance unavailable")?);
            }
            at += 3;
        }
        held = held.saturating_add(h);
        outstanding = outstanding.saturating_add(need.saturating_sub(h));
    }
    Ok((funding_balance, held, outstanding))
}
impl Limits {
    fn from_config(v: &Value) -> Result<Self, Error> {
        let n = |k: &str| v[k].as_u64().ok_or(Error::Failed);
        Ok(Self {
            submit_per_hour: u32::try_from(n("submit_per_hour")?).map_err(|_| Error::Failed)?,
            spend_lamports_per_hour: n("spend_lamports_per_hour")?,
            window: Mutex::new(LimitWindow { start: Instant::now(), start_total: None, submits: 0 }),
        })
    }
    /// Admits one payment submission or names the limit that refuses it. Fails closed if the balances cannot be read.
    /// `slot` = (payment id, the lamports one payment draws, the most payments in flight): the payment is
    /// registered in flight (released by `lifecycle`) only if the funding key can cover it on top of every in-flight
    /// payment's remaining draw; otherwise "busy".
    fn admit(&self, shared: &Shared, slot: (&str, u64, usize)) -> Result<(), &'static str> {
        let funding = Pubkey::new_from_array(shared.funding.verifying_key().to_bytes());
        let mut flights = shared.flights.lock().map_err(|_| "limit")?;
        let mut w = self.window.lock().map_err(|_| "limit")?;
        if w.start.elapsed() >= Duration::from_secs(3600) {
            *w = LimitWindow { start: Instant::now(), start_total: None, submits: 0 };
        }
        if w.submits >= self.submit_per_hour {
            return Err("rate limit");
        }
        let (id, need, max) = slot;
        if flights.len() >= max {
            return Err("busy");
        }
        let (funding_balance, held, outstanding) = snapshot(&shared.endpoint, funding, &flights, need)?;
        let total = funding_balance.saturating_add(held);
        let start = *w.start_total.get_or_insert(total);
        if start.saturating_sub(total) >= self.spend_lamports_per_hour {
            return Err("spend limit");
        }
        if funding_balance < outstanding.saturating_add(need) {
            return Err("busy");
        }
        flights.push(Flight { id: id.to_string(), accounts: None });
        w.submits += 1;
        Ok(())
    }
}
struct Ctx {
    limits: Limits,
    table: FeeTable,
    d: Deployment,
    upload: Pubkey,
    funding_public: Pubkey,
    published: String,
    shared: Arc<Shared>,
    max_in_flight: usize,
}
fn json_response(stream: &mut TcpStream, code: &str, body: &[u8]) {
    let _=write!(stream,"HTTP/1.1 {code}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nCache-Control: no-store\r\nConnection: close\r\n\r\n",body.len());
    let _ = stream.write_all(body);
}
/// Runs one publication to its outcome, recording progress under `id`, with its own `Chain` (several run at once).
/// Preflight refusal and finalized rejection are `reprove`; any other error is `reconcile` (never a retry signal).
/// The payment was registered in flight by admission; it is released here.
fn lifecycle(ctx: &Ctx, id: &str, request: PublicationRequest) -> &'static str {
    let mut chain = Chain::new(&ctx.shared, Some(id.to_string()));
    let mut retain = Retain(ctx.shared.recovery.clone());
    chain.t0.set(Some(Instant::now()));
    chain.mark("preflight-begin");
    // The output-lane check runs once, here; `submit_preflighted` does not repeat it (see `PublicationRequest`).
    let outcome = match request.preflight(&mut chain, &ctx.table, &ctx.d) {
        Err(_) => "reprove",
        Ok(checked) => {
            chain.mark("submit-begin");
            match request.submit_preflighted(checked, &mut chain, &mut retain, &ctx.table, &ctx.d, ctx.upload, ctx.funding_public, RESERVE) {
                Ok(Finalized::Success) => "settled",
                Ok(Finalized::Rejected) => "reprove",
                Err(_) => "reconcile",
            }
        }
    };
    // Once the terminal finalized successfully, the payment is settled whatever happens to the close (its rent stays
    // in accounts the retained base controls, and its signed bytes stay for recovery).
    let outcome = if chain.settled_early.get() {
        if outcome != "settled" {
            chain.mark("close-unfinished-after-settled");
        }
        "settled"
    } else {
        outcome
    };
    chain.mark(outcome);
    if let Ok(mut b) = ctx.shared.board.lock() {
        if let Some(p) = b.get_mut(id) {
            p.outcome = Some(outcome);
        }
    }
    // Released after the close: from here the payment's accounts are empty, or (close unfinished) their lamports are
    // no longer counted as held, which only makes the spend cap stricter.
    if let Ok(mut flights) = ctx.shared.flights.lock() {
        flights.retain(|f| f.id != id);
    }
    outcome
}
/// The lamports one relayed payment draws from the funding key while it runs: both accounts' rent, the base's reserve
/// and a margin for the funding transaction's fee.
fn payment_need(shared: &Arc<Shared>) -> Result<u64, Error> {
    let mut chain = Chain::new(shared, None);
    chain
        .rent(aspis_wallet::relayer::PROOF_BYTES)?
        .checked_add(chain.rent(1768)?)
        .and_then(|v| v.checked_add(RESERVE + 1_000_000))
        .ok_or(Error::Failed)
}
fn handle(mut stream: TcpStream, ctx: Arc<Ctx>) {
    let result = read_http(&mut stream);
    match result {
        Ok((first, body)) if first == "GET /fees HTTP/1.1" && body.is_empty() => {
            response(&mut stream, "200 OK", ctx.published.as_bytes())
        }
        Ok((first, body))
            if body.is_empty() && first.starts_with("GET /status/") && first.ends_with(" HTTP/1.1") =>
        {
            let id = &first["GET /status/".len()..first.len() - " HTTP/1.1".len()];
            let found = ctx.shared.board.lock().ok().and_then(|b| {
                b.get(id).map(|p| {
                    json!({
                        "plan": p.plan.iter().map(|(s, n)| json!({"stage": s, "n": n})).collect::<Vec<_>>(),
                        "txs": p.txs.iter().map(|(s, g, st)| json!({"stage": s, "sig": g, "state": st})).collect::<Vec<_>>(),
                        "outcome": p.outcome,
                    })
                })
            });
            match found {
                Some(v) => json_response(&mut stream, "200 OK", v.to_string().as_bytes()),
                None => json_response(&mut stream, "404 Not Found", b"{}"),
            }
        }
        Ok((first, body)) if first == "POST /submit HTTP/1.1" || first == "POST /submit/async HTTP/1.1" => {
            let request = match PublicationRequest::decode(&body) {
                Ok(r) => r,
                Err(_) => {
                    response(&mut stream, "400 Bad Request", b"refused");
                    return;
                }
            };
            let mut raw = [0u8; 8];
            if getrandom::fill(&mut raw).is_err() {
                response(&mut stream, "503 Service Unavailable", b"reconcile");
                return;
            }
            let id: String = raw.iter().map(|b| format!("{b:02x}")).collect();
            let Ok(need) = payment_need(&ctx.shared) else {
                response(&mut stream, "503 Service Unavailable", b"busy");
                return;
            };
            match ctx.limits.admit(&ctx.shared, (&id, need, ctx.max_in_flight)) {
                Ok(()) => {}
                Err("busy") => {
                    response(&mut stream, "503 Service Unavailable", b"busy");
                    return;
                }
                Err(why) => {
                    response(&mut stream, "429 Too Many Requests", why.as_bytes());
                    return;
                }
            }
            if let Ok(mut b) = ctx.shared.board.lock() {
                b.insert(id.clone(), Progress::default());
            }
            if first == "POST /submit/async HTTP/1.1" {
                // The id is returned at once; the lifecycle continues and is read through GET /status/{id}.
                json_response(&mut stream, "200 OK", json!({"id": id}).to_string().as_bytes());
                let _ = lifecycle(&ctx, &id, request);
            } else {
                match lifecycle(&ctx, &id, request) {
                    "settled" => response(&mut stream, "200 OK", b"finalized"),
                    "reprove" => response(&mut stream, "409 Conflict", b"reprove"),
                    _ => response(&mut stream, "503 Service Unavailable", b"reconcile"),
                }
            }
        }
        _ => response(&mut stream, "400 Bad Request", b"refused"),
    }
}
fn main() {
    aspis_wallet::install_silent_panic_hook();
    if run().is_err() {
        eprintln!("relayer stopped; retain recovery directory");
        std::process::exit(1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Sends `header_len` as the Content-Length and `sent` body bytes from a client thread; returns what
    /// `read_http` makes of it on the server side of a loopback connection.
    fn read_with(header_len: usize, sent: usize) -> Result<(String, Vec<u8>), Error> {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let client = std::thread::spawn(move || {
            let mut s = TcpStream::connect(addr).unwrap();
            let head = format!("POST /submit HTTP/1.1\r\nContent-Length: {header_len}\r\n\r\n");
            let _ = s.write_all(head.as_bytes());
            let _ = s.write_all(&vec![7u8; sent]);
            let _ = s.flush();
            // keep the socket open until the reader is done
            std::thread::sleep(Duration::from_millis(300));
        });
        let (mut server, _) = listener.accept().unwrap();
        let out = read_http(&mut server);
        client.join().unwrap();
        out
    }

    #[test]
    fn request_reader_accepts_canonical_bodies_and_refuses_larger() {
        let (first, body) = read_with(MAX_REQUEST_BYTES, MAX_REQUEST_BYTES).unwrap();
        assert!(first.starts_with("POST /submit"));
        assert_eq!(body.len(), MAX_REQUEST_BYTES);
        assert_eq!(MAX_REQUEST_BYTES, 58_259);
        let withdrawal = MAX_REQUEST_BYTES - aspis_pq_notes::RECIPIENT_ENVELOPE_BYTES;
        assert_eq!(withdrawal, 57_027);
        assert_eq!(read_with(withdrawal, withdrawal).unwrap().1.len(), withdrawal);
        assert!(read_with(MAX_REQUEST_BYTES + 1, MAX_REQUEST_BYTES + 1).is_err());
    }
}
