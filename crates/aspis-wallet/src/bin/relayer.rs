//! Small sequential HTTP relay. No access log, wallet ID, or per-payment quote.
//! TLS termination may be provided by an operator; it also observes peer/time.
use aspis_wallet::{
    relayer::{FeeTable, PublicationRequest},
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
    fs,
    io::{Read, Write},
    net::{TcpListener, TcpStream},
    os::unix::fs::{OpenOptionsExt, PermissionsExt},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    str::FromStr,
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
struct Chain {
    endpoint: String,
    funding: SigningKey,
    recovery: PathBuf,
}
impl Chain {
    fn rpc(&self, method: &str, params: Value) -> Result<Value, Error> {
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
                &self.endpoint,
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
    fn blockhash(&self) -> Result<[u8; 32], Error> {
        let v = self.rpc("getLatestBlockhash", json!([{"commitment":"confirmed"}]))?;
        solana_program::hash::Hash::from_str(v["value"]["blockhash"].as_str().ok_or(Error::Failed)?)
            .map(|h| h.to_bytes())
            .map_err(|_| Error::Failed)
    }
    fn send(&self, wire: Vec<u8>) -> Result<Finalized, Error> {
        let tx: solana_transaction_v1::versioned::VersionedTransaction =
            wincode::deserialize(&wire).map_err(|_| Error::Failed)?;
        let signature = tx.signatures[0].to_string();
        durable(&self.recovery.join(format!("{signature}.wire")), &wire)?;
        let encoded = STANDARD.encode(&wire);
        // A rejected simulation has published nothing, but send it so rejection
        // is finalized and cleanup can follow the same unambiguous lifecycle.
        let _simulation = self.rpc(
            "simulateTransaction",
            json!([encoded,{"encoding":"base64","sigVerify":true,"commitment":"confirmed"}]),
        )?;
        let sent = self.rpc(
            "sendTransaction",
            json!([encoded,{"encoding":"base64","skipPreflight":true,"maxRetries":3}]),
        )?;
        if sent.as_str() != Some(&signature) {
            return Err(Error::Failed);
        }
        let start = Instant::now();
        loop {
            let status = self.rpc(
                "getSignatureStatuses",
                json!([[signature],{"searchTransactionHistory":true}]),
            )?;
            let s = &status["value"][0];
            if s["confirmationStatus"] == "finalized" {
                durable(
                    &self.recovery.join(format!("{signature}.finalized")),
                    s.to_string().as_bytes(),
                )?;
                // Finalized status is enough to reconcile this signature.
                // Keep signed proof bytes only while their outcome is unknown.
                fs::remove_file(self.recovery.join(format!("{signature}.wire")))
                    .map_err(|_| Error::Failed)?;
                return Ok(if s["err"].is_null() {
                    Finalized::Success
                } else {
                    Finalized::Rejected
                });
            }
            if start.elapsed() > Duration::from_secs(180) {
                return Err(Error::Failed);
            }
            std::thread::sleep(Duration::from_millis(200));
        }
    }
}
impl Rpc for Chain {
    fn require_transaction_v1(&mut self) -> Result<(), Error> {
        let bytes = self.read_owned(
            Pubkey::from_str("txv1aq4pp281K9um3tnPgkfX8UqtFT6wcVW3hNezGLL").unwrap(),
            Pubkey::from_str("Feature111111111111111111111111111111111111").unwrap(),
        )?;
        if bytes.len() != 9 || bytes[0] != 1 {
            return Err(Error::TransactionV1Unsupported);
        }
        Ok(())
    }
    fn rent(&mut self, bytes: usize) -> Result<u64, Error> {
        self.rpc("getMinimumBalanceForRentExemption", json!([bytes]))?
            .as_u64()
            .ok_or(Error::Failed)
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
        self.send(aspis_wallet::transaction_v1::wire(
            message,
            vec![signature],
        )?)
    }
    fn execute_batch(
        &mut self,
        batches: &[Vec<Instruction>],
        signer: &SelectedUpload,
        lookup: Option<&AddressLookupTableAccount>,
    ) -> Result<Vec<Finalized>, Error> {
        let mut results = Vec::new();
        for batch in batches {
            results.push(self.send(submission::signed_transaction(
                batch,
                signer,
                self.blockhash()?,
                lookup,
            )?)?);
        }
        Ok(results)
    }
    fn read_owned(&mut self, address: Pubkey, owner: Pubkey) -> Result<Vec<u8>, Error> {
        let v = self.rpc(
            "getAccountInfo",
            json!([address.to_string(),{"encoding":"base64","commitment":"finalized"}]),
        )?;
        if v["value"]["owner"].as_str() != Some(&owner.to_string()) {
            return Err(Error::InvalidBinding);
        }
        STANDARD
            .decode(v["value"]["data"][0].as_str().ok_or(Error::Failed)?)
            .map_err(|_| Error::Failed)
    }
    fn balance(&mut self, address: Pubkey) -> Result<u64, Error> {
        self.rpc(
            "getBalance",
            json!([address.to_string(),{"commitment":"finalized"}]),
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
    if n > 57200 {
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
    let table = FeeTable {
        payout: pk(&config["payout_token_account"])?.to_bytes(),
        assets: config["fee_table"]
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
    let published=json!({"payout_token_account":config["payout_token_account"],"fee_table":config["fee_table"]}).to_string();
    let d = Deployment {
        pool: pk(&config["pool"])?,
        mint: pk(&config["mint"])?,
        registry_program: pk(&config["registry_program"])?,
        verifier: pk(&config["verifier"])?,
        token_program: pk(&config["token_program"])?,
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
    let mut retain = Retain(recovery.clone());
    let mut chain = Chain {
        endpoint: config["rpc_url"].as_str().ok_or(Error::Failed)?.into(),
        funding,
        recovery,
    };
    let listener = TcpListener::bind(config["listen"].as_str().ok_or(Error::Failed)?)
        .map_err(|_| Error::Failed)?;
    for incoming in listener.incoming() {
        let Ok(mut stream) = incoming else { continue };
        // No peer address/time is written. HTTP necessarily sees both.
        let result = read_http(&mut stream);
        match result {
            Ok((first, body)) if first == "GET /fees HTTP/1.1" && body.is_empty() => {
                response(&mut stream, "200 OK", published.as_bytes())
            }
            Ok((first, body)) if first == "POST /submit HTTP/1.1" => {
                let request = match PublicationRequest::decode(&body) {
                    Ok(r) => r,
                    Err(_) => {
                        response(&mut stream, "400 Bad Request", b"refused");
                        continue;
                    }
                };
                if request.preflight(&mut chain, &table, &d).is_err() {
                    response(&mut stream, "409 Conflict", b"reprove");
                    continue;
                }
                let result = request.submit(
                    &mut chain,
                    &mut retain,
                    &table,
                    &d,
                    pk(&config["upload_program"])?,
                    funding_public,
                    5_000_000,
                );
                match result {
                    Ok(Finalized::Success) => response(&mut stream, "200 OK", b"finalized"),
                    Ok(Finalized::Rejected) => response(&mut stream, "409 Conflict", b"reprove"),
                    // Errors may include an unknown submitted outcome. Never
                    // tell a wallet to retry until recovery reconciles it.
                    Err(_) => response(&mut stream, "503 Service Unavailable", b"reconcile"),
                }
            }
            _ => response(&mut stream, "400 Bad Request", b"refused"),
        }
    }
    Ok(())
}
fn main() {
    aspis_wallet::install_silent_panic_hook();
    if run().is_err() {
        eprintln!("relayer stopped; retain recovery directory");
        std::process::exit(1)
    }
}
