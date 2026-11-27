//! Status: target not yet established. DEVNET-A2 effect adapter; all errors are URL-redacted.
use aspis_wallet::{
    submission::{signed_transaction, Finalized, Rpc},
    upload::{RetainBase, SelectedUpload},
    Error,
};
use base64::{engine::general_purpose::STANDARD, Engine};
use serde_json::{json, Value};
use solana_program::{
    hash::Hash, instruction::Instruction, message::AddressLookupTableAccount, pubkey::Pubkey,
};
use std::{
    io::{BufRead, BufReader, Write},
    process::{Child, ChildStdin, ChildStdout, Command, Stdio},
    str::FromStr,
};
pub fn hex(b: &[u8]) -> String {
    b.iter().map(|b| format!("{b:02x}")).collect()
}
pub fn unhex(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}
pub fn pk(v: &Value) -> Pubkey {
    Pubkey::from_str(v.as_str().unwrap()).unwrap()
}
pub fn ji(i: &Instruction) -> Value {
    json!({"program":i.program_id.to_string(),"accounts":i.accounts.iter().map(|a|json!([a.pubkey.to_string(),a.is_signer,a.is_writable])).collect::<Vec<_>>(),"data":hex(&i.data)})
}
pub struct Bridge {
    session_number: u32,
    _child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
}
impl Bridge {
    pub fn new(
        python: &str,
        script: &str,
        private: &str,
        records: &str,
        payer: &str,
        plan: bool,
    ) -> Self {
        let mut child = Command::new(python)
            .args([
                script,
                private,
                records,
                payer,
                if plan { "plan" } else { "run" },
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        Self {
            session_number: 0,
            input: child.stdin.take().unwrap(),
            output: BufReader::new(child.stdout.take().unwrap()),
            _child: child,
        }
    }
    pub fn call(&mut self, q: Value) -> Result<Value, Error> {
        writeln!(self.input, "{q}").map_err(|_| Error::Failed)?;
        self.input.flush().map_err(|_| Error::Failed)?;
        let mut line = String::new();
        self.output
            .read_line(&mut line)
            .map_err(|_| Error::Failed)?;
        let v: Value = serde_json::from_str(&line).map_err(|_| Error::Failed)?;
        if let Some(e) = v.get("error") {
            eprintln!("local adapter: {e}");
            return Err(Error::Failed);
        }
        v.get("ok").cloned().ok_or(Error::Failed)
    }
    pub fn rpc(&mut self, method: &str, params: Value) -> Result<Value, Error> {
        self.call(json!({"op":"rpc","method":method,"params":params}))
    }
    pub fn named(
        &mut self,
        label: &str,
        instructions: &[Instruction],
        keys: &[&str],
    ) -> Result<Finalized, Error> {
        let v=self.call(json!({"op":"named","label":label,"instructions":instructions.iter().map(ji).collect::<Vec<_>>(),"keys":keys}))?;
        status(&v)
    }
    pub fn account(&mut self, address: Pubkey, owner: Pubkey) -> Result<Vec<u8>, Error> {
        let a = self.rpc(
            "getAccountInfo",
            json!([address.to_string(),{"encoding":"base64","commitment":"finalized"}]),
        )?;
        let value = &a["value"];
        if value["owner"].as_str() != Some(&owner.to_string()) {
            return Err(Error::InvalidBinding);
        }
        let data = STANDARD
            .decode(value["data"][0].as_str().ok_or(Error::Failed)?)
            .map_err(|_| Error::Failed)?;
        if data.len() > 1_000_000 {
            return Err(Error::Failed);
        }
        Ok(data)
    }
}
fn status(v: &Value) -> Result<Finalized, Error> {
    match v.as_str() {
        Some("Success") => Ok(Finalized::Success),
        Some("Rejected") => Ok(Finalized::Rejected),
        _ => Err(Error::Failed),
    }
}
impl RetainBase for Bridge {
    fn retain(&mut self, public: Pubkey, secret: &[u8; 32]) -> Result<(), Error> {
        self.call(json!({"op":"retain","public":public.to_string(),"secret":hex(secret)}))?;
        Ok(())
    }
}
impl Rpc for Bridge {
    fn approve_payment(&mut self, request: &[u8], allowance: u64, calls: u32) -> Result<(), Error> {
        self.session_number += 1;
        self.call(json!({"op":"approve_session","number":self.session_number,"request":hex(request),"allowance":allowance,"calls":calls}))?;
        Ok(())
    }
    fn fund_authorized(
        &mut self,
        payer: Pubkey,
        signer: &SelectedUpload,
        instructions: &[Instruction],
    ) -> Result<Finalized, Error> {
        self.open(payer, signer, instructions)
    }

    fn require_transaction_v1(&mut self) -> Result<(), Error> {
        let a = self.rpc("getAccountInfo", json!(["txv1aq4pp281K9um3tnPgkfX8UqtFT6wcVW3hNezGLL", {"encoding":"base64","commitment":"finalized"}]))?;
        let v = &a["value"];
        if v["owner"] != "Feature111111111111111111111111111111111111" {
            return Err(Error::TransactionV1Unsupported);
        }
        let data = STANDARD
            .decode(
                v["data"][0]
                    .as_str()
                    .ok_or(Error::TransactionV1Unsupported)?,
            )
            .map_err(|_| Error::TransactionV1Unsupported)?;
        if data.len() != 9 || data[0] != 1 {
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
        self.call(json!({"op":"wait","slot":slot}))?;
        Ok(())
    }
    fn retain_plan(&mut self, instructions: &[Instruction]) -> Result<(), Error> {
        self.call(json!({"op":"retain_plan","instructions":instructions.iter().map(ji).collect::<Vec<_>>()}))?;
        Ok(())
    }
    fn approve_funding(
        &mut self,
        payer: Pubkey,
        signer: &SelectedUpload,
        instructions: &[Instruction],
    ) -> Result<Finalized, Error> {
        self.open(payer, signer, instructions)
    }

    fn execute_batch(
        &mut self,
        batches: &[Vec<Instruction>],
        signer: &SelectedUpload,
        lookup: Option<&AddressLookupTableAccount>,
    ) -> Result<Vec<Finalized>, Error> {
        // One blockhash for the whole batch: every transaction is signed first, then all are
        // submitted without waiting for one another (the proof writes are disjoint).
        let h = self.rpc("getLatestBlockhash", json!([{"commitment":"confirmed"}]))?;
        let hash = Hash::from_str(h["value"]["blockhash"].as_str().ok_or(Error::Failed)?)
            .map_err(|_| Error::Failed)?
            .to_bytes();
        let wires = batches
            .iter()
            .map(|ixs| signed_transaction(ixs, signer, hash, lookup).map(|w| hex(&w)))
            .collect::<Result<Vec<_>, _>>()?;
        let signatures = wires
            .iter()
            .map(|w| wire_signature(w))
            .collect::<Result<Vec<_>, _>>()?;
        let r = self.call(json!({"op":"batch","signatures":signatures,"wires":wires,"negative":false}))?;
        let values = r.as_array().ok_or(Error::Failed)?;
        if values.len() != batches.len() {
            return Err(Error::Failed);
        }
        let mut results = Vec::new();
        for value in values {
            let result = status(value)?;
            if result != Finalized::Success {
                return Err(Error::Failed);
            }
            results.push(result);
        }
        Ok(results)
    }
    fn read_owned(&mut self, a: Pubkey, o: Pubkey) -> Result<Vec<u8>, Error> {
        self.account(a, o)
    }
    fn balance(&mut self, a: Pubkey) -> Result<u64, Error> {
        self.rpc(
            "getBalance",
            json!([a.to_string(),{"commitment":"finalized"}]),
        )?["value"]
            .as_u64()
            .ok_or(Error::Failed)
    }
    fn fee(&mut self, ixs: &[Instruction], payer: Pubkey) -> Result<u64, Error> {
        let h = self.rpc("getLatestBlockhash", json!([{"commitment":"confirmed"}]))?;
        let hash = Hash::from_str(h["value"]["blockhash"].as_str().ok_or(Error::Failed)?)
            .map_err(|_| Error::Failed)?;
        let m = aspis_wallet::transaction_v1::message(ixs, payer, hash.to_bytes())?;
        self.rpc(
            "getFeeForMessage",
            json!([STANDARD.encode(m.serialize()),{"commitment":"confirmed"}]),
        )?["value"]
            .as_u64()
            .ok_or(Error::Failed)
    }
}

fn wire_signature(w: &str) -> Result<String, Error> {
    let tx: solana_transaction_v1::versioned::VersionedTransaction =
        wincode::deserialize(&unhex(w)).map_err(|_| Error::TransactionV1Compile)?;
    Ok(tx.signatures[0].to_string())
}
impl Bridge {
    fn open(
        &mut self,
        payer: Pubkey,
        signer: &SelectedUpload,
        instructions: &[Instruction],
    ) -> Result<Finalized, Error> {
        let h = self.rpc("getLatestBlockhash", json!([{"commitment":"confirmed"}]))?;
        let hash = Hash::from_str(h["value"]["blockhash"].as_str().ok_or(Error::Failed)?)
            .map_err(|_| Error::Failed)?
            .to_bytes();
        let m = aspis_wallet::transaction_v1::message(instructions, payer, hash)?;
        if m.header().num_required_signatures != 2
            || m.static_account_keys()[0].as_ref() != payer.as_ref()
            || m.static_account_keys()[1].as_ref() != signer.base().as_ref()
        {
            return Err(Error::InvalidBinding);
        }
        let bytes = m.serialize();
        // Sole user-key signing operation of this payment. The session base
        // signs the exact same OPEN message; subsequent messages use it alone.
        let sig = self.call(json!({"op":"sign_payment_open","message":hex(&bytes)}))?;
        let user: [u8; 64] = unhex(sig.as_str().ok_or(Error::Failed)?)
            .try_into()
            .map_err(|_| Error::Failed)?;
        let wire = aspis_wallet::transaction_v1::wire(m, vec![user, signer.sign(&bytes)])?;
        let signature = wire_signature(&hex(&wire))?;
        let results = self.call(json!({"op":"batch","wires":[hex(&wire)],"signatures":[signature],"label":"payment-open"}))?;
        status(&results[0])
    }
}
