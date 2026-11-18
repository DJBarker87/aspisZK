//! Status: target not yet established. DEVNET-A2 effect adapter; all errors are URL-redacted.
use aspis_wallet::{
    submission::{signed_transaction, Finalized, Rpc},
    upload::{RetainBase, SelectedUpload},
    Error,
};
use base64::{engine::general_purpose::STANDARD, Engine};
use serde_json::{json, Value};
use solana_program::{
    hash::Hash,
    instruction::Instruction,
    message::{AddressLookupTableAccount, Message},
    pubkey::Pubkey,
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
    pub fn new(python: &str, script: &str, private: &str, records: &str, payer: &str, plan: bool) -> Self {
        let mut child = Command::new(python)
            .args([script, private, records, payer, if plan { "plan" } else { "run" }])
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
    fn retain_call(
        &mut self,
        public: Pubkey,
        secret: &[u8; 32],
        seeds: &[[u8; 32]; 8],
        keys: &[[u8; 32]; 8],
    ) -> Result<(), Error> {
        self.retain(public, secret)?;
        self.call(json!({"op":"retain_candidates","public":public.to_string(),"seeds":seeds.iter().map(|s|hex(s)).collect::<Vec<_>>(),"keys":keys.iter().map(|s|hex(s)).collect::<Vec<_>>()}))?;
        Ok(())
    }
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
        _payer: Pubkey,
        signer: &SelectedUpload,
        instructions: &[Instruction],
    ) -> Result<Finalized, Error> {
        let base = format!("base-{}", signer.base());
        self.named(
            &format!("session-funding-{}", signer.base()),
            instructions,
            &["payer", &base],
        )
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
        _payer: Pubkey,
        signer: &SelectedUpload,
        instructions: &[Instruction],
    ) -> Result<Finalized, Error> {
        let base = format!("base-{}", signer.base());
        self.named("payment-approval", instructions, &["payer", &base])
    }
    fn execute_batch(
        &mut self,
        batches: &[Vec<Instruction>],
        signer: &SelectedUpload,
        lookup: Option<&AddressLookupTableAccount>,
    ) -> Result<Vec<Finalized>, Error> {
        let mut results = Vec::new();
        for instructions in batches {
            // Finalization is sequential, so refresh the blockhash for each
            // transaction rather than aging an entire proof-upload batch.
            let h = self.rpc("getLatestBlockhash", json!([{"commitment":"confirmed"}]))?;
            let hash = Hash::from_str(h["value"]["blockhash"].as_str().ok_or(Error::Failed)?)
                .map_err(|_| Error::Failed)?.to_bytes();
            let wire = signed_transaction(instructions, signer, hash, lookup)?;
            let r = self.call(json!({"op":"batch","wires":[hex(&wire)],"negative":false}))?;
            let values = r.as_array().ok_or(Error::Failed)?;
            if values.len() != 1 { return Err(Error::Failed); }
            let result = status(&values[0])?;
            if result != Finalized::Success { return Err(Error::Failed); }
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
        let m = Message::new_with_blockhash(ixs, Some(&payer), &hash);
        self.rpc(
            "getFeeForMessage",
            json!([STANDARD.encode(m.serialize()),{"commitment":"confirmed"}]),
        )?["value"]
            .as_u64()
            .ok_or(Error::Failed)
    }
}
