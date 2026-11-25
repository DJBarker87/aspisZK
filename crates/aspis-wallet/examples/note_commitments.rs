//! Status: target not yet established. Local HPKE audit utility; no RPC/signing.
use aspis_core::field::{M31, P};
use aspis_statement::{
    decode_digest_canonical, encode_digest_canonical, pool_v1::pool_v1_note_commitment,
};
use serde_json::{json, Value};
use std::io::{self, BufRead};
fn unhex(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}
fn hex(s: &[u8]) -> String {
    s.iter().map(|b| format!("{b:02x}")).collect()
}
fn main() {
    for line in io::stdin().lock().lines() {
        let v: Value = serde_json::from_str(&line.unwrap()).unwrap();
        let owner =
            decode_digest_canonical(&unhex(v["owner"].as_str().unwrap()).try_into().unwrap())
                .unwrap();
        let salt = decode_digest_canonical(&unhex(v["salt"].as_str().unwrap()).try_into().unwrap())
            .unwrap();
        let value = u32::try_from(v["value"].as_u64().unwrap()).unwrap();
        let asset = u32::try_from(v["asset"].as_u64().unwrap()).unwrap();
        assert!(asset < P);
        let cm = pool_v1_note_commitment(&owner, value, M31(asset), &salt);
        println!(
            "{}",
            json!({"status":"target not yet established","commitment":hex(&encode_digest_canonical(&cm))})
        );
    }
}
