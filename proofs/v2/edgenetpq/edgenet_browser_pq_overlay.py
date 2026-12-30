#!/usr/bin/env python3
"""V2-PIN-8-EDGENET-PQ browser WebAssembly wallet overlay (Edgenet-only, not the proven pin).

Ports ML-DSA-44 typed signing and Solana v2 transaction assembly (version byte 0x82,
SIMD-0385 split layout, SIMD-0759 scheme 0x01, 3,734-byte typed signatures, 8,192-byte
packet cap, 64-hex BLAKE3 transaction IDs) to `v2-browser-wallet` (Rust/WASM and web JS)
for fee-payer deposits, WASM staging-chunk signing, and Edgenet RPC compatibility
(`getMultipleAccounts` for the 8 lane PDAs, finalized `ASQ2` nullifier derivation,
single-marker `getAccountInfo` settlement check, and `maxSupportedTransactionVersion: 2`).

Applies on top of a reconstructed V2-PIN-8 / Client R16 tree with
`edgenet3/edgenet_wallet_overlay.py` already applied.

Usage:
  edgenet_browser_pq_overlay.py TREE_ROOT [--wasm-integrity sha256-...]
"""
import argparse
import re
import sys
from pathlib import Path

PQ_V2_WASM_RS = r'''//! Solana v2 transaction builder and ML-DSA-44 typed signer for the browser WASM wallet
//! (SIMD-0759 scheme 0x01, SIMD-0385 split layout, FIPS 204 ML-DSA-44).

use curve25519_dalek::edwards::CompressedEdwardsY;
use fips204::ml_dsa_44;
use fips204::traits::{KeyGen, SerDes, Signer, Verifier};
use sha2::{Digest, Sha256};
use solana_program::{
    instruction::{AccountMeta, Instruction},
    pubkey::Pubkey,
};

pub const TX_VERSION_V2: u8 = 0x82;
pub const SCHEME_ED25519: u8 = 0x00;
pub const SCHEME_ML_DSA_44: u8 = 0x01;
pub const ML_DSA_44_PK_LEN: usize = ml_dsa_44::PK_LEN; // 1312
pub const ML_DSA_44_SIG_LEN: usize = ml_dsa_44::SIG_LEN; // 2420
pub const ML_DSA_44_TYPED_SIG_LEN: usize = 1 + 1 + ML_DSA_44_PK_LEN + ML_DSA_44_SIG_LEN; // 3734
pub const MAX_V2_WIRE_BYTES: usize = 8_192;
pub const DEFAULT_LOADED_ACCOUNTS_DATA_SIZE_LIMIT: u32 = 8 * 1024 * 1024;
pub const DEFAULT_CU_LIMIT: u32 = 1_400_000;
pub const DEFAULT_HEAP_BYTES: u32 = 256 * 1024;
pub const UPLOAD_WRITE_CHUNK_V2: usize = 4_200;

const COMPUTE_BUDGET_ID: Pubkey =
    solana_program::pubkey!("ComputeBudget111111111111111111111111111111");
const SYSTEM_PROGRAM_BYTES: [u8; 32] = [0u8; 32];

#[derive(Clone)]
pub struct MlDsa44Key {
    pk: ml_dsa_44::PublicKey,
    sk: ml_dsa_44::PrivateKey,
    pk_bytes: [u8; ML_DSA_44_PK_LEN],
    address: Pubkey,
    bump: u8,
}

fn is_on_curve(bytes: &[u8; 32]) -> bool {
    CompressedEdwardsY(*bytes).decompress().is_some()
}

pub fn typed_signer_address_at_bump(
    pk_bytes: &[u8; ML_DSA_44_PK_LEN],
    bump: u8,
) -> Result<Pubkey, String> {
    let pk_hash: [u8; 32] = Sha256::digest(pk_bytes).into();
    let mut h = Sha256::new();
    h.update(b"typed-signer");
    h.update([SCHEME_ML_DSA_44]);
    h.update(pk_hash);
    h.update([bump]);
    h.update(SYSTEM_PROGRAM_BYTES);
    h.update(b"ProgramDerivedAddress");
    let cand: [u8; 32] = h.finalize().into();
    if is_on_curve(&cand) {
        return Err("derived typed-signer address lies on Ed25519 curve".into());
    }
    Ok(Pubkey::new_from_array(cand))
}

pub fn find_typed_signer_address(pk_bytes: &[u8; ML_DSA_44_PK_LEN]) -> (Pubkey, u8) {
    for bump in (0u8..=255u8).rev() {
        if let Ok(addr) = typed_signer_address_at_bump(pk_bytes, bump) {
            return (addr, bump);
        }
    }
    panic!("no off-curve typed-signer bump found");
}

impl MlDsa44Key {
    /// SIMD-0759 deterministic key derivation from a 32-byte seed:
    /// xi = SHA-256("solana-ml-dsa-44-key-derive-v1" || seed)
    /// (pk, sk) = ML-DSA-44.KeyGen_internal(xi)
    pub fn from_bytes(seed: &[u8; 32]) -> Self {
        let mut h = Sha256::new();
        h.update(b"solana-ml-dsa-44-key-derive-v1");
        h.update(seed);
        let xi: [u8; 32] = h.finalize().into();
        let (pk, sk) = ml_dsa_44::KG::keygen_from_seed(&xi);
        let pk_bytes = pk.clone().into_bytes();
        let (address, bump) = find_typed_signer_address(&pk_bytes);
        Self {
            pk,
            sk,
            pk_bytes,
            address,
            bump,
        }
    }

    pub fn pubkey(&self) -> Pubkey {
        self.address
    }

    pub fn bump(&self) -> u8 {
        self.bump
    }

    /// Hedged FIPS 204 ML-DSA-44 signing using platform CSPRNG (`getrandom` / WebCrypto)
    /// with the 32-byte signer address as explicit context `ctx`.
    pub fn sign_typed(&self, message: &[u8]) -> Result<Vec<u8>, String> {
        let mut rnd = [0u8; 32];
        getrandom::fill(&mut rnd).map_err(|e| format!("CSPRNG failed: {e:?}"))?;
        let ctx = self.address.to_bytes();
        let sig = self
            .sk
            .try_sign_with_seed(&rnd, message, &ctx)
            .map_err(|e| format!("ML-DSA-44 sign failed: {e}"))?;
        if !self.pk.verify(message, &sig, &ctx) {
            return Err("ML-DSA-44 local verify failed".into());
        }
        let mut out = Vec::with_capacity(ML_DSA_44_TYPED_SIG_LEN);
        out.push(SCHEME_ML_DSA_44);
        out.push(self.bump);
        out.extend_from_slice(&self.pk_bytes);
        out.extend_from_slice(&sig);
        Ok(out)
    }
}

pub fn verify_typed_sig(
    expected_addr: &Pubkey,
    message: &[u8],
    typed_sig: &[u8],
) -> Result<(), String> {
    if typed_sig.len() != ML_DSA_44_TYPED_SIG_LEN {
        return Err(format!(
            "typed signature length {} != {}",
            typed_sig.len(),
            ML_DSA_44_TYPED_SIG_LEN
        ));
    }
    if typed_sig[0] != SCHEME_ML_DSA_44 {
        return Err(format!("unsupported signer scheme 0x{:02x}", typed_sig[0]));
    }
    let bump = typed_sig[1];
    let pk_bytes: [u8; ML_DSA_44_PK_LEN] = typed_sig[2..2 + ML_DSA_44_PK_LEN]
        .try_into()
        .map_err(|_| "pk slice")?;
    let sig_bytes: [u8; ML_DSA_44_SIG_LEN] = typed_sig[2 + ML_DSA_44_PK_LEN..]
        .try_into()
        .map_err(|_| "sig slice")?;
    let derived = typed_signer_address_at_bump(&pk_bytes, bump)?;
    if derived != *expected_addr {
        return Err("typed-signer PDA does not match expected address".into());
    }
    let pk = ml_dsa_44::PublicKey::try_from_bytes(pk_bytes)
        .map_err(|e| format!("invalid ML-DSA-44 public key: {e}"))?;
    let ctx = expected_addr.to_bytes();
    if !pk.verify(message, &sig_bytes, &ctx) {
        return Err("ML-DSA-44 signature verification failed".into());
    }
    Ok(())
}

pub fn txid_bytes(message: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"solana-tx-message-v1");
    h.update(message);
    *blake3::Hasher::finalize(&h).as_bytes()
}

pub fn txid_hex(message: &[u8]) -> String {
    let b = txid_bytes(message);
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// Compile a SIMD-0385 / SIMD-0759 v2 message (version byte 0x82).
/// ComputeBudget instructions are converted into config_mask fields and stripped
/// from the instruction list.
pub fn compile_v2_message(
    ixs: &[Instruction],
    payer: Pubkey,
    blockhash: [u8; 32],
) -> Result<(Vec<u8>, Vec<Pubkey>, u8), String> {
    let mut cu_limit: u32 = DEFAULT_CU_LIMIT;
    let mut heap_size: Option<u32> = None;
    let mut priority_fee: Option<u64> = None;
    let mut body: Vec<&Instruction> = Vec::with_capacity(ixs.len());

    for ix in ixs {
        if ix.program_id == COMPUTE_BUDGET_ID {
            match ix.data.first().copied() {
                Some(1) if ix.data.len() == 5 => {
                    heap_size = Some(u32::from_le_bytes(ix.data[1..5].try_into().unwrap()));
                }
                Some(2) if ix.data.len() == 5 => {
                    cu_limit = u32::from_le_bytes(ix.data[1..5].try_into().unwrap());
                }
                Some(3) if ix.data.len() == 9 => {
                    let price = u64::from_le_bytes(ix.data[1..9].try_into().unwrap());
                    if price > 0 {
                        priority_fee = Some(price);
                    }
                }
                _ => return Err("unsupported ComputeBudget instruction for v2".into()),
            }
        } else {
            body.push(ix);
        }
    }
    if body.is_empty() || body.len() > 255 {
        return Err("v2 instruction count out of range".into());
    }

    let mut map: Vec<(Pubkey, bool, bool)> = vec![(payer, true, true)];
    let mut upsert = |k: Pubkey, is_signer: bool, is_writable: bool| {
        if let Some(entry) = map.iter_mut().find(|e| e.0 == k) {
            entry.1 |= is_signer;
            entry.2 |= is_writable;
        } else {
            map.push((k, is_signer, is_writable));
        }
    };
    for ix in &body {
        for acc in &ix.accounts {
            upsert(acc.pubkey, acc.is_signer, acc.is_writable);
        }
        upsert(ix.program_id, false, false);
    }

    let rest = map.split_off(1);
    let mut ws = Vec::new();
    let mut rs = Vec::new();
    let mut wn = Vec::new();
    let mut rn = Vec::new();
    for e in rest {
        match (e.1, e.2) {
            (true, true) => ws.push(e),
            (true, false) => rs.push(e),
            (false, true) => wn.push(e),
            (false, false) => rn.push(e),
        }
    }
    let num_req = (1 + ws.len() + rs.len()) as u8;
    let num_ro_s = rs.len() as u8;
    let num_ro_u = rn.len() as u8;
    map.extend(ws);
    map.extend(rs);
    map.extend(wn);
    map.extend(rn);
    if map.len() > 255 {
        return Err("too many static accounts for v2".into());
    }
    let keys: Vec<Pubkey> = map.iter().map(|e| e.0).collect();
    let idx_of = |k: &Pubkey| -> u8 { keys.iter().position(|x| x == k).unwrap() as u8 };

    if heap_size.is_none() && num_req == 1 {
        heap_size = Some(DEFAULT_HEAP_BYTES);
    }

    let mut mask: u32 = 0x04 | 0x08;
    if priority_fee.is_some() {
        mask |= 0x03;
    }
    if heap_size.is_some() {
        mask |= 0x10;
    }

    let mut msg = Vec::with_capacity(64 + keys.len() * 32 + body.len() * 64);
    msg.push(TX_VERSION_V2);
    msg.push(num_req);
    msg.push(num_ro_s);
    msg.push(num_ro_u);
    msg.extend_from_slice(&mask.to_le_bytes());
    msg.extend_from_slice(&blockhash);
    msg.push(body.len() as u8);
    msg.push(keys.len() as u8);
    for k in &keys {
        msg.extend_from_slice(k.as_ref());
    }
    if let Some(pf) = priority_fee {
        msg.extend_from_slice(&pf.to_le_bytes());
    }
    msg.extend_from_slice(&cu_limit.to_le_bytes());
    msg.extend_from_slice(&DEFAULT_LOADED_ACCOUNTS_DATA_SIZE_LIMIT.to_le_bytes());
    if let Some(hs) = heap_size {
        msg.extend_from_slice(&hs.to_le_bytes());
    }
    for ix in &body {
        let dlen = u16::try_from(ix.data.len()).map_err(|_| "ix data > 65535")?;
        msg.push(idx_of(&ix.program_id));
        msg.push(ix.accounts.len() as u8);
        msg.extend_from_slice(&dlen.to_le_bytes());
    }
    for ix in &body {
        for acc in &ix.accounts {
            msg.push(idx_of(&acc.pubkey));
        }
        msg.extend_from_slice(&ix.data);
    }
    Ok((msg, keys, num_req))
}

pub fn build_signed_v2_wire(
    ixs: &[Instruction],
    signers: &[&MlDsa44Key],
    blockhash: [u8; 32],
) -> Result<(Vec<u8>, Vec<u8>, String), String> {
    if signers.is_empty() {
        return Err("at least one signer required".into());
    }
    let payer = signers[0].pubkey();
    let (msg, keys, num_req) = compile_v2_message(ixs, payer, blockhash)?;
    let mut wire = Vec::with_capacity(msg.len() + usize::from(num_req) * ML_DSA_44_TYPED_SIG_LEN);
    wire.extend_from_slice(&msg);
    for k in keys.iter().take(usize::from(num_req)) {
        let sk = signers
            .iter()
            .find(|s| s.pubkey() == *k)
            .ok_or_else(|| format!("missing ML-DSA-44 signer for {k}"))?;
        wire.extend_from_slice(&sk.sign_typed(&msg)?);
    }
    if wire.len() > MAX_V2_WIRE_BYTES {
        return Err(format!(
            "v2 wire packet {} bytes exceeds {MAX_V2_WIRE_BYTES}-byte cap",
            wire.len()
        ));
    }
    let txid = txid_hex(&msg);
    Ok((wire, msg, txid))
}

/// Build and ML-DSA-44 sign one 8 KB v2 proof-staging upload write transaction (`upload_write_ix`).
/// Supports up to 4,200-byte chunks (total wire <= 8,128 bytes <= 8,192-byte v2 packet cap).
pub fn build_upload_write_v2_wire(
    signer: &MlDsa44Key,
    upload_program: Pubkey,
    proof_account: Pubkey,
    seed32: &[u8; 32],
    offset: u32,
    chunk: &[u8],
    blockhash: [u8; 32],
) -> Result<(Vec<u8>, Vec<u8>, String), String> {
    if chunk.len() > UPLOAD_WRITE_CHUNK_V2 {
        return Err(format!(
            "staging chunk {} > {UPLOAD_WRITE_CHUNK_V2}",
            chunk.len()
        ));
    }
    let mut data = Vec::with_capacity(38 + chunk.len());
    data.push(1u8); // upload write tag
    data.push(32u8); // seed_len
    data.extend_from_slice(seed32);
    data.extend_from_slice(&offset.to_le_bytes());
    data.extend_from_slice(chunk);
    let ix = Instruction {
        program_id: upload_program,
        accounts: vec![
            AccountMeta::new_readonly(signer.pubkey(), true),
            AccountMeta::new(proof_account, false),
        ],
        data,
    };
    build_signed_v2_wire(&[ix], &[signer], blockhash)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mldsa44_v2_staging_chunk_4200_fits_8kb_and_verifies() {
        let signer = MlDsa44Key::from_bytes(&[0x42; 32]);
        let upload_prog = Pubkey::new_from_array([0x11; 32]);
        let proof_acc = Pubkey::new_from_array([0x22; 32]);
        let seed32 = [0x33; 32];
        let chunk = vec![0xab; UPLOAD_WRITE_CHUNK_V2];
        let (wire, msg, txid) = build_upload_write_v2_wire(
            &signer,
            upload_prog,
            proof_acc,
            &seed32,
            0,
            &chunk,
            [0x55; 32],
        )
        .expect("build staging v2 tx");
        assert_eq!(msg[0], TX_VERSION_V2);
        assert_eq!(txid.len(), 64);
        assert!(wire.len() <= MAX_V2_WIRE_BYTES);
        assert_eq!(wire.len(), msg.len() + ML_DSA_44_TYPED_SIG_LEN);
        verify_typed_sig(&signer.pubkey(), &msg, &wire[msg.len()..]).expect("verify sig");
    }
}
'''


def rep(text: str, old: str, new: str, label: str) -> str:
    n = text.count(old)
    assert n == 1, f"{label}: expected 1 match for {old[:80]!r}, found {n}"
    return text.replace(old, new, 1)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("tree_root", type=Path)
    ap.add_argument("--wasm-integrity", default=None)
    args = ap.parse_args()
    root = args.tree_root.resolve()
    bw = root / "v2-browser-wallet"

    # 1. Write pq_v2.rs and expose in lib.rs
    (bw / "src/pq_v2.rs").write_text(PQ_V2_WASM_RS)
    lib_p = bw / "src/lib.rs"
    lib_t = lib_p.read_text()
    if "pub mod pq_v2;" not in lib_t:
        lib_t = rep(
            lib_t,
            "pub mod pq_address_v2;\n",
            "pub mod pq_address_v2;\npub mod pq_v2;\n",
            "lib.rs pq_v2",
        )
        lib_p.write_text(lib_t)

    # 2. Cargo.toml: add blake3, curve25519-dalek, fips204 (no-default-features, ml-dsa-44)
    cargo_p = bw / "Cargo.toml"
    cargo_t = cargo_p.read_text()
    if "fips204" not in cargo_t:
        cargo_t = rep(
            cargo_t,
            'base64 = "0.22"\n',
            'base64 = "0.22"\n'
            'blake3 = "1.8"\n'
            'curve25519-dalek = "4"\n'
            'fips204 = { version = "0.5.2", default-features = false, features = ["ml-dsa-44"] }\n',
            "v2-browser-wallet Cargo.toml deps",
        )
        cargo_p.write_text(cargo_t)

    # 3. rpc_bridge.rs: ML-DSA-44 bridge_public/sign/verify, bridge_txid, bridge_sign_staging_chunk, marker_hint
    rb_p = bw / "src/rpc_bridge.rs"
    rb_t = rb_p.read_text()
    rb_t = rep(
        rb_t,
        "pub struct Bridge24;\n\nimpl Bridge24 {\n    pub fn new() -> Self {\n        Self\n    }",
        "pub struct Bridge24 {\n    pub marker_hint: Option<Pubkey>,\n}\n\nimpl Bridge24 {\n    pub fn new() -> Self {\n        Self { marker_hint: None }\n    }",
        "rpc_bridge Bridge24 marker_hint",
    )
    rb_t = rep(
        rb_t,
        """    fn read_program_accounts(
        &mut self,
        program: Pubkey,
        data_size: u64,
        memcmp_offset: usize,
        memcmp_b58: &str,
    ) -> Result<Vec<(Pubkey, Vec<u8>)>, String> {
        let resp = self.rpc(
            "getProgramAccounts",
            json!([
                program.to_string(),
                {
                    "encoding": "base64",
                    "commitment": "finalized",
                    "filters": [
                        {"dataSize": data_size},
                        {"memcmp": {"offset": memcmp_offset, "bytes": memcmp_b58}}
                    ]
                }
            ]),
        )?;
        let rows = resp
            .as_array()
            .ok_or_else(|| "getProgramAccounts expected array".to_string())?;
        let mut out = Vec::with_capacity(rows.len());
        for row in rows {
            let pk_s = row["pubkey"].as_str().ok_or("missing pubkey")?;
            let pk = Pubkey::from_str(pk_s).map_err(|_| "bad pubkey")?;
            let data = decode_owned_value(&row["account"], pk, program)?;
            out.push((pk, data));
        }
        Ok(out)
    }""",
        """    fn read_program_accounts(
        &mut self,
        program: Pubkey,
        data_size: u64,
        memcmp_offset: usize,
        memcmp_b58: &str,
    ) -> Result<Vec<(Pubkey, Vec<u8>)>, String> {
        let _ = (memcmp_offset, memcmp_b58);
        let Some(hint) = self.marker_hint else {
            return Err("getProgramAccounts unavailable on Edgenet without marker_hint".into());
        };
        if data_size != aspis_pool::pair_forest_w24::NULLIFIER_MARKER_24_BYTES as u64 {
            return Err("only nullifier-marker lookup is emulated on Edgenet".into());
        }
        let a = self.rpc(
            "getAccountInfo",
            json!([hint.to_string(), {"encoding": "base64", "commitment": "finalized"}]),
        )?;
        let mut out = Vec::new();
        if !a["value"].is_null() {
            let data = decode_owned_value(&a["value"], hint, program)?;
            out.push((hint, data));
        }
        Ok(out)
    }""",
        "rpc_bridge read_program_accounts Edgenet marker_hint",
    )
    rb_t = rep(
        rb_t,
        """#[wasm_bindgen]
pub fn bridge_public(seed: &[u8]) -> Result<String, JsValue> {
    let bytes: [u8; 32] = seed
        .try_into()
        .map_err(|_| JsValue::from_str("invalid seed"))?;
    Ok(
        Pubkey::new_from_array(
            ed25519_dalek::SigningKey::from_bytes(&bytes)
                .verifying_key()
                .to_bytes(),
        )
        .to_string(),
    )
}

#[wasm_bindgen]
pub fn bridge_sign(seed: &[u8], message: &[u8]) -> Result<Vec<u8>, JsValue> {
    use ed25519_dalek::Signer;
    let bytes: [u8; 32] = seed
        .try_into()
        .map_err(|_| JsValue::from_str("invalid seed"))?;
    Ok(ed25519_dalek::SigningKey::from_bytes(&bytes)
        .sign(message)
        .to_bytes()
        .to_vec())
}

#[wasm_bindgen]
pub fn bridge_verify(public: &str, message: &[u8], signature: &[u8]) -> Result<bool, JsValue> {
    let key = Pubkey::from_str(public).map_err(|_| JsValue::from_str("public key"))?;
    let key = ed25519_dalek::VerifyingKey::from_bytes(&key.to_bytes())
        .map_err(|_| JsValue::from_str("key"))?;
    let sig = ed25519_dalek::Signature::from_slice(signature)
        .map_err(|_| JsValue::from_str("signature"))?;
    Ok(key.verify_strict(message, &sig).is_ok())
}""",
        """#[wasm_bindgen]
pub fn bridge_public(seed: &[u8]) -> Result<String, JsValue> {
    let bytes: [u8; 32] = seed
        .try_into()
        .map_err(|_| JsValue::from_str("invalid seed"))?;
    Ok(crate::pq_v2::MlDsa44Key::from_bytes(&bytes).pubkey().to_string())
}

#[wasm_bindgen]
pub fn bridge_sign(seed: &[u8], message: &[u8]) -> Result<Vec<u8>, JsValue> {
    let bytes: [u8; 32] = seed
        .try_into()
        .map_err(|_| JsValue::from_str("invalid seed"))?;
    crate::pq_v2::MlDsa44Key::from_bytes(&bytes)
        .sign_typed(message)
        .map_err(|e| JsValue::from_str(&e))
}

#[wasm_bindgen]
pub fn bridge_verify(public: &str, message: &[u8], signature: &[u8]) -> Result<bool, JsValue> {
    let key = Pubkey::from_str(public).map_err(|_| JsValue::from_str("public key"))?;
    Ok(crate::pq_v2::verify_typed_sig(&key, message, signature).is_ok())
}

#[wasm_bindgen]
pub fn bridge_txid(message: &[u8]) -> String {
    crate::pq_v2::txid_hex(message)
}

#[wasm_bindgen]
pub fn bridge_sign_staging_chunk(
    seed: &[u8],
    upload_program: &str,
    proof_account: &str,
    proof_seed32: &[u8],
    offset: u32,
    chunk: &[u8],
    blockhash_b58: &str,
) -> Result<String, JsValue> {
    let seed_arr: [u8; 32] = seed
        .try_into()
        .map_err(|_| JsValue::from_str("invalid signer seed"))?;
    let pseed_arr: [u8; 32] = proof_seed32
        .try_into()
        .map_err(|_| JsValue::from_str("invalid proof seed"))?;
    let upload_pk = Pubkey::from_str(upload_program).map_err(|_| JsValue::from_str("upload_program"))?;
    let proof_pk = Pubkey::from_str(proof_account).map_err(|_| JsValue::from_str("proof_account"))?;
    let bh = solana_program::hash::Hash::from_str(blockhash_b58)
        .map_err(|_| JsValue::from_str("blockhash"))?
        .to_bytes();
    let signer = crate::pq_v2::MlDsa44Key::from_bytes(&seed_arr);
    let (wire, msg, txid) = crate::pq_v2::build_upload_write_v2_wire(
        &signer, upload_pk, proof_pk, &pseed_arr, offset, chunk, bh,
    )
    .map_err(|e| JsValue::from_str(&e))?;
    Ok(json!({
        "wire": hex(&wire),
        "txid": txid,
        "wire_bytes": wire.len(),
        "message_bytes": msg.len(),
        "signature_bytes": crate::pq_v2::ML_DSA_44_TYPED_SIG_LEN,
        "signer": signer.pubkey().to_string(),
        "scheme": "ML-DSA-44",
    })
    .to_string())
}""",
        "rpc_bridge ML-DSA-44 bindings",
    )
    rb_p.write_text(rb_t)

    # 4. browser_flow_v2.rs: compile v2 message (0x82) for deposits
    bf_p = bw / "src/browser_flow_v2.rs"
    bf_t = bf_p.read_text()
    bf_t = rep(
        bf_t,
        """    let ixs = vec![compute_budget_limit(1_299_999), deposit_ix.clone()];
    let message =
        VersionedMessage::V0(v0::Message::try_compile(&fee_payer, &ixs, &[], hash).map_err(js)?);
    Ok(json!({
        "message": hex(&message.serialize()),
        "fee_payer": fee_payer.to_string(),
        "event": hex(&deposit_ix.data),
        "commitment": hex(&encode_digest24_canonical(&cm)),
        "value": opening.value(),
        "format": "v0",""",
        """    let ixs = vec![compute_budget_limit(1_299_999), deposit_ix.clone()];
    let (raw_msg, _keys, _nreq) =
        crate::pq_v2::compile_v2_message(&ixs, fee_payer, hash.to_bytes()).map_err(js)?;
    let txid = crate::pq_v2::txid_hex(&raw_msg);
    Ok(json!({
        "message": hex(&raw_msg),
        "txid": txid,
        "fee_payer": fee_payer.to_string(),
        "event": hex(&deposit_ix.data),
        "commitment": hex(&encode_digest24_canonical(&cm)),
        "value": opening.value(),
        "format": "v2",""",
        "browser_flow_v2 flow_deposit v2 message",
    )
    bf_p.write_text(bf_t)

    # 5. browser_payment_v2.rs: set rpc.marker_hint before verify_settlement_24
    bp_p = bw / "src/browser_payment_v2.rs"
    bp_t = bp_p.read_text()
    bp_t = rep(
        bp_t,
        """    pub fn settle(&mut self) -> Result<String, JsValue> {
        let settlement = verify_settlement_24(&self.config, &self.request, &mut self.rpc).map_err(js)?;""",
        """    pub fn settle(&mut self) -> Result<String, JsValue> {
        let d = crate::local_payment_v2::deployment24(&self.config).map_err(js)?;
        let nf = aspis_statement::poseidon24::encode_digest24_canonical(&self.request.payment.nullifier());
        let (marker_pk, _) = aspis_pool::pair_forest_w24::pool_v1_pair_forest_nullifier_marker_24_address(
            &d.pool,
            &d.master(),
            &nf,
        )
        .map_err(js)?;
        self.rpc.marker_hint = Some(marker_pk);
        let settlement = verify_settlement_24(&self.config, &self.request, &mut self.rpc).map_err(js)?;""",
        "browser_payment_v2 settle marker_hint",
    )
    bp_p.write_text(bp_t)

    # 6. balance_v2.rs: derive spent nullifiers from finalized ASQ2 transactions on Edgenet
    bv_p = bw / "src/balance_v2.rs"
    bv_t = bv_p.read_text()
    bv_t = rep(
        bv_t,
        """                if req.pool != d.pool.to_bytes() {
                    return Err(err("terminal pool program mismatch"));
                }""",
        """                if req.pool != d.pool.to_bytes() {
                    return Err(err("terminal pool program mismatch"));
                }
                spent.insert(encode_digest24_canonical(&req.payment.nullifier()));""",
        "balance_v2 ASQ2 spent nullifier derivation",
    )
    bv_p.write_text(bv_t)

    # 7. web/ordinary.js: Solana v2 (0x82) + ML-DSA-44 3,734-byte typed signatures
    ord_p = bw / "web/ordinary.js"
    ord_t = ord_p.read_text()
    ord_t = rep(
        ord_t,
        """export function transaction(message) {
  // Matches the VersionedTransaction serialization surface consumed by providers.
  const bytes=message.slice();
  return {version:0,message:{version:0,serialize:()=>bytes.slice()},signatures:Array.from({length:bytes[1]},()=>new Uint8Array(64)),
    serialize(){return concat([this.signatures.length],...this.signatures,this.message.serialize());}};
}""",
        """export const ML_DSA_44_TYPED_SIG_LEN = 3734;
export const MAX_V2_WIRE_BYTES = 8192;
export function transaction(message) {
  const bytes=message.slice();
  if(bytes[0]===0x82){
    return {version:2,message:{version:2,serialize:()=>bytes.slice()},signatures:Array.from({length:bytes[1]},()=>new Uint8Array(ML_DSA_44_TYPED_SIG_LEN)),
      serialize(){return concat(this.message.serialize(),...this.signatures);}};
  }
  return {version:0,message:{version:0,serialize:()=>bytes.slice()},signatures:Array.from({length:bytes[1]},()=>new Uint8Array(64)),
    serialize(){return concat([this.signatures.length],...this.signatures,this.message.serialize());}};
}""",
        "ordinary.js transaction v2",
    )
    ord_t = rep(
        ord_t,
        """export function checkedSigned(signed, expected, payer, verify) {
  const actual=signed.message?.serialize?.() || signed.serializeMessage?.();
  if(!actual||hex(actual)!==hex(expected))throw Error('provider changed the approved message');
  const sig=signed.signatures?.[0];
  const signature=sig instanceof Uint8Array?sig:sig?.signature;
  if(!signature||signature.length!==64||!verify(payer,expected,signature))throw Error('provider signature invalid');
  const wire=signed.serialize();
  if(hex(wire)!==hex(concat([1],signature,expected)))throw Error('provider wire changed');
  return {wire:hex(wire),signature:base58(signature)};
}""",
        """export function checkedSigned(signed, expected, payer, verify, txidFn) {
  const actual=signed.message?.serialize?.() || signed.serializeMessage?.();
  if(!actual||hex(actual)!==hex(expected))throw Error('provider changed the approved message');
  const sig=signed.signatures?.[0];
  const signature=sig instanceof Uint8Array?sig:sig?.signature;
  if(actual[0]===0x82){
    if(!signature||signature.length!==ML_DSA_44_TYPED_SIG_LEN||signature[0]!==0x01||!verify(payer,expected,signature))throw Error('provider ML-DSA-44 signature invalid');
    const wire=signed.serialize();
    if(wire.length>MAX_V2_WIRE_BYTES||hex(wire)!==hex(concat(expected,signature)))throw Error('provider v2 wire changed');
    return {wire:hex(wire),signature:txidFn(expected),wire_bytes:wire.length};
  }
  if(!signature||signature.length!==64||!verify(payer,expected,signature))throw Error('provider signature invalid');
  const wire=signed.serialize();
  if(hex(wire)!==hex(concat([1],signature,expected)))throw Error('provider wire changed');
  return {wire:hex(wire),signature:base58(signature)};
}""",
        "ordinary.js checkedSigned v2",
    )
    ord_t = rep(
        ord_t,
        """export function checkedDeposit(signed, expected, payer, verify) {
  const actual=signed.message?.serialize?.() || signed.serializeMessage?.();
  if(!actual)throw Error('provider returned no message');
  sameDeposit(actual,expected);
  if(actual[0]===128&&actual[1]===2){
    const s1=signed.signatures?.[1];
    const sig1=s1 instanceof Uint8Array?s1:s1?.signature;
    if(!sig1||sig1.length!==64||!verify(payer,actual,sig1))throw Error('provider sponsored signature invalid');
    return {wire:hex(signed.serialize()),signature:base58(sig1),user_signature:hex(sig1),message:hex(actual),sponsored:true};
  }
  return {...checkedSigned(signed,actual,payer,verify),message:hex(actual)};
}""",
        """export function checkedDeposit(signed, expected, payer, verify, txidFn) {
  const actual=signed.message?.serialize?.() || signed.serializeMessage?.();
  if(!actual)throw Error('provider returned no message');
  sameDeposit(actual,expected);
  if(actual[0]===0x82&&actual[1]===2){
    const s1=signed.signatures?.[1];
    const sig1=s1 instanceof Uint8Array?s1:s1?.signature;
    if(!sig1||sig1.length!==ML_DSA_44_TYPED_SIG_LEN||sig1[0]!==0x01||!verify(payer,actual,sig1))throw Error('provider sponsored ML-DSA-44 signature invalid');
    return {wire:hex(signed.serialize()),signature:txidFn(actual),user_signature:hex(sig1),message:hex(actual),sponsored:true};
  }
  if(actual[0]===128&&actual[1]===2){
    const s1=signed.signatures?.[1];
    const sig1=s1 instanceof Uint8Array?s1:s1?.signature;
    if(!sig1||sig1.length!==64||!verify(payer,actual,sig1))throw Error('provider sponsored signature invalid');
    return {wire:hex(signed.serialize()),signature:base58(sig1),user_signature:hex(sig1),message:hex(actual),sponsored:true};
  }
  return {...checkedSigned(signed,actual,payer,verify,txidFn),message:hex(actual)};
}""",
        "ordinary.js checkedDeposit v2",
    )
    ord_p.write_text(ord_t)

    # 8. web/provider-test.js: advertise v2 support
    pt_p = bw / "web/provider-test.js"
    pt_t = pt_p.read_text()
    pt_t = rep(
        pt_t,
        "supportedTransactionVersions:new Set([0])",
        "supportedTransactionVersions:new Set([0,2])",
        "provider-test.js v2 version",
    )
    pt_p.write_text(pt_t)

    # 9. web/rpc_bridge.js: v2 ML-DSA-44 deposits + maxSupportedTransactionVersion: 2
    rjs_p = bw / "web/rpc_bridge.js"
    rjs_t = rjs_p.read_text()
    rjs_t = rep(
        rjs_t,
        "import {hex,unhex,concat,le,base58,validateEndpoint,sameDeposit} from './ordinary.js';",
        "import {hex,unhex,concat,le,base58,validateEndpoint,sameDeposit,ML_DSA_44_TYPED_SIG_LEN,MAX_V2_WIRE_BYTES} from './ordinary.js';",
        "rpc_bridge.js imports",
    )
    rjs_t = rep(
        rjs_t,
        "maxSupportedTransactionVersion:1",
        "maxSupportedTransactionVersion:2",
        "rpc_bridge.js maxSupportedTransactionVersion 2",
    )
    rjs_t = rep(
        rjs_t,
        """  bridge.direct=message=>{const block=unhex(message);if(block[0]!==128||block[1]!==1)throw Error('deposit requires one wallet signer');durable({kind:'deposit-built',message,fee_payer:connected});return {message,connected,format:'v0'};};
  bridge.submitDirect=(signed,expected)=>{
    const wire=unhex(signed.wire),user=wire.subarray(1,65);
    const sent=unhex(signed.message);sameDeposit(sent,unhex(expected));
    if(signed.provider_signatures!==1||!crypto.verify(connected,sent,user)||signed.wire!==hex(concat([1],user,sent))||signed.signature!==base58(user))throw Error('deposit signature mismatch');
    metrics.provider_signatures=1;metrics.approved=performance.now();
    sendMany([signed.wire],'browser-deposit',false,[signed.signature]);return signed.signature;
  };
  bridge.directSponsored=(message,feePayer)=>{const block=unhex(message);if(block[0]!==128||block[1]!==2)throw Error('sponsored deposit requires two signers');durable({kind:'deposit-built',message,fee_payer:feePayer});return {message,connected,fee_payer:feePayer,format:'v0'};};
  bridge.submitSponsored=(signed,sponsorSigHex,feePayer,expected)=>{
    const sent=unhex(signed.message),spSig=unhex(sponsorSigHex),uSig=unhex(signed.user_signature);
    sameDeposit(sent,unhex(expected));
    if(signed.provider_signatures!==1||spSig.length!==64||uSig.length!==64)throw Error('sponsored deposit mismatch');
    if(!crypto.verify(feePayer,sent,spSig)||!crypto.verify(connected,sent,uSig))throw Error('sponsored deposit signature invalid');
    const wire=hex(concat([2],spSig,uSig,sent)),txSig=base58(spSig);
    metrics.provider_signatures=1;metrics.approved=performance.now();
    sendMany([wire],'browser-deposit',false,[txSig]);return txSig;
  };""",
        """  bridge.direct=message=>{const block=unhex(message);if(block[0]!==0x82||block[1]!==1)throw Error('deposit requires one v2 ML-DSA-44 wallet signer');durable({kind:'deposit-built',message,fee_payer:connected});return {message,connected,format:'v2'};};
  bridge.submitDirect=(signed,expected)=>{
    const wire=unhex(signed.wire),sent=unhex(signed.message);
    sameDeposit(sent,unhex(expected));
    const user=wire.subarray(sent.length);
    if(signed.provider_signatures!==1||wire.length>MAX_V2_WIRE_BYTES||user.length!==ML_DSA_44_TYPED_SIG_LEN||user[0]!==0x01)throw Error('v2 ML-DSA-44 deposit wire mismatch');
    if(!crypto.verify(connected,sent,user)||signed.wire!==hex(concat(sent,user))||signed.signature!==crypto.txid(sent))throw Error('v2 ML-DSA-44 deposit signature mismatch');
    metrics.provider_signatures=1;metrics.approved=performance.now();
    sendMany([signed.wire],'browser-deposit',false,[signed.signature]);return signed.signature;
  };
  bridge.directSponsored=(message,feePayer)=>{const block=unhex(message);if(block[0]!==0x82||block[1]!==2)throw Error('sponsored deposit requires two v2 ML-DSA-44 signers');durable({kind:'deposit-built',message,fee_payer:feePayer});return {message,connected,fee_payer:feePayer,format:'v2'};};
  bridge.submitSponsored=(signed,sponsorSigHex,feePayer,expected)=>{
    const sent=unhex(signed.message),spSig=unhex(sponsorSigHex),uSig=unhex(signed.user_signature);
    sameDeposit(sent,unhex(expected));
    if(signed.provider_signatures!==1||spSig.length!==ML_DSA_44_TYPED_SIG_LEN||uSig.length!==ML_DSA_44_TYPED_SIG_LEN||spSig[0]!==0x01||uSig[0]!==0x01)throw Error('v2 ML-DSA-44 sponsored deposit mismatch');
    if(!crypto.verify(feePayer,sent,spSig)||!crypto.verify(connected,sent,uSig))throw Error('v2 ML-DSA-44 sponsored deposit signature invalid');
    const rawWire=concat(sent,spSig,uSig);
    if(rawWire.length>MAX_V2_WIRE_BYTES)throw Error('v2 sponsored deposit exceeds 8192 bytes');
    const wire=hex(rawWire),txSig=crypto.txid(sent);
    metrics.provider_signatures=1;metrics.approved=performance.now();
    sendMany([wire],'browser-deposit',false,[txSig]);return txSig;
  };""",
        "rpc_bridge.js direct/sponsored ML-DSA-44 v2",
    )
    rjs_p.write_text(rjs_t)

    # 10. web/balance.js: Edgenet getMultipleAccounts + maxSupportedTransactionVersion: 2 + v2 txid handling
    bjs_p = bw / "web/balance.js"
    bjs_t = bjs_p.read_text()
    bjs_t = bjs_t.replace("maxSupportedTransactionVersion:1", "maxSupportedTransactionVersion:2")
    bjs_t = rep(
        bjs_t,
        "if(!keys || tx.meta?.err!==null || !Number.isSafeInteger(tx.slot) || tx.slot<0 || tx.transaction.signatures[0]!==d.pool_creation_signature)throw Error('Pool creation transaction unavailable');",
        "if(!keys || tx.meta?.err!==null || !Number.isSafeInteger(tx.slot) || tx.slot<0 || (tx.version!==2 && tx.transaction.signatures[0]!==d.pool_creation_signature))throw Error('Pool creation transaction unavailable');",
        "balance.js creationSlot v2 txid",
    )
    bjs_t = rep(
        bjs_t,
        "if(fresh.length){cache={...cache,transactions:[...cache.transactions,...fresh],cursor:fresh.at(-1).transaction.signatures[0]};base=cache.cursor;}",
        "if(fresh.length){cache={...cache,transactions:[...cache.transactions,...fresh],cursor:ix.newest||fresh.at(-1).transaction.signatures[0]};base=cache.cursor;}",
        "balance.js poolIndex v2 cursor",
    )
    bjs_t = rep(
        bjs_t,
        """ const lanes=rpc('getProgramAccounts',[d.pool,{encoding:'base64',commitment:'finalized',withContext:true,filters:[{dataSize:LANE_24_BYTES},{memcmp:{offset:40,bytes:d.pool_account}}]}]);
 const through=lanes.context.slot;
 // Fetch all Pool-owned ASNF24V1 markers at >= lane snapshot slot; worker authenticates each marker's B1 address against master.
 const markers=rpc('getProgramAccounts',[d.pool,{encoding:'base64',commitment:'finalized',withContext:true,minContextSlot:through,filters:[{dataSize:MARKER_24_BYTES},{memcmp:{offset:0,bytes:MARKER_24_MAGIC_B58}}]}]);""",
        """ const gma=rpc('getMultipleAccounts',[d.lanes,{encoding:'base64',commitment:'finalized'}]);
 const lanes={context:gma.context,value:gma.value.map((account,i)=>account?{pubkey:d.lanes[i],account}:null).filter(Boolean)};
 const through=lanes.context.slot;
 // Edgenet omits getProgramAccounts (-32601); spent nullifiers are derived from finalized ASQ2 transactions in balance_v2.rs.
 const markers={value:[]};""",
        "balance.js Edgenet getMultipleAccounts",
    )
    bjs_p.write_text(bjs_t)

    # 11. web/flow-worker.js: pass bridge_txid, v2 deposit outcome, maxSupportedTransactionVersion: 2, optional WASM_INTEGRITY
    fw_p = bw / "web/flow-worker.js"
    fw_t = fw_p.read_text()
    fw_t = rep(
        fw_t,
        "bridge_public,bridge_sign,bridge_verify,bridge_hash,",
        "bridge_public,bridge_sign,bridge_verify,bridge_hash,bridge_txid,",
        "flow-worker.js import bridge_txid",
    )
    fw_t = rep(
        fw_t,
        "{publicKey:bridge_public,sign:bridge_sign,verify:bridge_verify,hash:bridge_hash}",
        "{publicKey:bridge_public,sign:bridge_sign,verify:bridge_verify,hash:bridge_hash,txid:bridge_txid}",
        "flow-worker.js createRpcBridge txid",
    )
    fw_t = rep(
        fw_t,
        "const txSig=base58(Uint8Array.from(co.signature.match(/../g),h=>parseInt(h,16)));",
        "const txSig=bridge_txid(Uint8Array.from(signed.message.match(/../g),h=>parseInt(h,16)));",
        "flow-worker.js sponsored txSig",
    )
    fw_t = rep(
        fw_t,
        "maxSupportedTransactionVersion:1",
        "maxSupportedTransactionVersion:2",
        "flow-worker.js maxSupportedTransactionVersion 2",
    )
    fw_t = rep(
        fw_t,
        "outcome={signature:sig,commitment:built.commitment,value:built.value,lane:built.lane,index:built.index,format:'v0',compute_units:deposit_cu};",
        "outcome={signature:sig,commitment:built.commitment,value:built.value,lane:built.lane,index:built.index,format:'v2',wire_bytes:(built.message.length/2)+(built.fee_payer&&built.fee_payer!==data.connected?7468:3734),compute_units:deposit_cu};",
        "flow-worker.js deposit outcome v2",
    )
    if args.wasm_integrity:
        m = re.search(r"WASM_INTEGRITY='sha256-[A-Za-z0-9+/=]+'", fw_t)
        assert m, "missing WASM_INTEGRITY in flow-worker.js"
        fw_t = fw_t[: m.start()] + f"WASM_INTEGRITY='{args.wasm_integrity}'" + fw_t[m.end() :]
    fw_p.write_text(fw_t)

    # 12. web/page.js: bridge_txid, format v2 approval, maxSupportedTransactionVersion: 2
    pg_p = bw / "web/page.js"
    pg_t = pg_p.read_text()
    pg_t = rep(
        pg_t,
        "import init,{bridge_verify,bridge_public,",
        "import init,{bridge_verify,bridge_public,bridge_txid,",
        "page.js import bridge_txid",
    )
    pg_t = rep(
        pg_t,
        "maxSupportedTransactionVersion:1",
        "maxSupportedTransactionVersion:2",
        "page.js maxSupportedTransactionVersion 2",
    )
    pg_t = rep(
        pg_t,
        "if(a.kind!=='deposit'||a.value!==amount||a.source!==expectedSource||a.format!=='v0')throw Error('deposit terms changed');",
        "if(a.kind!=='deposit'||a.value!==amount||a.source!==expectedSource||a.format!=='v2')throw Error('deposit terms changed');",
        "page.js deposit format v2",
    )
    pg_t = rep(
        pg_t,
        "worker.postMessage({op:'signed-approval',...checkedDeposit(signed,expected,connected,bridge_verify),provider_signatures:signatures});",
        "worker.postMessage({op:'signed-approval',...checkedDeposit(signed,expected,connected,bridge_verify,bridge_txid),provider_signatures:signatures});",
        "page.js checkedDeposit bridge_txid",
    )
    pg_p.write_text(pg_t)

    # 13. demo_server_v2.py: maxSupportedTransactionVersion=2, lanes in config.json, allow_loopback_http, pure-Python Pubkey
    ds_p = bw / "demo_server_v2.py"
    ds_t = ds_p.read_text()
    ds_t = ds_t.replace("maxSupportedTransactionVersion=1", "maxSupportedTransactionVersion=2")
    ds_t = rep(
        ds_t,
        "from solders.pubkey import Pubkey\n",
        """class Pubkey:
    def __init__(self, s: str):
        raw = un58(s)
        if len(raw) != 32:
            raise ValueError('bad pubkey')
        self._s = s
        self._b = raw
    @classmethod
    def from_string(cls, s: str):
        return cls(s)
    def __bytes__(self):
        return self._b
    def __str__(self):
        return self._s
""",
        "demo_server_v2.py pure-Python Pubkey",
    )
    ds_t = rep(
        ds_t,
        "                    pool_account=MASTER, pool_creation_signature=created,\n",
        "                    pool_account=MASTER, pool_creation_signature=created, lanes=LANES,\n",
        "demo_server_v2.py lanes in config",
    )
    ds_t = rep(
        ds_t,
        "            'rpc_url': RPC,\n",
        "            'rpc_url': RPC,\n            'allow_loopback_http': True,\n",
        "demo_server_v2.py keeper allow_loopback_http",
    )
    ds_p.write_text(ds_t)

    print("edgenet_browser_pq_overlay.py: all patches applied cleanly")


if __name__ == "__main__":
    main()
