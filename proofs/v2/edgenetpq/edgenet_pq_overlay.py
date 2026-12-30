#!/usr/bin/env python3
"""V2-PIN-8-EDGENET-PQ (Edgenet-only overlay, not the proven pin):
Switch Aspis V2 client binaries (relayer_v2, cosigner_v2, keeper_v2, setup_v2,
and cli_wallet_v2) to Solana v2 transactions (version byte 0x82, SIMD-0385
message layout, 8,192-byte packet cap) with ML-DSA-44 typed signers (SIMD-0759,
scheme 0x01, FIPS 204).

Applies on top of the reconstructed V2-PIN-8 / Client R16 tree with the
EDGENET8 overlays (edgenet_wallet_overlay.py, edgenet_cli_overlay8.py,
edgenet_relayer_overlay8.py, edgenet_setup_overlay8.py) already applied.

Usage: edgenet_pq_overlay.py TREE_ROOT
"""
import sys
from pathlib import Path

ROOT = Path(sys.argv[1]).resolve()

PQ_V2_RS = r'''//! Solana v2 transaction builder and ML-DSA-44 typed signer (SIMD-0759, FIPS 204).
//!
//! Reference wire specification: SIMD-0759 + SIMD-0385 (Edgenet solana-core 5.0.0-alpha.2).
//! Cross-checked against hzpwe/edgenet-playground commit 4e53928db67b69c24c4be9dc736453da16f37291.

use curve25519_dalek::edwards::CompressedEdwardsY;
use fips204::ml_dsa_44;
use fips204::traits::{KeyGen, SerDes, Signer, Verifier};
use sha2::{Digest, Sha256};
use solana_program::{instruction::Instruction, pubkey::Pubkey};
use std::{fs, path::Path};

pub const TX_VERSION_V2: u8 = 0x82;
pub const SCHEME_ED25519: u8 = 0x00;
pub const SCHEME_ML_DSA_44: u8 = 0x01;
pub const ML_DSA_44_PK_LEN: usize = ml_dsa_44::PK_LEN; // 1312
pub const ML_DSA_44_SIG_LEN: usize = ml_dsa_44::SIG_LEN; // 2420
pub const ML_DSA_44_TYPED_SIG_LEN: usize = 1 + 1 + ML_DSA_44_PK_LEN + ML_DSA_44_SIG_LEN; // 3734
pub const MAX_V2_WIRE_BYTES: usize = 8_192;
pub const DEFAULT_LOADED_ACCOUNTS_DATA_SIZE_LIMIT: u32 = 8 * 1024 * 1024;
pub const DEFAULT_CU_LIMIT: u32 = 1_400_000;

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

    pub fn load_file(path: &Path) -> Self {
        let raw = fs::read(path).expect("read pq key");
        let seed: [u8; 32] = if raw.len() == 32 {
            raw.try_into().unwrap()
        } else {
            let arr: Vec<u8> = serde_json::from_slice(&raw).expect("parse json key");
            arr[..32].try_into().expect("seed len >= 32")
        };
        Self::from_bytes(&seed)
    }

    pub fn pubkey(&self) -> Pubkey {
        self.address
    }

    pub fn bump(&self) -> u8 {
        self.bump
    }

    pub fn sign_typed(&self, message: &[u8]) -> Result<Vec<u8>, String> {
        let ctx = self.address.to_bytes();
        let sig = self
            .sk
            .try_sign(message, &ctx)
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
/// from the instruction list (preserving carrier instruction ordinals).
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

    // Collect unique account keys with merged signer/writable privileges.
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
    for entry in rest {
        match (entry.1, entry.2) {
            (true, true) => ws.push(entry),
            (true, false) => rs.push(entry),
            (false, true) => wn.push(entry),
            (false, false) => rn.push(entry),
        }
    }
    let num_req = (1 + ws.len() + rs.len()) as u8;
    let num_ro_signed = rs.len() as u8;
    let num_ro_unsigned = rn.len() as u8;
    map.extend(ws);
    map.extend(rs);
    map.extend(wn);
    map.extend(rn);
    if map.len() > 64 {
        return Err(format!("v2 account count {} exceeds 64", map.len()));
    }
    let keys: Vec<Pubkey> = map.iter().map(|e| e.0).collect();
    let idx_of = |k: Pubkey| -> Result<u8, String> {
        keys.iter()
            .position(|x| *x == k)
            .map(|i| i as u8)
            .ok_or_else(|| "missing account index".to_string())
    };

    // Match transaction_v1.rs default 256 KiB heap for 1-signer transactions (including
    // verifier close_checkpoint, whose bump allocator touches the 256 KiB heap top);
    // 2-signer transactions (e.g. cosigned SPL deposit) keep heap_size absent unless requested.
    if num_req == 1 && heap_size.is_none() {
        heap_size = Some(256 * 1024);
    }

    let mut config_mask: u32 = 0x0c; // bit 2 (cu_limit) + bit 3 (loaded_accounts_data_size_limit)
    if priority_fee.is_some() {
        config_mask |= 0x03; // bits 0 and 1
    }
    if heap_size.is_some() {
        config_mask |= 0x10; // bit 4
    }

    let mut msg = Vec::with_capacity(512);
    msg.push(TX_VERSION_V2);
    msg.push(num_req);
    msg.push(num_ro_signed);
    msg.push(num_ro_unsigned);
    msg.extend_from_slice(&config_mask.to_le_bytes());
    msg.extend_from_slice(&blockhash);
    msg.push(body.len() as u8);
    msg.push(keys.len() as u8);
    for k in &keys {
        msg.extend_from_slice(&k.to_bytes());
    }
    if let Some(pf) = priority_fee {
        msg.extend_from_slice(&pf.to_le_bytes());
    }
    msg.extend_from_slice(&cu_limit.to_le_bytes());
    msg.extend_from_slice(&DEFAULT_LOADED_ACCOUNTS_DATA_SIZE_LIMIT.to_le_bytes());
    if let Some(hs) = heap_size {
        msg.extend_from_slice(&hs.to_le_bytes());
    }

    // SIMD-0385: ALL instruction headers first, THEN ALL instruction bodies.
    for ix in &body {
        if ix.accounts.len() > 255 || ix.data.len() > usize::from(u16::MAX) {
            return Err("v2 instruction accounts or data too large".into());
        }
        msg.push(idx_of(ix.program_id)?);
        msg.push(ix.accounts.len() as u8);
        msg.extend_from_slice(&(ix.data.len() as u16).to_le_bytes());
    }
    for ix in &body {
        for acc in &ix.accounts {
            msg.push(idx_of(acc.pubkey)?);
        }
        msg.extend_from_slice(&ix.data);
    }

    Ok((msg, keys, num_req))
}

pub fn assemble_v2_wire(message: &[u8], typed_sigs: &[&[u8]]) -> Result<Vec<u8>, String> {
    let total = message.len() + typed_sigs.iter().map(|s| s.len()).sum::<usize>();
    if total > MAX_V2_WIRE_BYTES {
        return Err(format!(
            "v2 wire packet {} bytes exceeds Edgenet cap {}",
            total, MAX_V2_WIRE_BYTES
        ));
    }
    let mut wire = Vec::with_capacity(total);
    wire.extend_from_slice(message);
    for s in typed_sigs {
        wire.extend_from_slice(s);
    }
    Ok(wire)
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
    if usize::from(num_req) != signers.len() {
        return Err(format!(
            "v2 signer count mismatch: message requires {}, got {}",
            num_req,
            signers.len()
        ));
    }
    let mut sig_vecs: Vec<Vec<u8>> = Vec::with_capacity(signers.len());
    for i in 0..usize::from(num_req) {
        let need_pk = keys[i];
        let sk = signers
            .iter()
            .find(|s| s.pubkey() == need_pk)
            .ok_or_else(|| format!("missing ML-DSA-44 signer for {need_pk}"))?;
        sig_vecs.push(sk.sign_typed(&msg)?);
    }
    let refs: Vec<&[u8]> = sig_vecs.iter().map(|v| v.as_slice()).collect();
    let wire = assemble_v2_wire(&msg, &refs)?;
    let txid = txid_hex(&msg);
    Ok((wire, msg, txid))
}

#[derive(Debug, Clone)]
pub struct DecodedV2Config {
    pub priority_fee: Option<u64>,
    pub cu_limit: Option<u32>,
    pub loaded_accounts_data_size_limit: Option<u32>,
    pub heap_size: Option<u32>,
}

#[derive(Debug, Clone)]
pub struct DecodedV2Ix {
    pub program_id: Pubkey,
    pub program_is_signer: bool,
    pub program_is_writable: bool,
    pub accounts: Vec<(Pubkey, bool, bool)>,
    pub data: Vec<u8>,
}

#[derive(Debug, Clone)]
pub struct DecodedV2Message {
    pub num_required_signatures: u8,
    pub num_readonly_signed_accounts: u8,
    pub num_readonly_unsigned_accounts: u8,
    pub keys: Vec<Pubkey>,
    pub recent_blockhash: [u8; 32],
    pub config: DecodedV2Config,
    pub instructions: Vec<DecodedV2Ix>,
}

pub fn decode_v2_message(raw: &[u8]) -> Result<DecodedV2Message, String> {
    let mut pos = 0usize;
    let take_u8 = |p: &mut usize| -> Result<u8, String> {
        let b = *raw.get(*p).ok_or("v2 message truncated")?;
        *p += 1;
        Ok(b)
    };
    let take_slice = |p: &mut usize, n: usize| -> Result<&[u8], String> {
        let end = p.checked_add(n).ok_or("v2 length overflow")?;
        let s = raw.get(*p..end).ok_or("v2 message truncated")?;
        *p = end;
        Ok(s)
    };

    if take_u8(&mut pos)? != TX_VERSION_V2 {
        return Err("expected Solana v2 message prefix 0x82".into());
    }
    let num_required_signatures = take_u8(&mut pos)?;
    let num_readonly_signed_accounts = take_u8(&mut pos)?;
    let num_readonly_unsigned_accounts = take_u8(&mut pos)?;
    let config_mask = u32::from_le_bytes(take_slice(&mut pos, 4)?.try_into().unwrap());
    let recent_blockhash: [u8; 32] = take_slice(&mut pos, 32)?.try_into().unwrap();
    let ix_count = usize::from(take_u8(&mut pos)?);
    let key_count = usize::from(take_u8(&mut pos)?);

    if num_required_signatures == 0
        || num_readonly_signed_accounts >= num_required_signatures
        || usize::from(num_required_signatures) + usize::from(num_readonly_unsigned_accounts)
            > key_count
    {
        return Err("invalid v2 message header".into());
    }

    let mut keys = Vec::with_capacity(key_count);
    let mut seen = std::collections::BTreeSet::new();
    for _ in 0..key_count {
        let kb: [u8; 32] = take_slice(&mut pos, 32)?.try_into().unwrap();
        let pk = Pubkey::new_from_array(kb);
        if !seen.insert(pk) {
            return Err("duplicate static account key in v2 message".into());
        }
        keys.push(pk);
    }

    if (config_mask & !0x1f) != 0 {
        return Err(format!("unsupported v2 config_mask bits: 0x{config_mask:08x}"));
    }
    let priority_fee = match config_mask & 0x03 {
        0x00 => None,
        0x03 => Some(u64::from_le_bytes(take_slice(&mut pos, 8)?.try_into().unwrap())),
        _ => return Err("invalid half-set priority_fee bits in config_mask".into()),
    };
    let cu_limit = if (config_mask & 0x04) != 0 {
        Some(u32::from_le_bytes(take_slice(&mut pos, 4)?.try_into().unwrap()))
    } else {
        None
    };
    let loaded_accounts_data_size_limit = if (config_mask & 0x08) != 0 {
        Some(u32::from_le_bytes(take_slice(&mut pos, 4)?.try_into().unwrap()))
    } else {
        None
    };
    let heap_size = if (config_mask & 0x10) != 0 {
        Some(u32::from_le_bytes(take_slice(&mut pos, 4)?.try_into().unwrap()))
    } else {
        None
    };

    let key_meta = |idx: usize| -> Result<(Pubkey, bool, bool), String> {
        let pk = *keys.get(idx).ok_or("account index out of bounds")?;
        let signers = usize::from(num_required_signatures);
        let ro_signed = usize::from(num_readonly_signed_accounts);
        let ro_unsigned = usize::from(num_readonly_unsigned_accounts);
        let is_signer = idx < signers;
        let is_writable = if is_signer {
            idx < signers - ro_signed
        } else {
            idx < key_count - ro_unsigned
        };
        Ok((pk, is_signer, is_writable))
    };

    let mut hdrs: Vec<(usize, usize, usize)> = Vec::with_capacity(ix_count);
    for _ in 0..ix_count {
        let prog_idx = usize::from(take_u8(&mut pos)?);
        let acct_len = usize::from(take_u8(&mut pos)?);
        let data_len = usize::from(u16::from_le_bytes(take_slice(&mut pos, 2)?.try_into().unwrap()));
        hdrs.push((prog_idx, acct_len, data_len));
    }

    let mut instructions = Vec::with_capacity(ix_count);
    for (prog_idx, acct_len, data_len) in hdrs {
        let (program_id, program_is_signer, program_is_writable) = key_meta(prog_idx)?;
        let acct_indices = take_slice(&mut pos, acct_len)?;
        let mut accounts = Vec::with_capacity(acct_len);
        for &idx in acct_indices {
            accounts.push(key_meta(usize::from(idx))?);
        }
        let data = take_slice(&mut pos, data_len)?.to_vec();
        instructions.push(DecodedV2Ix {
            program_id,
            program_is_signer,
            program_is_writable,
            accounts,
            data,
        });
    }

    if pos != raw.len() {
        return Err("trailing bytes in v2 message".into());
    }

    Ok(DecodedV2Message {
        num_required_signatures,
        num_readonly_signed_accounts,
        num_readonly_unsigned_accounts,
        keys,
        recent_blockhash,
        config: DecodedV2Config {
            priority_fee,
            cu_limit,
            loaded_accounts_data_size_limit,
            heap_size,
        },
        instructions,
    })
}
'''


def patch_file(path: Path, fn):
    t = path.read_text()
    t2 = fn(t)
    path.write_text(t2)
    print("patched", path.relative_to(ROOT))


def rep(t: str, old: str, new: str, count: int = 1) -> str:
    n = t.count(old)
    assert n == count, f"expected {count} occurrence(s) of {old[:80]!r}, found {n}"
    return t.replace(old, new)


# 0. Write pq_v2.rs into both v2-wallet-service and cli-wallet, and add deps to their Cargo.toml
(ROOT / "v2-wallet-service/src/pq_v2.rs").write_text(PQ_V2_RS)
(ROOT / "docs/v2-128/cli-wallet/src/pq_v2.rs").write_text(PQ_V2_RS)
print("wrote pq_v2.rs into v2-wallet-service and cli-wallet")

DEPS_BLOCK = '''blake3 = "1.8"
curve25519-dalek = "4"
fips204 = "0.5.2"
'''

patch_file(
    ROOT / "v2-wallet-service/Cargo.toml",
    lambda t: rep(t, 'base64 = "0.22"\n', 'base64 = "0.22"\n' + DEPS_BLOCK),
)
patch_file(
    ROOT / "docs/v2-128/cli-wallet/Cargo.toml",
    lambda t: rep(t, 'base64 = "0.22"\n', 'base64 = "0.22"\n' + DEPS_BLOCK),
)


# 1. Patch v2-wallet-service/src/lib.rs (shared ML-DSA-44 key helpers + v2 cosigner)
def patch_service_lib(t: str) -> str:
    t = rep(
        t,
        "use ed25519_dalek::{Signature as Ed25519Signature, Signer, SigningKey, VerifyingKey};\n",
        "pub mod pq_v2;\npub use pq_v2::MlDsa44Key;\n",
    )
    t = rep(
        t,
        """pub fn pk_of(k: &SigningKey) -> Pubkey {
    Pubkey::new_from_array(k.verifying_key().to_bytes())
}""",
        """pub fn pk_of(k: &MlDsa44Key) -> Pubkey {
    k.pubkey()
}""",
    )
    t = rep(
        t,
        """pub fn load_key(path: &Path) -> SigningKey {
    let raw = fs::read(path).expect("read key");
    let seed: [u8; 32] = if raw.len() == 32 {
        raw.try_into().unwrap()
    } else {
        let arr: Vec<u8> = serde_json::from_slice(&raw).unwrap();
        arr[..32].try_into().unwrap()
    };
    SigningKey::from_bytes(&seed)
}""",
        """pub fn load_key(path: &Path) -> MlDsa44Key {
    MlDsa44Key::load_file(path)
}""",
    )
    # validate_cosign_structural: accept v2 message (0x82) and enforce every structural check
    t = rep(
        t,
        """    let msg = decode_v0_message(raw)?;
    if msg.num_required_signatures != 2 || msg.num_readonly_signed_accounts != 1 {
        return Err(
            "sponsored deposit requires exactly 2 signers (1 writable sponsor, 1 readonly user)"
                .into(),
        );
    }
    if msg.keys[0] != policy.sponsor_pk {
        return Err("fee payer (key[0]) must be the configured deposit sponsor".into());
    }
    let user_authority = msg.keys[1];
    if user_authority == policy.sponsor_pk {
        return Err("user authority cannot alias deposit sponsor".into());
    }

    let cb_id = p(COMPUTE_BUDGET);
    let mut seen_cu_limit: Option<u32> = None;
    let mut seen_cu_price: Option<u64> = None;
    let mut pool_ix_idx: Option<usize> = None;

    for (idx, ix) in msg.instructions.iter().enumerate() {
        // W4: program_id accounts must never be marked writable or signer.
        if ix.program_is_signer || ix.program_is_writable {
            return Err("program_id account must be readonly and non-signer in sponsored deposit".into());
        }
        if ix.program_id == cb_id {
            if !ix.accounts.is_empty() {
                return Err("ComputeBudget instruction must have zero accounts".into());
            }
            match ix.data.first().copied() {
                Some(2) if ix.data.len() == 5 => {
                    if seen_cu_limit.is_some() {
                        return Err("duplicate SetComputeUnitLimit instruction".into());
                    }
                    let units = u32::from_le_bytes(ix.data[1..5].try_into().unwrap());
                    if units == 0 || units > STRICT_CU_LIMIT {
                        return Err("ComputeUnitLimit out of bounds".into());
                    }
                    seen_cu_limit = Some(units);
                }
                Some(3) if ix.data.len() == 9 => {
                    if seen_cu_price.is_some() {
                        return Err("duplicate SetComputeUnitPrice instruction".into());
                    }
                    let micro_lamports = u64::from_le_bytes(ix.data[1..9].try_into().unwrap());
                    seen_cu_price = Some(micro_lamports);
                }
                _ => {
                    return Err("disallowed ComputeBudget instruction in sponsored deposit".into());
                }
            }
        } else if ix.program_id == policy.pool {
            if pool_ix_idx.is_some() {
                return Err("multiple Pool instructions in sponsored deposit".into());
            }
            pool_ix_idx = Some(idx);
        } else {
            return Err(format!(
                "disallowed program {} in sponsored deposit",
                ix.program_id
            ));
        }
    }

    let pool_ix_idx = pool_ix_idx.ok_or("missing Pool AS2D instruction")?;
    // W1: Require an explicit SetComputeUnitLimit so Agave's default CU grant cannot exceed the fee cap.
    let cu_limit = seen_cu_limit
        .ok_or("sponsored deposit requires explicit SetComputeUnitLimit instruction")?;
    let cu_price = seen_cu_price.unwrap_or(0);
    let priority_lamports_u128 =
        (u128::from(cu_price) * u128::from(cu_limit)).div_ceil(1_000_000);
    if priority_lamports_u128 > u128::from(policy.max_priority_lamports) {
        return Err("sponsored deposit priority fee exceeds sponsor limit".into());
    }
    let priority_lamports = priority_lamports_u128 as u64;""",
        """    let v2 = pq_v2::decode_v2_message(raw)?;
    let msg = DecodedV0Message {
        num_required_signatures: v2.num_required_signatures,
        num_readonly_signed_accounts: v2.num_readonly_signed_accounts,
        num_readonly_unsigned_accounts: v2.num_readonly_unsigned_accounts,
        keys: v2.keys,
        recent_blockhash: v2.recent_blockhash,
        instructions: v2
            .instructions
            .into_iter()
            .map(|ix| DecodedCompiledIx {
                program_id: ix.program_id,
                program_is_signer: ix.program_is_signer,
                program_is_writable: ix.program_is_writable,
                accounts: ix.accounts,
                data: ix.data,
            })
            .collect(),
    };
    if msg.num_required_signatures != 2 || msg.num_readonly_signed_accounts != 1 {
        return Err(
            "sponsored deposit requires exactly 2 signers (1 writable sponsor, 1 readonly user)"
                .into(),
        );
    }
    if msg.keys[0] != policy.sponsor_pk {
        return Err("fee payer (key[0]) must be the configured deposit sponsor".into());
    }
    let user_authority = msg.keys[1];
    if user_authority == policy.sponsor_pk {
        return Err("user authority cannot alias deposit sponsor".into());
    }
    let cu_limit = v2
        .config
        .cu_limit
        .ok_or("sponsored deposit requires explicit v2 compute_unit_limit")?;
    if cu_limit == 0 || cu_limit > STRICT_CU_LIMIT {
        return Err("ComputeUnitLimit out of bounds".into());
    }
    if v2.config.heap_size.is_some() {
        return Err("disallowed heap_size in sponsored deposit".into());
    }
    let priority_lamports = v2.config.priority_fee.unwrap_or(0);
    if priority_lamports > policy.max_priority_lamports {
        return Err("sponsored deposit priority fee exceeds sponsor limit".into());
    }

    let mut pool_ix_idx: Option<usize> = None;
    for (idx, ix) in msg.instructions.iter().enumerate() {
        if ix.program_is_signer || ix.program_is_writable {
            return Err("program_id account must be readonly and non-signer in sponsored deposit".into());
        }
        if ix.program_id == policy.pool {
            if pool_ix_idx.is_some() {
                return Err("multiple Pool instructions in sponsored deposit".into());
            }
            pool_ix_idx = Some(idx);
        } else {
            return Err(format!(
                "disallowed program {} in sponsored deposit",
                ix.program_id
            ));
        }
    }
    let pool_ix_idx = pool_ix_idx.ok_or("missing Pool AS2D instruction")?;""",
    )
    t = rep(t, "    pub sponsor: SigningKey,\n", "    pub sponsor: MlDsa44Key,\n")
    t = rep(
        t,
        """    // Step 4: Require and verify the depositor's Ed25519 signature over the exact v0 message.
    let Some(user_sig_hex) = req_v.get("user_signature").and_then(Value::as_str) else {
        respond(
            stream,
            400,
            "application/json",
            br#"{"error":"missing user_signature"}"#,
        );
        return;
    };
    let user_sig_bytes: [u8; 64] = match hex_decode_fixed(user_sig_hex) {
        Ok(b) => b,
        Err(_) => {
            respond(
                stream,
                400,
                "application/json",
                br#"{"error":"bad user_signature hex"}"#,
            );
            return;
        }
    };
    let user_vk = match VerifyingKey::from_bytes(&validated.user_authority.to_bytes()) {
        Ok(vk) => vk,
        Err(_) => {
            respond(
                stream,
                400,
                "application/json",
                br#"{"error":"invalid user pubkey"}"#,
            );
            return;
        }
    };
    let user_ed_sig = Ed25519Signature::from_bytes(&user_sig_bytes);
    if user_vk.verify_strict(&raw, &user_ed_sig).is_err() {
        respond(
            stream,
            400,
            "application/json",
            br#"{"error":"invalid user_signature"}"#,
        );
        return;
    }""",
        """    // Step 4: Require and verify the depositor's ML-DSA-44 typed signature over the v2 message.
    let Some(user_sig_hex) = req_v.get("user_signature").and_then(Value::as_str) else {
        respond(
            stream,
            400,
            "application/json",
            br#"{"error":"missing user_signature"}"#,
        );
        return;
    };
    let user_sig_bytes: Vec<u8> = match hex_decode(user_sig_hex) {
        Ok(b) => b,
        Err(_) => {
            respond(
                stream,
                400,
                "application/json",
                br#"{"error":"bad user_signature hex"}"#,
            );
            return;
        }
    };
    if pq_v2::verify_typed_sig(&validated.user_authority, &raw, &user_sig_bytes).is_err() {
        respond(
            stream,
            400,
            "application/json",
            br#"{"error":"invalid user_signature"}"#,
        );
        return;
    }""",
    )
    t = rep(
        t,
        """    // Step 6: Sign and simulate the complete 2-signer transaction; reservation rolls back on drop if sim fails.
    let sp_sig = cfg.sponsor.sign(&raw).to_bytes();
    let mut wire = Vec::with_capacity(1 + 64 + 64 + raw.len());
    wire.push(2u8);
    wire.extend_from_slice(&sp_sig);
    wire.extend_from_slice(&user_sig_bytes);
    wire.extend_from_slice(&raw);""",
        """    // Step 6: Sign and simulate the complete 2-signer v2 ML-DSA-44 transaction.
    let sp_sig = match cfg.sponsor.sign_typed(&raw) {
        Ok(s) => s,
        Err(e) => {
            let body = json!({"error": format!("sponsor ML-DSA-44 sign failed: {e}")}).to_string();
            respond(stream, 500, "application/json", body.as_bytes());
            return;
        }
    };
    let wire = match pq_v2::assemble_v2_wire(&raw, &[&sp_sig, &user_sig_bytes]) {
        Ok(w) => w,
        Err(e) => {
            let body = json!({"error": format!("v2 wire assemble failed: {e}")}).to_string();
            respond(stream, 400, "application/json", body.as_bytes());
            return;
        }
    };""",
    )
    t = rep(
        t,
        "    if let Err((code, why)) = reservation.commit(encode_base58(&sp_sig)) {",
        "    if let Err((code, why)) = reservation.commit(pq_v2::txid_hex(&raw)) {",
    )
    return t


patch_file(ROOT / "v2-wallet-service/src/lib.rs", patch_service_lib)


# 2. Patch v2-wallet-service/src/bin/relayer_v2.rs
def patch_relayer(t: str) -> str:
    t = rep(
        t,
        "use ed25519_dalek::{Signer, SigningKey};\n",
        "use v2_wallet_service::{pq_v2, MlDsa44Key};\n",
    )
    # 8,192 B v2 packet with 1 ML-DSA-44 typed signature (3,734 B) and 190 B message/upload header
    # allows up to 4,268 B per write; 4,200 B achieves the mathematical minimum of 16 write txs
    # for the 66,220-byte staged proof+afterstate (down from 19 in 4 KB v1).
    t = rep(
        t,
        "const UPLOAD_WRITE_CHUNK: usize = 3600;",
        "const UPLOAD_WRITE_CHUNK: usize = 4200;",
    )
    t = rep(
        t,
        """fn send_v1_tx_inner(
    endpoint: &str,
    ixs: &[Instruction],
    signers: &[&SigningKey],
    finalize: bool,
    fetch_meta: bool,
) -> Result<(String, u64, Option<Vec<u8>>, Option<u64>), String> {""",
        """fn send_v1_tx_inner(
    endpoint: &str,
    ixs: &[Instruction],
    signers: &[&MlDsa44Key],
    finalize: bool,
    fetch_meta: bool,
) -> Result<(String, u64, Option<Vec<u8>>, Option<u64>), String> {""",
    )
    t = rep(
        t,
        """        let bh = get_blockhash_cached(endpoint, attempt > 0)?;
        let msg = aspis_wallet::transaction_v1::message(ixs, payer_pk, bh)
            .map_err(|e| format!("v1 message: {e:?}"))?;
        let raw_msg = msg.serialize();
        let sigs: Vec<[u8; 64]> = signers
            .iter()
            .map(|s| s.sign(&raw_msg).to_bytes())
            .collect();
        let wire = aspis_wallet::transaction_v1::wire(msg, sigs)
            .map_err(|e| format!("v1 wire: {e:?}"))?;""",
        """        let _ = payer_pk;
        let bh = get_blockhash_cached(endpoint, attempt > 0)?;
        let (wire, _raw_msg, _txid) = pq_v2::build_signed_v2_wire(ixs, signers, bh)?;""",
    )
    t = rep(
        t,
        'json!([sig, {"encoding":"json","commitment":tx_commit,"maxSupportedTransactionVersion":1}]),',
        'json!([sig, {"encoding":"json","commitment":tx_commit,"maxSupportedTransactionVersion":2}]),',
    )
    t = rep(
        t,
        """fn send_v1_tx(
    endpoint: &str,
    ixs: &[Instruction],
    signers: &[&SigningKey],""",
        """fn send_v1_tx(
    endpoint: &str,
    ixs: &[Instruction],
    signers: &[&MlDsa44Key],""",
    )
    t = rep(
        t,
        """fn send_v1_tx_confirmed_with_meta(
    endpoint: &str,
    ixs: &[Instruction],
    signers: &[&SigningKey],""",
        """fn send_v1_tx_confirmed_with_meta(
    endpoint: &str,
    ixs: &[Instruction],
    signers: &[&MlDsa44Key],""",
    )
    t = rep(
        t,
        "    funding: SigningKey,\n    deposit_sponsor: Option<SigningKey>,",
        "    funding: MlDsa44Key,\n    deposit_sponsor: Option<MlDsa44Key>,",
    )
    t = rep(
        t,
        """fn stage_proof_parallel<F>(
    rpc: &dyn UploadRpc,
    upload_prog: Pubkey,
    proof_pk: Pubkey,
    base_kp: &SigningKey,""",
        """fn stage_proof_parallel<F>(
    rpc: &dyn UploadRpc,
    upload_prog: Pubkey,
    proof_pk: Pubkey,
    base_kp: &MlDsa44Key,""",
    )
    t = rep(
        t,
        """            let wix = upload_write_ix(upload_prog, proof_pk, base_pk, seed_str, offset, chunk);
            let msg = aspis_wallet::transaction_v1::message(&[wix], base_pk, bh)
                .map_err(|e| format!("v1 message chunk {idx}: {e:?}"))?;
            let raw_msg = msg.serialize();
            let sig_bytes = base_kp.sign(&raw_msg).to_bytes();
            let expected_sig = encode_base58(&sig_bytes);
            let wire = aspis_wallet::transaction_v1::wire(msg, vec![sig_bytes])
                .map_err(|e| format!("v1 wire chunk {idx}: {e:?}"))?;""",
        """            let wix = upload_write_ix(upload_prog, proof_pk, base_pk, seed_str, offset, chunk);
            let (wire, _raw_msg, expected_sig) =
                pq_v2::build_signed_v2_wire(&[wix], &[base_kp], bh)
                    .map_err(|e| format!("v2 wire chunk {idx}: {e}"))?;""",
    )
    t = rep(
        t,
        "    base_kp: &SigningKey,\n    seed_str: &str,\n    proof_pk: Pubkey,",
        "    base_kp: &MlDsa44Key,\n    seed_str: &str,\n    proof_pk: Pubkey,",
    )
    # Replace all non-test SigningKey::from_bytes calls in relayer_v2.rs (before top-level #[cfg(test)])
    test_pos = t.index("\n#[cfg(test)]\n")
    head, tail = t[:test_pos], t[test_pos:]
    assert head.count("SigningKey::from_bytes(") == 8, head.count("SigningKey::from_bytes(")
    head = head.replace("SigningKey::from_bytes(", "MlDsa44Key::from_bytes(")
    return head + tail


patch_file(ROOT / "v2-wallet-service/src/bin/relayer_v2.rs", patch_relayer)


# 3. Patch v2-wallet-service/src/bin/setup_v2.rs
def patch_setup(t: str) -> str:
    t = rep(
        t,
        "use ed25519_dalek::{Signer, SigningKey};\n",
        "use v2_wallet_service::{pq_v2, MlDsa44Key};\n",
    )
    t = rep(
        t,
        """fn load_key(path: &Path) -> SigningKey {
    let raw = fs::read(path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
    let seed: [u8; 32] = if raw.len() == 32 {
        raw.try_into().unwrap()
    } else {
        let arr: Vec<u8> = serde_json::from_slice(&raw).unwrap();
        arr[..32].try_into().unwrap()
    };
    SigningKey::from_bytes(&seed)
}
fn pk_of(k: &SigningKey) -> Pubkey {
    Pubkey::new_from_array(k.verifying_key().to_bytes())
}""",
        """fn load_key(path: &Path) -> MlDsa44Key {
    MlDsa44Key::load_file(path)
}
fn pk_of(k: &MlDsa44Key) -> Pubkey {
    k.pubkey()
}""",
    )
    t = rep(
        t,
        """fn send_and_finalize(endpoint: &str, label: &str, ixs: &[Instruction], signers: &[&SigningKey]) -> Result<(String, u64), String> {
    let payer_pk = pk_of(signers[0]);
    let bh_s = rpc_call(endpoint, "getLatestBlockhash", json!([{"commitment":"confirmed"}]))?["value"]["blockhash"]
        .as_str()
        .ok_or("blockhash")?
        .to_string();
    let bh = Hash::from_str(&bh_s).map_err(|e| format!("{e}"))?;
    let msg = VersionedMessage::V0(
        v0::Message::try_compile(&payer_pk, ixs, &[], bh).map_err(|e| format!("compile {label}: {e:?}"))?,
    );
    let raw_msg = msg.serialize();
    let mut wire = Vec::with_capacity(1 + signers.len() * 64 + raw_msg.len());
    wire.push(signers.len() as u8);
    for s in signers {
        wire.extend_from_slice(&s.sign(&raw_msg).to_bytes());
    }
    wire.extend_from_slice(&raw_msg);
    let sig = rpc_call(
        endpoint,
        "sendTransaction",
        json!([STANDARD.encode(&wire), {"encoding":"base64","preflightCommitment":"confirmed","maxRetries":5}]),
    )?
    .as_str()
    .ok_or("sig")?
    .to_string();
    let deadline = Instant::now() + Duration::from_secs(120);
    while Instant::now() < deadline {
        let st = rpc_call(endpoint, "getSignatureStatuses", json!([[sig], {"searchTransactionHistory": true}]))?;
        let row = &st["value"][0];
        if !row.is_null() {
            if !row["err"].is_null() {
                return Err(format!("{label} ({sig}) failed: {}", row["err"]));
            }
            if row["confirmationStatus"].as_str() == Some("finalized") {
                let tx = rpc_call(endpoint, "getTransaction", json!([sig, {"encoding":"json","commitment":"finalized","maxSupportedTransactionVersion":1}]))?;
                let cu = tx["meta"]["computeUnitsConsumed"].as_u64().unwrap_or(0);
                return Ok((sig, cu));
            }
        }
        thread::sleep(Duration::from_millis(250));
    }
    Err(format!("{label} ({sig}) timed out"))
}""",
        """fn send_and_finalize(endpoint: &str, label: &str, ixs: &[Instruction], signers: &[&MlDsa44Key]) -> Result<(String, u64), String> {
    let bh_s = rpc_call(endpoint, "getLatestBlockhash", json!([{"commitment":"confirmed"}]))?["value"]["blockhash"]
        .as_str()
        .ok_or("blockhash")?
        .to_string();
    let bh = Hash::from_str(&bh_s).map_err(|e| format!("{e}"))?.to_bytes();
    let (wire, _raw_msg, _txid) = pq_v2::build_signed_v2_wire(ixs, signers, bh)
        .map_err(|e| format!("compile/sign {label}: {e}"))?;
    let wire_len = wire.len();
    let sig = rpc_call(
        endpoint,
        "sendTransaction",
        json!([STANDARD.encode(&wire), {"encoding":"base64","preflightCommitment":"confirmed","maxRetries":5}]),
    )?
    .as_str()
    .ok_or("sig")?
    .to_string();
    let deadline = Instant::now() + Duration::from_secs(120);
    while Instant::now() < deadline {
        let st = rpc_call(endpoint, "getSignatureStatuses", json!([[sig], {"searchTransactionHistory": true}]))?;
        let row = &st["value"][0];
        if !row.is_null() {
            if !row["err"].is_null() {
                return Err(format!("{label} ({sig}) failed: {}", row["err"]));
            }
            if row["confirmationStatus"].as_str() == Some("finalized") {
                let tx = rpc_call(endpoint, "getTransaction", json!([sig, {"encoding":"json","commitment":"finalized","maxSupportedTransactionVersion":2}]))?;
                let cu = tx["meta"]["computeUnitsConsumed"].as_u64().unwrap_or(0);
                eprintln!("SETUP_TX {label} {sig} cu={cu} wire={wire_len}");
                return Ok((sig, cu));
            }
        }
        thread::sleep(Duration::from_millis(250));
    }
    Err(format!("{label} ({sig}) timed out"))
}""",
    )
    t = rep(t, "SigningKey::from_bytes(", "MlDsa44Key::from_bytes(", count=3)
    t = rep(t, "Vec<&SigningKey>", "Vec<&MlDsa44Key>")
    return t


patch_file(ROOT / "v2-wallet-service/src/bin/setup_v2.rs", patch_setup)


# 4. Patch v2-wallet-service/src/bin/keeper_v2.rs
def patch_keeper(t: str) -> str:
    test_pos = t.index("#[cfg(test)]")
    head, tail = t[:test_pos], t[test_pos:]
    head = rep(
        head,
        "use ed25519_dalek::{Signature as Ed25519Signature, Signer, SigningKey, Verifier};\n",
        "use v2_wallet_service::{pq_v2, MlDsa44Key};\n",
    )
    head = rep(
        head,
        "const MAX_TX_WIRE_BYTES: usize = 4_096;",
        "const MAX_TX_WIRE_BYTES: usize = 8_192;",
    )
    head = rep(
        head,
        """    fn submit_tx(&self, wire: &[u8]) -> Result<[u8; 64], KeeperError>;
    fn confirm_finalized(
        &self,
        sig: [u8; 64],""",
        """    fn submit_tx(&self, wire: &[u8]) -> Result<[u8; 32], KeeperError>;
    fn confirm_finalized(
        &self,
        sig: [u8; 32],""",
    )
    head = rep(
        head,
        """pub trait KeeperSigner {
    fn fee_payer(&self) -> Pubkey;
    fn sign_message(&self, serialized_message: &[u8]) -> Result<[u8; 64], KeeperError>;
}

struct Ed25519KeeperSigner(SigningKey);

impl KeeperSigner for Ed25519KeeperSigner {
    fn fee_payer(&self) -> Pubkey {
        pk_of(&self.0)
    }

    fn sign_message(&self, serialized_message: &[u8]) -> Result<[u8; 64], KeeperError> {
        Ok(self.0.sign(serialized_message).to_bytes())
    }
}""",
        """pub trait KeeperSigner {
    fn fee_payer(&self) -> Pubkey;
    fn sign_message(&self, serialized_message: &[u8]) -> Result<Vec<u8>, KeeperError>;
}

struct Ed25519KeeperSigner(MlDsa44Key);

impl KeeperSigner for Ed25519KeeperSigner {
    fn fee_payer(&self) -> Pubkey {
        pk_of(&self.0)
    }

    fn sign_message(&self, serialized_message: &[u8]) -> Result<Vec<u8>, KeeperError> {
        self.0
            .sign_typed(serialized_message)
            .map_err(|_| KeeperError::InvalidSignature)
    }
}""",
    )
    head = rep(
        head,
        "    pub transaction_signature: [u8; 64],\n",
        "    pub transaction_signature: [u8; 32],\n",
    )
    head = rep(
        head,
        """fn build_unsigned_tx(
    ixs: &[Instruction],
    payer: Pubkey,
    blockhash: [u8; 32],
) -> Result<(Vec<u8>, Vec<u8>), KeeperError> {
    let bh = Hash::new_from_array(blockhash);
    let msg = VersionedMessage::V0(
        v0::Message::try_compile(&payer, ixs, &[], bh)
            .map_err(|e| KeeperError::SerializationFailed(format!("compile v0: {e:?}")))?,
    );
    let serialized_msg = msg.serialize();
    let mut unsigned_wire = Vec::with_capacity(1 + 64 + serialized_msg.len());
    unsigned_wire.push(1u8);
    unsigned_wire.extend_from_slice(&[0u8; 64]);
    unsigned_wire.extend_from_slice(&serialized_msg);
    if unsigned_wire.len() > MAX_TX_WIRE_BYTES {
        return Err(KeeperError::ImageTooLarge);
    }
    Ok((serialized_msg, unsigned_wire))
}

fn build_signed_wire(
    serialized_msg: &[u8],
    payer: Pubkey,
    sig_bytes: [u8; 64],
) -> Result<Vec<u8>, KeeperError> {
    let vk = ed25519_dalek::VerifyingKey::from_bytes(&payer.to_bytes())
        .map_err(|_| KeeperError::InvalidSignature)?;
    let sig = Ed25519Signature::from_bytes(&sig_bytes);
    vk.verify(serialized_msg, &sig)
        .map_err(|_| KeeperError::InvalidSignature)?;
    let mut wire = Vec::with_capacity(1 + 64 + serialized_msg.len());
    wire.push(1u8);
    wire.extend_from_slice(&sig_bytes);
    wire.extend_from_slice(serialized_msg);
    if wire.len() > MAX_TX_WIRE_BYTES {
        return Err(KeeperError::ImageTooLarge);
    }
    Ok(wire)
}""",
        """fn build_unsigned_tx(
    ixs: &[Instruction],
    payer: Pubkey,
    blockhash: [u8; 32],
) -> Result<(Vec<u8>, Vec<u8>), KeeperError> {
    let (serialized_msg, _keys, _nreq) = pq_v2::compile_v2_message(ixs, payer, blockhash)
        .map_err(|e| KeeperError::SerializationFailed(format!("compile v2: {e}")))?;
    if serialized_msg.len() + pq_v2::ML_DSA_44_TYPED_SIG_LEN > MAX_TX_WIRE_BYTES {
        return Err(KeeperError::ImageTooLarge);
    }
    Ok((serialized_msg.clone(), serialized_msg))
}

fn build_signed_wire(
    serialized_msg: &[u8],
    payer: Pubkey,
    typed_sig: &[u8],
) -> Result<Vec<u8>, KeeperError> {
    pq_v2::verify_typed_sig(&payer, serialized_msg, typed_sig)
        .map_err(|_| KeeperError::InvalidSignature)?;
    pq_v2::assemble_v2_wire(serialized_msg, &[typed_sig])
        .map_err(|_| KeeperError::ImageTooLarge)
}""",
    )
    head = rep(
        head,
        "                signature: encode_base58(&rec.transaction_signature),\n",
        "                signature: hex_encode(&rec.transaction_signature),\n",
        count=2,
    )
    head = rep(
        head,
        """    let sig_bytes = signer.sign_message(&serialized_msg)?;
    let signed_wire = build_signed_wire(&serialized_msg, payer, sig_bytes)?;""",
        """    let typed_sig = signer.sign_message(&serialized_msg)?;
    let signed_wire = build_signed_wire(&serialized_msg, payer, &typed_sig)?;
    let sig_bytes = pq_v2::txid_bytes(&serialized_msg);""",
    )
    head = rep(
        head,
        """    fn submit_tx(&self, wire: &[u8]) -> Result<[u8; 64], KeeperError> {
        let resp = rpc_call(
            &self.endpoint,
            "sendTransaction",
            json!([
                STANDARD.encode(wire),
                {"encoding": "base64", "preflightCommitment": "finalized", "maxRetries": 5}
            ]),
        )
        .map_err(KeeperError::RpcFailed)?;
        let sig_s = resp
            .as_str()
            .ok_or_else(|| KeeperError::RpcFailed("missing signature".into()))?;
        decode_b58_sig(sig_s)
    }

    fn confirm_finalized(
        &self,
        sig: [u8; 64],
        _pool: Pubkey,
        master: Pubkey,
        checkpoint: Pubkey,
    ) -> Result<ConfirmationState, KeeperError> {
        let sig_s = encode_base58(&sig);""",
        """    fn submit_tx(&self, wire: &[u8]) -> Result<[u8; 32], KeeperError> {
        let resp = rpc_call(
            &self.endpoint,
            "sendTransaction",
            json!([
                STANDARD.encode(wire),
                {"encoding": "base64", "preflightCommitment": "finalized", "maxRetries": 5}
            ]),
        )
        .map_err(KeeperError::RpcFailed)?;
        let sig_s = resp
            .as_str()
            .ok_or_else(|| KeeperError::RpcFailed("missing signature".into()))?;
        hex_decode_fixed::<32>(sig_s)
            .map_err(|e| KeeperError::RpcFailed(format!("bad v2 txid hex: {e}")))
    }

    fn confirm_finalized(
        &self,
        sig: [u8; 32],
        _pool: Pubkey,
        master: Pubkey,
        checkpoint: Pubkey,
    ) -> Result<ConfirmationState, KeeperError> {
        let sig_s = hex_encode(&sig);""",
    )
    head = rep(
        head,
        'json!([sig_s, {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 1}]),',
        'json!([sig_s, {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 2}]),',
    )
    return head + tail


patch_file(ROOT / "v2-wallet-service/src/bin/keeper_v2.rs", patch_keeper)


# 5. Patch docs/v2-128/cli-wallet/src/main.rs
def patch_cli(t: str) -> str:
    t = rep(
        t,
        "mod store;\n",
        "mod pq_v2;\nmod store;\nuse pq_v2::MlDsa44Key;\n",
    )
    t = rep(
        t,
        """fn pk_of(k: &SigningKey) -> Pubkey {
    Pubkey::new_from_array(k.verifying_key().to_bytes())
}""",
        """fn load_pq_keypair_seed(path: &Path) -> Result<MlDsa44Key, String> {
    store::check_private_file_mode(path, "key file")?;
    let raw = Zeroizing::new(fs::read(path).map_err(|e| format!("read key: {e}"))?);
    let seed: Zeroizing<[u8; 32]> = if raw.len() == 32 {
        Zeroizing::new(raw.as_slice().try_into().unwrap())
    } else {
        let arr: Zeroizing<Vec<u8>> = Zeroizing::new(
            serde_json::from_slice(&raw).map_err(|e| format!("parse json key: {e}"))?,
        );
        if arr.len() < 32 {
            return Err("json key shorter than 32 bytes".into());
        }
        Zeroizing::new(arr[..32].try_into().unwrap())
    };
    Ok(MlDsa44Key::from_bytes(&seed))
}

fn pk_of_pq(k: &MlDsa44Key) -> Pubkey {
    k.pubkey()
}""",
    )
    t = rep(
        t,
        '"maxSupportedTransactionVersion": 1',
        '"maxSupportedTransactionVersion": 2',
        count=3,
    )
    t = rep(
        t,
        """fn send_and_finalize(
    rpc: &CliRpc,
    ixs: &[Instruction],
    signers: &[&SigningKey],
) -> Result<(String, u64), String> {
    let payer_pk = pk_of(signers[0]);
    let bh_s = rpc
        .call("getLatestBlockhash", json!([{"commitment": "confirmed"}]))?["value"]["blockhash"]
        .as_str()
        .ok_or("blockhash")?
        .to_string();
    let bh = Hash::from_str(&bh_s).map_err(|e| e.to_string())?;
    let msg = VersionedMessage::V0(
        v0::Message::try_compile(&payer_pk, ixs, &[], bh).map_err(|e| format!("{e:?}"))?,
    );
    let raw_msg = msg.serialize();
    let mut wire = Vec::with_capacity(1 + signers.len() * 64 + raw_msg.len());
    wire.push(signers.len() as u8);
    for s in signers {
        wire.extend_from_slice(&s.sign(&raw_msg).to_bytes());
    }
    wire.extend_from_slice(&raw_msg);
    let sig = rpc
        .call(
            "sendTransaction",
            json!([STANDARD.encode(&wire), {"encoding": "base64", "preflightCommitment": "confirmed", "maxRetries": 5}]),
        )?
        .as_str()
        .ok_or("sig")?
        .to_string();
    wait_tx_finalized(rpc, &sig)
}""",
        """fn send_and_finalize(
    rpc: &CliRpc,
    ixs: &[Instruction],
    signers: &[&MlDsa44Key],
) -> Result<(String, u64), String> {
    let bh_s = rpc
        .call("getLatestBlockhash", json!([{"commitment": "confirmed"}]))?["value"]["blockhash"]
        .as_str()
        .ok_or("blockhash")?
        .to_string();
    let bh = Hash::from_str(&bh_s).map_err(|e| e.to_string())?.to_bytes();
    let (wire, _raw_msg, _txid) = pq_v2::build_signed_v2_wire(ixs, signers, bh)?;
    let sig = rpc
        .call(
            "sendTransaction",
            json!([STANDARD.encode(&wire), {"encoding": "base64", "preflightCommitment": "confirmed", "maxRetries": 5}]),
        )?
        .as_str()
        .ok_or("sig")?
        .to_string();
    wait_tx_finalized(rpc, &sig)
}""",
    )
    t = rep(
        t,
        '    let payer_sk = load_keypair_seed(Path::new(req_arg(args, "--payer")?))?;',
        '    let payer_sk = load_pq_keypair_seed(Path::new(req_arg(args, "--payer")?))?;',
    )
    t = rep(
        t,
        "    let user_pk = pk_of(&payer_sk);",
        "    let user_pk = pk_of_pq(&payer_sk);",
    )
    t = rep(
        t,
        """        let bh = Hash::from_str(&bh_s).map_err(|e| e.to_string())?;
        let msg = VersionedMessage::V0(
            v0::Message::try_compile(&sponsor_pk, &ixs, &[], bh).map_err(|e| format!("{e:?}"))?,
        );
        let raw_msg = msg.serialize();
        let user_sig = payer_sk.sign(&raw_msg).to_bytes();
        let body = json!({"message": hex(&raw_msg), "user_signature": hex(&user_sig)})
            .to_string()
            .into_bytes();
        let (st, resp) = curl_json(
            &format!("{cu_url}/cosign-deposit"),
            "POST",
            Some("application/json"),
            Some(&body),
            60,
        )?;
        if st != 200 {
            return Err(format!("cosigner refused ({st})"));
        }
        let co: Value =
            serde_json::from_slice(&resp).map_err(|_| "bad cosigner response".to_string())?;
        let sponsor_sig = unhex_fixed::<64>(co["signature"].as_str().ok_or("cosigner sig")?)?;
        let mut wire = Vec::with_capacity(1 + 128 + raw_msg.len());
        wire.push(2u8);
        wire.extend_from_slice(&sponsor_sig);
        wire.extend_from_slice(&user_sig);
        wire.extend_from_slice(&raw_msg);""",
        """        let bh = Hash::from_str(&bh_s).map_err(|e| e.to_string())?.to_bytes();
        let (raw_msg, _keys, _nreq) = pq_v2::compile_v2_message(&ixs, sponsor_pk, bh)?;
        let user_sig = payer_sk.sign_typed(&raw_msg)?;
        let body = json!({"message": hex(&raw_msg), "user_signature": hex(&user_sig)})
            .to_string()
            .into_bytes();
        let (st, resp) = curl_json(
            &format!("{cu_url}/cosign-deposit"),
            "POST",
            Some("application/json"),
            Some(&body),
            60,
        )?;
        if st != 200 {
            return Err(format!("cosigner refused ({st})"));
        }
        let co: Value =
            serde_json::from_slice(&resp).map_err(|_| "bad cosigner response".to_string())?;
        let sponsor_sig_hex = co["signature"].as_str().ok_or("cosigner sig")?;
        let sponsor_sig = unhex(sponsor_sig_hex)?;
        pq_v2::verify_typed_sig(&sponsor_pk, &raw_msg, &sponsor_sig)?;
        let wire = pq_v2::assemble_v2_wire(&raw_msg, &[&sponsor_sig, &user_sig])?;""",
    )
    return t


patch_file(ROOT / "docs/v2-128/cli-wallet/src/main.rs", patch_cli)
print("edgenet_pq_overlay.py: all patches applied cleanly")
