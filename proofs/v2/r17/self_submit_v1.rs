//! Client-side Transaction V1 self-submission builder for Aspis V2 width-24 payments.
//!
//! Shared between the native CLI wallet (`cli_wallet_v2 --self-submit --payer <key>`) and
//! the browser WebAssembly bundle (`?relayer=0`). Builds and signs Stage 1 (create staging
//! accounts), Stage 2 (19 upload chunks of 3,600 B), Stage 3 (one atomic `[ASC8, ASQ2]`
//! verification + settlement transaction under `1,299,999` CU), and Stage 4 (close staging
//! accounts and optional lamport refund sweep) using no relayer server and zero on-chain
//! program changes.

use aspis_pool::pair_forest_w24::{
    pool_v1_pair_forest_nullifier_marker_24_address, W24_BUMP_HINTS_BYTES,
};
use aspis_pool::{
    pool_v1_native_vault_address, pool_v1_pair_forest_checkpoint_address,
    pool_v1_pair_forest_lane_address, pool_v1_pair_forest_master_address,
    pool_v1_root_page_address, pool_v1_vault_authority_address,
    pool_v1_vault_token_account_address,
    registry::{
        pool_v1_verifier_entry_address, pool_v1_verifier_entry_v2_address,
        pool_v1_verifier_registry_address, pool_v1_verifier_registry_v2_address,
    },
    LEGACY_SPL_TOKEN_PROGRAM_ID, NATIVE_SOL_ASSET_MINT,
};
use aspis_r1_cost_probe::f5w24_format::PROOF_BYTES;
use aspis_statement::pool_v1::f5w24_types::{
    PairForestTerminalRequest24, PairVerifiedAfterstate24, PaymentPublic24,
    ROOT_PAGE_24_CAPACITY, TERMINAL_REQUEST_24_BYTES, TREE_STATE_24_BYTES,
};
use aspis_statement::pool_v1::POOL_V1_DELIVERY_CARRIER_PROGRAM;
use aspis_statement::poseidon24::encode_digest24_canonical;
#[cfg(target_arch = "wasm32")]
use base64::{engine::general_purpose::STANDARD, Engine as _};
use ed25519_dalek::{Signer, SigningKey};
#[cfg(target_arch = "wasm32")]
use serde_json::{json, Value};
use solana_address_v1::Address;
use solana_hash_v1::Hash as V1Hash;
use solana_instruction_v1::{AccountMeta as V1AccountMeta, Instruction as V1Instruction};
use solana_message_v1::{v1, VersionedMessage};
use solana_program::{
    instruction::{AccountMeta, Instruction},
    pubkey::Pubkey,
    sysvar,
};
use solana_signature_v1::Signature as V1Signature;
use solana_transaction_v1::versioned::VersionedTransaction;
#[cfg(target_arch = "wasm32")]
use std::str::FromStr;

pub const V2_RELAY_MAGIC: &[u8; 8] = b"AS2REL01";
pub const UPLOAD_WRITE_CHUNK: usize = 3600;
pub const VCHECK_ACCOUNT_BYTES: usize = 1768;
pub const STRICT_CU_LIMIT: u32 = 1_299_999;
pub const MAX_V1_WIRE_BYTES: usize = 4096;

#[derive(Clone, Debug)]
pub struct ParsedRelayBody {
    pub request_bytes: [u8; TERMINAL_REQUEST_24_BYTES],
    pub request: PairForestTerminalRequest24,
    pub afterstate_bytes: Vec<u8>,
    pub afterstate: PairVerifiedAfterstate24,
    pub proof: Vec<u8>,
    pub hints: [u8; W24_BUMP_HINTS_BYTES],
    pub carrier: Vec<u8>,
}

pub fn parse_relay_body(body: &[u8]) -> Result<ParsedRelayBody, String> {
    let min_len = 8
        + TERMINAL_REQUEST_24_BYTES
        + TREE_STATE_24_BYTES
        + PROOF_BYTES
        + W24_BUMP_HINTS_BYTES
        + 2;
    if body.len() < min_len || &body[0..8] != V2_RELAY_MAGIC {
        return Err("invalid AS2REL01 submission framing".into());
    }
    let mut off = 8;
    let request_bytes: [u8; TERMINAL_REQUEST_24_BYTES] = body
        [off..off + TERMINAL_REQUEST_24_BYTES]
        .try_into()
        .map_err(|_| "request slice")?;
    off += TERMINAL_REQUEST_24_BYTES;
    let request =
        PairForestTerminalRequest24::decode(&request_bytes).map_err(|_| "bad request24")?;
    let afterstate_bytes = body[off..off + TREE_STATE_24_BYTES].to_vec();
    off += TREE_STATE_24_BYTES;
    let afterstate =
        PairVerifiedAfterstate24::decode(&afterstate_bytes).map_err(|_| "bad afterstate24")?;
    if afterstate.next_pair_index == 0 {
        return Err("invalid afterstate next_pair_index 0".into());
    }
    let proof = body[off..off + PROOF_BYTES].to_vec();
    off += PROOF_BYTES;
    let hints: [u8; W24_BUMP_HINTS_BYTES] = body[off..off + W24_BUMP_HINTS_BYTES]
        .try_into()
        .map_err(|_| "hints slice")?;
    off += W24_BUMP_HINTS_BYTES;
    let carrier_len = u16::from_le_bytes(
        body[off..off + 2]
            .try_into()
            .map_err(|_| "carrier length")?,
    ) as usize;
    off += 2;
    if body.len() != off + carrier_len {
        return Err("carrier length framing mismatch".into());
    }
    let carrier = body[off..off + carrier_len].to_vec();
    Ok(ParsedRelayBody {
        request_bytes,
        request,
        afterstate_bytes,
        afterstate,
        proof,
        hints,
        carrier,
    })
}

fn ro(k: Pubkey) -> AccountMeta {
    AccountMeta::new_readonly(k, false)
}

fn rw(k: Pubkey) -> AccountMeta {
    AccountMeta::new(k, false)
}

fn signer(k: Pubkey, writable: bool) -> AccountMeta {
    if writable {
        AccountMeta::new(k, true)
    } else {
        AccountMeta::new_readonly(k, true)
    }
}

fn to_v1_ix(ix: &Instruction) -> Result<V1Instruction, String> {
    if ix.data.len() > usize::from(u16::MAX) {
        return Err("instruction data exceeds u16".into());
    }
    Ok(V1Instruction {
        program_id: Address::from(ix.program_id.to_bytes()),
        accounts: ix
            .accounts
            .iter()
            .map(|m| V1AccountMeta {
                pubkey: Address::from(m.pubkey.to_bytes()),
                is_signer: m.is_signer,
                is_writable: m.is_writable,
            })
            .collect(),
        data: ix.data.clone(),
    })
}

pub fn compile_v1_message(
    ixs: &[Instruction],
    payer: Pubkey,
    blockhash: [u8; 32],
    cu_limit: u32,
) -> Result<VersionedMessage, String> {
    let v1_ixs: Vec<V1Instruction> = ixs.iter().map(to_v1_ix).collect::<Result<_, _>>()?;
    let config = v1::TransactionConfig::empty()
        .with_priority_fee(0)
        .with_compute_unit_limit(cu_limit)
        .with_loaded_accounts_data_size_limit(8 * 1024 * 1024)
        .with_heap_size(256 * 1024);
    let m = v1::Message::try_compile_with_config(
        &Address::from(payer.to_bytes()),
        &v1_ixs,
        V1Hash::new_from_array(blockhash),
        config,
    )
    .map_err(|e| format!("v1 message compile failed: {e:?}"))?;
    if m.account_keys.len() > 64 {
        return Err("v1 message exceeds 64 account keys".into());
    }
    let vm = VersionedMessage::V1(m);
    vm.sanitize()
        .map_err(|e| format!("v1 message sanitize failed: {e:?}"))?;
    Ok(vm)
}

pub fn build_and_sign_v1_tx(
    ixs: &[Instruction],
    payer_seed: &[u8; 32],
    blockhash: [u8; 32],
    cu_limit: u32,
) -> Result<(Vec<u8>, String), String> {
    let sk = SigningKey::from_bytes(payer_seed);
    let payer_pk = Pubkey::new_from_array(sk.verifying_key().to_bytes());
    let msg = compile_v1_message(ixs, payer_pk, blockhash, cu_limit)?;
    let raw_msg = msg.serialize();
    let sig_bytes = sk.sign(&raw_msg).to_bytes();
    let sig_b58 = bs58_encode(&sig_bytes);
    let tx = VersionedTransaction {
        signatures: vec![V1Signature::from(sig_bytes)],
        message: msg,
    };
    tx.sanitize()
        .map_err(|e| format!("v1 tx sanitize failed: {e:?}"))?;
    let wire = wincode::serialize(&tx).map_err(|e| format!("v1 wire serialize failed: {e:?}"))?;
    if wire.len() > MAX_V1_WIRE_BYTES {
        return Err(format!("v1 wire {} > {MAX_V1_WIRE_BYTES}", wire.len()));
    }
    Ok((wire, sig_b58))
}

pub fn build_unsigned_v1_tx(
    ixs: &[Instruction],
    payer_pk: Pubkey,
    blockhash: [u8; 32],
    cu_limit: u32,
) -> Result<Vec<u8>, String> {
    let msg = compile_v1_message(ixs, payer_pk, blockhash, cu_limit)?;
    let tx = VersionedTransaction {
        signatures: vec![V1Signature::from([0u8; 64])],
        message: msg,
    };
    tx.sanitize()
        .map_err(|e| format!("v1 unsigned tx sanitize failed: {e:?}"))?;
    let wire = wincode::serialize(&tx).map_err(|e| format!("v1 wire serialize failed: {e:?}"))?;
    if wire.len() > MAX_V1_WIRE_BYTES {
        return Err(format!("v1 wire {} > {MAX_V1_WIRE_BYTES}", wire.len()));
    }
    Ok(wire)
}

pub fn bs58_encode(raw: &[u8]) -> String {
    const ALPHABET: &[u8; 58] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let mut digits: Vec<u8> = Vec::new();
    for &b in raw {
        let mut carry = b as u32;
        for d in &mut digits {
            carry += (*d as u32) << 8;
            *d = (carry % 58) as u8;
            carry /= 58;
        }
        while carry > 0 {
            digits.push((carry % 58) as u8);
            carry /= 58;
        }
    }
    let mut out = String::new();
    for &b in raw {
        if b == 0 {
            out.push('1');
        } else {
            break;
        }
    }
    for &d in digits.iter().rev() {
        out.push(ALPHABET[d as usize] as char);
    }
    out
}

pub fn bs58_decode_32(s: &str) -> Result<[u8; 32], String> {
    const ALPHABET: &[u8; 58] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let mut bytes = vec![0u8];
    for ch in s.bytes() {
        let val = ALPHABET
            .iter()
            .position(|&c| c == ch)
            .ok_or_else(|| "invalid base58 char".to_string())? as u32;
        let mut carry = val;
        for b in &mut bytes {
            carry += (*b as u32) * 58;
            *b = (carry & 0xff) as u8;
            carry >>= 8;
        }
        while carry > 0 {
            bytes.push((carry & 0xff) as u8);
            carry >>= 8;
        }
    }
    let leading = s.bytes().take_while(|&c| c == b'1').count();
    let mut out = vec![0u8; leading];
    out.extend(bytes.into_iter().rev().skip_while(|&b| b == 0));
    if out.len() > 32 {
        return Err("base58 decoded > 32 bytes".into());
    }
    let mut arr = [0u8; 32];
    arr[32 - out.len()..].copy_from_slice(&out);
    Ok(arr)
}

pub fn upload_write_ix(
    upload: Pubkey,
    target: Pubkey,
    base: Pubkey,
    seed: &str,
    offset: u32,
    chunk: &[u8],
) -> Instruction {
    let mut data = Vec::with_capacity(2 + seed.len() + 4 + chunk.len());
    data.push(1u8); // WRITE_TAG
    data.push(seed.len() as u8);
    data.extend_from_slice(seed.as_bytes());
    data.extend_from_slice(&offset.to_le_bytes());
    data.extend_from_slice(chunk);
    Instruction {
        program_id: upload,
        accounts: vec![rw(target), signer(base, false)],
        data,
    }
}

pub fn upload_close_ix(upload: Pubkey, target: Pubkey, base: Pubkey, seed: &str) -> Instruction {
    let mut data = Vec::with_capacity(2 + seed.len());
    data.push(2u8); // CLOSE_TAG
    data.push(seed.len() as u8);
    data.extend_from_slice(seed.as_bytes());
    Instruction {
        program_id: upload,
        accounts: vec![rw(target), signer(base, true)],
        data,
    }
}

pub fn verifier_close_checkpoint_ix(
    verifier: Pubkey,
    vcheck: Pubkey,
    base: Pubkey,
    seed: &str,
) -> Instruction {
    let mut data = Vec::with_capacity(2 + seed.len());
    data.push(7u8);
    data.push(seed.len() as u8);
    data.extend_from_slice(seed.as_bytes());
    Instruction {
        program_id: verifier,
        accounts: vec![rw(vcheck), signer(base, true)],
        data,
    }
}

#[derive(Clone, Debug)]
pub struct SelfSubmitPlan {
    pub pool: Pubkey,
    pub mint: Pubkey,
    pub master: Pubkey,
    pub registry: Pubkey,
    pub verifier: Pubkey,
    pub upload: Pubkey,
    pub use_registry_v1: bool,
    pub payer_pk: Pubkey,
    pub seed_str: String,
    pub proof_pk: Pubkey,
    pub vcheck_pk: Pubkey,
    pub ckpt_pk: Pubkey,
    pub lane_pk: Pubkey,
    pub cur_page_pk: Pubkey,
    pub next_page_pk: Pubkey,
    pub is_rollover: bool,
    pub marker_pk: Pubkey,
    pub reg_pk: Pubkey,
    pub entry_pk: Pubkey,
    pub blob: Vec<u8>,
    pub request_bytes: [u8; TERMINAL_REQUEST_24_BYTES],
    pub hints: [u8; W24_BUMP_HINTS_BYTES],
    pub carrier: Vec<u8>,
    pub withdrawal: bool,
    pub fee_amount: u32,
    pub dest_bytes: Option<[u8; 32]>,
    pub payout_pk: Pubkey,
}

impl SelfSubmitPlan {
    #[allow(clippy::too_many_arguments)]
    pub fn build(
        parsed: &ParsedRelayBody,
        pool: Pubkey,
        mint: Pubkey,
        registry: Pubkey,
        verifier: Pubkey,
        upload: Pubkey,
        payer_pk: Pubkey,
        seed_str: String,
        use_registry_v1: bool,
    ) -> Result<Self, String> {
        let master = pool_v1_pair_forest_master_address(&pool, &mint).0;
        let ckpt_pk =
            pool_v1_pair_forest_checkpoint_address(&pool, &master, parsed.request.checkpoint_sequence)
                .0;
        let lane_pk =
            pool_v1_pair_forest_lane_address(&pool, &master, parsed.request.output_lane)
                .map_err(|_| "lane address derivation failed")?
                .0;
        let live_seq = parsed
            .afterstate
            .next_pair_index
            .checked_sub(1)
            .ok_or("afterstate next_pair_index underflow")?;
        let cur_page_num = live_seq / (ROOT_PAGE_24_CAPACITY as u64);
        let next_page_num = (live_seq + 1) / (ROOT_PAGE_24_CAPACITY as u64);
        let cur_page_pk = pool_v1_root_page_address(&pool, &lane_pk, cur_page_num).0;
        let next_page_pk = pool_v1_root_page_address(&pool, &lane_pk, next_page_num).0;
        let is_rollover = next_page_num != cur_page_num;
        let nf_bytes = encode_digest24_canonical(&parsed.request.payment.nullifier());
        let (marker_pk, _) =
            pool_v1_pair_forest_nullifier_marker_24_address(&pool, &master, &nf_bytes)
                .map_err(|_| "marker address derivation failed")?;
        let (reg_pk, entry_pk) = if use_registry_v1 {
            (
                pool_v1_verifier_registry_address(&registry, &master).0,
                pool_v1_verifier_entry_address(
                    &registry,
                    &master,
                    &parsed.request.verifier_profile,
                    &parsed.request.verifier_release,
                )
                .0,
            )
        } else {
            (
                pool_v1_verifier_registry_v2_address(&registry, &master).0,
                pool_v1_verifier_entry_v2_address(
                    &registry,
                    &master,
                    &parsed.request.verifier_profile,
                    &parsed.request.verifier_release,
                )
                .0,
            )
        };
        let proof_pk = Pubkey::create_with_seed(&payer_pk, &seed_str, &upload)
            .map_err(|e| format!("proof_pk create_with_seed: {e:?}"))?;
        let vcheck_pk = Pubkey::create_with_seed(&payer_pk, &seed_str, &verifier)
            .map_err(|e| format!("vcheck_pk create_with_seed: {e:?}"))?;
        let mut blob = Vec::with_capacity(TREE_STATE_24_BYTES + PROOF_BYTES);
        blob.extend_from_slice(&parsed.afterstate_bytes);
        blob.extend_from_slice(&parsed.proof);
        let (withdrawal, fee_amount, dest_bytes, payout_bytes) = match parsed.request.payment {
            PaymentPublic24::PrivateTransfer(t) => {
                (false, t.fee_amount, None, t.fee_payout_token_account)
            }
            PaymentPublic24::Withdrawal(w) => (
                true,
                w.fee_amount,
                Some(w.destination_token_account),
                w.fee_payout_token_account,
            ),
        };
        Ok(Self {
            pool,
            mint,
            master,
            registry,
            verifier,
            upload,
            use_registry_v1,
            payer_pk,
            seed_str,
            proof_pk,
            vcheck_pk,
            ckpt_pk,
            lane_pk,
            cur_page_pk,
            next_page_pk,
            is_rollover,
            marker_pk,
            reg_pk,
            entry_pk,
            blob,
            request_bytes: parsed.request_bytes,
            hints: parsed.hints,
            carrier: parsed.carrier.clone(),
            withdrawal,
            fee_amount,
            dest_bytes,
            payout_pk: Pubkey::new_from_array(payout_bytes),
        })
    }

    pub fn chunk_count(&self) -> usize {
        self.blob.len().div_ceil(UPLOAD_WRITE_CHUNK)
    }

    pub fn open_ixs(&self, proof_rent: u64, vcheck_rent: u64) -> Vec<Instruction> {
        vec![
            Self::sys_create_account_with_seed_ix(
                self.payer_pk,
                self.proof_pk,
                self.payer_pk,
                &self.seed_str,
                proof_rent,
                self.blob.len() as u64,
                self.upload,
            ),
            Self::sys_create_account_with_seed_ix(
                self.payer_pk,
                self.vcheck_pk,
                self.payer_pk,
                &self.seed_str,
                vcheck_rent,
                VCHECK_ACCOUNT_BYTES as u64,
                self.verifier,
            ),
        ]
    }

    fn sys_create_account_with_seed_ix(
        from: Pubkey,
        to: Pubkey,
        base: Pubkey,
        seed: &str,
        lamports: u64,
        space: u64,
        owner: Pubkey,
    ) -> Instruction {
        let mut data = Vec::with_capacity(4 + 32 + 8 + seed.len() + 8 + 8 + 32);
        data.extend_from_slice(&3u32.to_le_bytes());
        data.extend_from_slice(base.as_ref());
        data.extend_from_slice(&(seed.len() as u64).to_le_bytes());
        data.extend_from_slice(seed.as_bytes());
        data.extend_from_slice(&lamports.to_le_bytes());
        data.extend_from_slice(&space.to_le_bytes());
        data.extend_from_slice(owner.as_ref());
        let mut accounts = vec![signer(from, true), rw(to)];
        if base != from {
            accounts.push(signer(base, false));
        }
        Instruction {
            program_id: Pubkey::default(),
            accounts,
            data,
        }
    }

    fn sys_transfer_ix(from: Pubkey, to: Pubkey, lamports: u64) -> Instruction {
        let mut data = Vec::with_capacity(12);
        data.extend_from_slice(&2u32.to_le_bytes());
        data.extend_from_slice(&lamports.to_le_bytes());
        Instruction {
            program_id: Pubkey::default(),
            accounts: vec![signer(from, true), rw(to)],
            data,
        }
    }

    pub fn chunk_ix(&self, idx: usize) -> Result<Instruction, String> {
        let start = idx * UPLOAD_WRITE_CHUNK;
        if start >= self.blob.len() {
            return Err("chunk index out of range".into());
        }
        let end = (start + UPLOAD_WRITE_CHUNK).min(self.blob.len());
        Ok(upload_write_ix(
            self.upload,
            self.proof_pk,
            self.payer_pk,
            &self.seed_str,
            start as u32,
            &self.blob[start..end],
        ))
    }

    pub fn settle_ixs(&self) -> Vec<Instruction> {
        let is_native = self.mint == NATIVE_SOL_ASSET_MINT;
        let mut accounts = vec![ro(self.master), ro(self.ckpt_pk), rw(self.lane_pk)];
        if self.is_rollover {
            accounts.push(ro(self.cur_page_pk));
            accounts.push(rw(self.next_page_pk));
        } else {
            accounts.push(rw(self.cur_page_pk));
        }
        accounts.extend([
            rw(self.marker_pk),
            signer(self.payer_pk, true),
            ro(Pubkey::default()),
            ro(self.reg_pk),
            ro(self.entry_pk),
            ro(self.verifier),
            ro(self.proof_pk),
        ]);
        if is_native {
            let vault_pk = pool_v1_native_vault_address(&self.pool, &self.master).0;
            if self.withdrawal {
                accounts.extend([
                    rw(vault_pk),
                    rw(Pubkey::new_from_array(self.dest_bytes.unwrap())),
                ]);
            } else if self.fee_amount > 0 {
                accounts.push(rw(vault_pk));
            }
            if self.fee_amount > 0 {
                accounts.push(rw(self.payout_pk));
            }
        } else {
            let vault_pk = pool_v1_vault_token_account_address(&self.pool, &self.master).0;
            let auth_pk = pool_v1_vault_authority_address(&self.pool, &self.master).0;
            if self.withdrawal {
                accounts.extend([
                    ro(self.mint),
                    rw(vault_pk),
                    rw(Pubkey::new_from_array(self.dest_bytes.unwrap())),
                    ro(auth_pk),
                    ro(LEGACY_SPL_TOKEN_PROGRAM_ID),
                ]);
                if self.fee_amount > 0 {
                    accounts.push(rw(self.payout_pk));
                }
            } else if self.fee_amount > 0 {
                accounts.extend([
                    ro(self.mint),
                    rw(vault_pk),
                    ro(auth_pk),
                    ro(LEGACY_SPL_TOKEN_PROGRAM_ID),
                    rw(self.payout_pk),
                ]);
            }
        }
        accounts.push(ro(self.vcheck_pk));
        accounts.push(ro(sysvar::instructions::ID));

        let mut pool_data = Vec::with_capacity(TERMINAL_REQUEST_24_BYTES + W24_BUMP_HINTS_BYTES);
        pool_data.extend_from_slice(&self.request_bytes);
        pool_data.extend_from_slice(&self.hints);

        let carrier_ix = Instruction {
            program_id: Pubkey::new_from_array(POOL_V1_DELIVERY_CARRIER_PROGRAM),
            accounts: vec![signer(self.payer_pk, false)],
            data: self.carrier.clone(),
        };
        let pool_ix = Instruction {
            program_id: self.pool,
            accounts,
            data: pool_data,
        };
        vec![carrier_ix, pool_ix]
    }

    pub fn close_ixs(&self, close_proof: bool, close_vcheck: bool) -> Vec<Instruction> {
        let mut ixs = Vec::new();
        if close_proof {
            ixs.push(upload_close_ix(
                self.upload,
                self.proof_pk,
                self.payer_pk,
                &self.seed_str,
            ));
        }
        if close_vcheck {
            ixs.push(verifier_close_checkpoint_ix(
                self.verifier,
                self.vcheck_pk,
                self.payer_pk,
                &self.seed_str,
            ));
        }
        ixs
    }

    pub fn sweep_ix(&self, refund_to: Pubkey, lamports: u64) -> Instruction {
        Self::sys_transfer_ix(self.payer_pk, refund_to, lamports)
    }
}

pub fn registry_v2_pda(registry: Pubkey, pool: Pubkey, mint: Pubkey) -> Pubkey {
    let master = pool_v1_pair_forest_master_address(&pool, &mint).0;
    pool_v1_verifier_registry_v2_address(&registry, &master).0
}

#[cfg(target_arch = "wasm32")]
mod wasm_exports {
    use super::*;
    use wasm_bindgen::prelude::*;

    fn js(e: impl std::fmt::Display) -> JsValue {
        JsValue::from_str(&e.to_string())
    }

    fn unhex32(s: &str) -> Result<[u8; 32], String> {
        if s.len() != 64 {
            return Err("expected 64-char hex seed".into());
        }
        let mut out = [0u8; 32];
        for i in 0..32 {
            out[i] = u8::from_str_radix(&s[2 * i..2 * i + 2], 16)
                .map_err(|_| "bad hex seed".to_string())?;
        }
        Ok(out)
    }

    fn plan_from_state_with_payer(body: &[u8], state: &Value, payer_pk: Pubkey) -> Result<SelfSubmitPlan, String> {
        let parsed = parse_relay_body(body)?;
        let pk = |k: &str| -> Result<Pubkey, String> {
            Pubkey::from_str(state[k].as_str().ok_or_else(|| format!("missing {k}"))?)
                .map_err(|e| format!("bad {k}: {e}"))
        };
        let seed_str = state["seed_str"].as_str().ok_or("missing seed_str")?.to_string();
        let use_registry_v1 = state["use_registry_v1"].as_bool().unwrap_or(false);
        SelfSubmitPlan::build(
            &parsed,
            pk("pool")?,
            pk("mint")?,
            pk("registry")?,
            pk("verifier")?,
            pk("upload")?,
            payer_pk,
            seed_str,
            use_registry_v1,
        )
    }

    fn plan_from_state(body: &[u8], state: &Value, seed_hex: &str) -> Result<(SelfSubmitPlan, [u8; 32]), String> {
        let seed = unhex32(seed_hex)?;
        let sk = SigningKey::from_bytes(&seed);
        let payer_pk = Pubkey::new_from_array(sk.verifying_key().to_bytes());
        let plan = plan_from_state_with_payer(body, state, payer_pk)?;
        Ok((plan, seed))
    }

    fn plan_from_kora_state(body: &[u8], state: &Value) -> Result<SelfSubmitPlan, String> {
        let payer_s = state["kora_signer"].as_str().ok_or("missing kora_signer")?;
        let payer_pk = Pubkey::from_str(payer_s).map_err(|e| format!("bad kora_signer: {e}"))?;
        plan_from_state_with_payer(body, state, payer_pk)
    }

    #[wasm_bindgen]
    pub fn self_submit_registry_v2_pda(registry: &str, pool: &str, mint: &str) -> Result<String, JsValue> {
        let r = Pubkey::from_str(registry).map_err(js)?;
        let p = Pubkey::from_str(pool).map_err(js)?;
        let m = Pubkey::from_str(mint).map_err(js)?;
        Ok(registry_v2_pda(r, p, m).to_string())
    }

    #[wasm_bindgen]
    pub fn self_submit_init(
        body: &[u8],
        deployment_json: &str,
        session_seed_hex: &str,
        seed_str: &str,
        use_registry_v1: bool,
    ) -> Result<String, JsValue> {
        let dep: Value = serde_json::from_str(deployment_json).map_err(js)?;
        let state = json!({
            "pool": dep["pool"],
            "mint": dep["mint"],
            "registry": dep["registry_program"],
            "verifier": dep["verifier"],
            "upload": dep["upload"],
            "seed_str": seed_str,
            "use_registry_v1": use_registry_v1,
        });
        let (plan, _) = plan_from_state(body, &state, session_seed_hex).map_err(js)?;
        Ok(json!({
            "pool": plan.pool.to_string(),
            "mint": plan.mint.to_string(),
            "registry": plan.registry.to_string(),
            "verifier": plan.verifier.to_string(),
            "upload": plan.upload.to_string(),
            "seed_str": plan.seed_str,
            "use_registry_v1": plan.use_registry_v1,
            "session_pk": plan.payer_pk.to_string(),
            "proof_pk": plan.proof_pk.to_string(),
            "vcheck_pk": plan.vcheck_pk.to_string(),
            "marker_pk": plan.marker_pk.to_string(),
            "reg_pk": plan.reg_pk.to_string(),
            "entry_pk": plan.entry_pk.to_string(),
            "chunk_count": plan.chunk_count(),
            "blob_len": plan.blob.len(),
            "vcheck_len": VCHECK_ACCOUNT_BYTES,
        })
        .to_string())
    }

    #[wasm_bindgen]
    pub fn self_submit_build_open(
        body: &[u8],
        state_json: &str,
        session_seed_hex: &str,
        blockhash: &str,
        proof_rent: u64,
        vcheck_rent: u64,
    ) -> Result<String, JsValue> {
        let state: Value = serde_json::from_str(state_json).map_err(js)?;
        let (plan, seed) = plan_from_state(body, &state, session_seed_hex).map_err(js)?;
        let bh = bs58_decode_32(blockhash).map_err(js)?;
        let ixs = plan.open_ixs(proof_rent, vcheck_rent);
        let (wire, sig) = build_and_sign_v1_tx(&ixs, &seed, bh, 200_000).map_err(js)?;
        Ok(json!({"wire_b64": STANDARD.encode(&wire), "sig": sig}).to_string())
    }

    #[wasm_bindgen]
    pub fn self_submit_build_chunk(
        body: &[u8],
        state_json: &str,
        session_seed_hex: &str,
        blockhash: &str,
        chunk_idx: u32,
    ) -> Result<String, JsValue> {
        let state: Value = serde_json::from_str(state_json).map_err(js)?;
        let (plan, seed) = plan_from_state(body, &state, session_seed_hex).map_err(js)?;
        let bh = bs58_decode_32(blockhash).map_err(js)?;
        let ix = plan.chunk_ix(chunk_idx as usize).map_err(js)?;
        let (wire, sig) = build_and_sign_v1_tx(&[ix], &seed, bh, 200_000).map_err(js)?;
        Ok(json!({"wire_b64": STANDARD.encode(&wire), "sig": sig}).to_string())
    }

    #[wasm_bindgen]
    pub fn self_submit_build_settle(
        body: &[u8],
        state_json: &str,
        session_seed_hex: &str,
        blockhash: &str,
    ) -> Result<String, JsValue> {
        let state: Value = serde_json::from_str(state_json).map_err(js)?;
        let (plan, seed) = plan_from_state(body, &state, session_seed_hex).map_err(js)?;
        let bh = bs58_decode_32(blockhash).map_err(js)?;
        let ixs = plan.settle_ixs();
        let (wire, sig) = build_and_sign_v1_tx(&ixs, &seed, bh, STRICT_CU_LIMIT).map_err(js)?;
        Ok(json!({"wire_b64": STANDARD.encode(&wire), "sig": sig}).to_string())
    }

    #[wasm_bindgen]
    pub fn self_submit_build_close(
        body: &[u8],
        state_json: &str,
        session_seed_hex: &str,
        blockhash: &str,
        close_proof: bool,
        close_vcheck: bool,
    ) -> Result<String, JsValue> {
        let state: Value = serde_json::from_str(state_json).map_err(js)?;
        let (plan, seed) = plan_from_state(body, &state, session_seed_hex).map_err(js)?;
        let bh = bs58_decode_32(blockhash).map_err(js)?;
        let ixs = plan.close_ixs(close_proof, close_vcheck);
        if ixs.is_empty() {
            return Ok(json!({"noop": true}).to_string());
        }
        let (wire, sig) = build_and_sign_v1_tx(&ixs, &seed, bh, 200_000).map_err(js)?;
        Ok(json!({"wire_b64": STANDARD.encode(&wire), "sig": sig}).to_string())
    }

    #[wasm_bindgen]
    pub fn self_submit_build_sweep(
        body: &[u8],
        state_json: &str,
        session_seed_hex: &str,
        blockhash: &str,
        refund_to: &str,
        lamports: u64,
    ) -> Result<String, JsValue> {
        let state: Value = serde_json::from_str(state_json).map_err(js)?;
        let (plan, seed) = plan_from_state(body, &state, session_seed_hex).map_err(js)?;
        let bh = bs58_decode_32(blockhash).map_err(js)?;
        let dest = Pubkey::from_str(refund_to).map_err(js)?;
        let ix = plan.sweep_ix(dest, lamports);
        let (wire, sig) = build_and_sign_v1_tx(&[ix], &seed, bh, 200_000).map_err(js)?;
        Ok(json!({"wire_b64": STANDARD.encode(&wire), "sig": sig}).to_string())
    }

    #[wasm_bindgen]
    pub fn kora_init(
        body: &[u8],
        deployment_json: &str,
        kora_signer: &str,
        seed_str: &str,
        use_registry_v1: bool,
    ) -> Result<String, JsValue> {
        let dep: Value = serde_json::from_str(deployment_json).map_err(js)?;
        let state = json!({
            "pool": dep["pool"],
            "mint": dep["mint"],
            "registry": dep["registry_program"],
            "verifier": dep["verifier"],
            "upload": dep["upload"],
            "kora_signer": kora_signer,
            "seed_str": seed_str,
            "use_registry_v1": use_registry_v1,
        });
        let plan = plan_from_kora_state(body, &state).map_err(js)?;
        Ok(json!({
            "pool": plan.pool.to_string(),
            "mint": plan.mint.to_string(),
            "registry": plan.registry.to_string(),
            "verifier": plan.verifier.to_string(),
            "upload": plan.upload.to_string(),
            "seed_str": plan.seed_str,
            "use_registry_v1": plan.use_registry_v1,
            "kora_signer": plan.payer_pk.to_string(),
            "request_b64": STANDARD.encode(&plan.request_bytes),
            "proof_pk": plan.proof_pk.to_string(),
            "vcheck_pk": plan.vcheck_pk.to_string(),
            "marker_pk": plan.marker_pk.to_string(),
            "reg_pk": plan.reg_pk.to_string(),
            "entry_pk": plan.entry_pk.to_string(),
            "chunk_count": plan.chunk_count(),
            "blob_len": plan.blob.len(),
            "vcheck_len": VCHECK_ACCOUNT_BYTES,
        })
        .to_string())
    }

    #[wasm_bindgen]
    pub fn kora_build_open(
        body: &[u8],
        state_json: &str,
        blockhash: &str,
        proof_rent: u64,
        vcheck_rent: u64,
    ) -> Result<String, JsValue> {
        let state: Value = serde_json::from_str(state_json).map_err(js)?;
        let plan = plan_from_kora_state(body, &state).map_err(js)?;
        let bh = bs58_decode_32(blockhash).map_err(js)?;
        let ixs = plan.open_ixs(proof_rent, vcheck_rent);
        let wire = build_unsigned_v1_tx(&ixs, plan.payer_pk, bh, 200_000).map_err(js)?;
        Ok(json!({"wire_b64": STANDARD.encode(&wire)}).to_string())
    }

    #[wasm_bindgen]
    pub fn kora_build_chunk(
        body: &[u8],
        state_json: &str,
        blockhash: &str,
        chunk_idx: u32,
    ) -> Result<String, JsValue> {
        let state: Value = serde_json::from_str(state_json).map_err(js)?;
        let plan = plan_from_kora_state(body, &state).map_err(js)?;
        let bh = bs58_decode_32(blockhash).map_err(js)?;
        let ix = plan.chunk_ix(chunk_idx as usize).map_err(js)?;
        let wire = build_unsigned_v1_tx(&[ix], plan.payer_pk, bh, 200_000).map_err(js)?;
        Ok(json!({"wire_b64": STANDARD.encode(&wire)}).to_string())
    }

    #[wasm_bindgen]
    pub fn kora_build_settle(
        body: &[u8],
        state_json: &str,
        blockhash: &str,
    ) -> Result<String, JsValue> {
        let state: Value = serde_json::from_str(state_json).map_err(js)?;
        let plan = plan_from_kora_state(body, &state).map_err(js)?;
        let bh = bs58_decode_32(blockhash).map_err(js)?;
        let ixs = plan.settle_ixs();
        let wire = build_unsigned_v1_tx(&ixs, plan.payer_pk, bh, STRICT_CU_LIMIT).map_err(js)?;
        Ok(json!({"wire_b64": STANDARD.encode(&wire)}).to_string())
    }

    #[wasm_bindgen]
    pub fn kora_build_close(
        body: &[u8],
        state_json: &str,
        blockhash: &str,
        close_proof: bool,
        close_vcheck: bool,
    ) -> Result<String, JsValue> {
        let state: Value = serde_json::from_str(state_json).map_err(js)?;
        let plan = plan_from_kora_state(body, &state).map_err(js)?;
        let bh = bs58_decode_32(blockhash).map_err(js)?;
        let ixs = plan.close_ixs(close_proof, close_vcheck);
        if ixs.is_empty() {
            return Ok(json!({"noop": true}).to_string());
        }
        let wire = build_unsigned_v1_tx(&ixs, plan.payer_pk, bh, 200_000).map_err(js)?;
        Ok(json!({"wire_b64": STANDARD.encode(&wire)}).to_string())
    }
}


#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::*;
    use ed25519_dalek::{Signature, Verifier};

    #[test]
    fn bs58_roundtrip_leading_zeros_and_random() {
        let zero = [0u8; 32];
        let enc = bs58_encode(&zero);
        assert_eq!(enc, "1".repeat(32));
        assert_eq!(bs58_decode_32(&enc).unwrap(), zero);

        let sample: [u8; 32] = [
            0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
            15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 255,
        ];
        let enc2 = bs58_encode(&sample);
        assert_eq!(bs58_decode_32(&enc2).unwrap(), sample);
    }

    #[test]
    fn signed_and_unsigned_v1_tx_stay_within_wire_cap_and_verify() {
        let seed = [0x42u8; 32];
        let sk = SigningKey::from_bytes(&seed);
        let payer = Pubkey::new_from_array(sk.verifying_key().to_bytes());
        let upload = Pubkey::new_from_array([0x11u8; 32]);
        let target = Pubkey::create_with_seed(&payer, "deadbeef", &upload).unwrap();
        let chunk = vec![0xabu8; UPLOAD_WRITE_CHUNK];
        let ix = upload_write_ix(upload, target, payer, "deadbeef", 0, &chunk);
        let bh = [0x77u8; 32];

        let (wire, sig_b58) = build_and_sign_v1_tx(&[ix.clone()], &seed, bh, 200_000).unwrap();
        assert!(wire.len() <= MAX_V1_WIRE_BYTES);
        let msg = compile_v1_message(&[ix.clone()], payer, bh, 200_000).unwrap();
        let raw_msg = msg.serialize();
        let tx: VersionedTransaction = wincode::deserialize(&wire).unwrap();
        assert_eq!(tx.signatures.len(), 1);
        let sig_bytes: [u8; 64] = tx.signatures[0].as_ref().try_into().unwrap();
        assert_eq!(bs58_encode(&sig_bytes), sig_b58);
        let sig = Signature::from_bytes(&sig_bytes);
        sk.verifying_key().verify(&raw_msg, &sig).unwrap();

        let unsigned_wire = build_unsigned_v1_tx(&[ix], payer, bh, 200_000).unwrap();
        assert!(unsigned_wire.len() <= MAX_V1_WIRE_BYTES);
        assert_eq!(unsigned_wire.len(), wire.len());
    }

    #[test]
    fn close_instructions_encode_exact_tags_and_seed() {
        let prog = Pubkey::new_from_array([0x22u8; 32]);
        let target = Pubkey::new_from_array([0x33u8; 32]);
        let base = Pubkey::new_from_array([0x44u8; 32]);
        let seed = "0123456789abcdef";
        let uix = upload_close_ix(prog, target, base, seed);
        assert_eq!(uix.data[0], 2u8);
        assert_eq!(uix.data[1] as usize, seed.len());
        assert_eq!(&uix.data[2..], seed.as_bytes());
        assert_eq!(uix.accounts.len(), 2);
        assert!(uix.accounts[0].is_writable && !uix.accounts[0].is_signer);
        assert!(uix.accounts[1].is_writable && uix.accounts[1].is_signer);

        let vix = verifier_close_checkpoint_ix(prog, target, base, seed);
        assert_eq!(vix.data[0], 7u8);
        assert_eq!(vix.data[1] as usize, seed.len());
        assert_eq!(&vix.data[2..], seed.as_bytes());
    }
}
