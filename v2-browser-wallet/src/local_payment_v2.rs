//! Width-24 forest reconstruction, witness/statement preparation, and on-chain
//! settlement verification for the Aspis V2 browser wallet (SOL and SPL, fee 0 and 37).

use crate::envelope_v2::{
    delivery_digest_24, encode_carrier_24, encrypt_change_note_24, encrypt_recipient_note_24,
    NoteContext24, CHANGE_ENVELOPE_24_BYTES, RECIPIENT_ENVELOPE_24_BYTES,
};
use crate::note_format_v2::{
    compute_note_commitment_24, derive_deposit_salt_24,
    derive_note_nullifier_24, derive_output_salts_24, owner_key_from_nullifier_key_24,
    NoteOpening24, DIGEST24_BYTES,
};
use crate::pq_address_v2::PqAddressV2;
use aspis_core::field::M31;
use aspis_pool::pair_forest_w24::{
    decode_pair_forest_deposit_w24_instruction, pool_v1_pair_forest_nullifier_marker_24_address,
    NULLIFIER_MARKER_24_BYTES, NULLIFIER_MARKER_24_MAGIC, POOL_V24_DEPOSIT_MAGIC,
    W24_BUMP_HINTS_BYTES,
};
use aspis_pool::{
    pool_v1_native_vault_address, pool_v1_pair_forest_checkpoint_address,
    pool_v1_pair_forest_lane_address, pool_v1_pair_forest_master_address,
    pool_v1_root_page_address, pool_v1_vault_authority_address,
    pool_v1_vault_token_account_address, LEGACY_SPL_TOKEN_PROGRAM_ID, NATIVE_SOL_ASSET_MINT,
    NATIVE_SOL_TOKEN_PROGRAM_ID,
};
use aspis_pq_notes::{ChangeNoteKey, XWingPublicKey};
use aspis_statement::pool_v1::f5w24_trace::{
    build_transfer_trace_24, build_withdrawal_trace_24, Trace24,
};
use aspis_statement::pool_v1::f5w24_types::{
    pair_forest_output_lane_24, PairForestCheckpoint24, PairForestLaneState24,
    PairForestTerminalRequest24, PairForestTerminalStatement24, PairInputNoteWitness24,
    PairLeafWitness24, PairLiveSnapshot24, PaymentPublic24, PrivateTransferPublic24,
    WithdrawalPublic24, OutputNoteWitness24, ROOT_PAGE_24_CAPACITY, TERMINAL_REQUEST_24_BYTES,
    MAGIC_REQUEST_24,
};
use aspis_statement::poseidon24::{
    decode_digest24_canonical, encode_digest24_canonical, merkle_node_compress_24,
    pair_forest_global_root_24, Digest24, PAIR_EMPTY_ROOTS_24,
};
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};
use solana_program::pubkey::Pubkey;
use std::str::FromStr;

pub const DEFAULT_DOMAIN: [u8; 32] = [0x55; 32];
pub const DEFAULT_PROFILE: [u8; 32] = [
    0xdb, 0x47, 0xc8, 0xa2, 0x3d, 0x29, 0x1b, 0x4f, 0x0e, 0x32, 0x1a, 0xf8, 0x2f, 0xe5, 0x66, 0xee,
    0xe7, 0x98, 0x68, 0xe5, 0x79, 0x13, 0x55, 0xe6, 0x53, 0x78, 0x79, 0x52, 0x97, 0x05, 0x19, 0xef,
];
pub const DEFAULT_RELEASE: [u8; 32] = [
    0x84, 0x7c, 0x81, 0xe2, 0xb6, 0xaa, 0xc3, 0xb1, 0x4f, 0x50, 0x58, 0xb7, 0xb9, 0x77, 0xf4, 0x44,
    0x43, 0x14, 0x62, 0xa4, 0xc2, 0xae, 0x07, 0xc5, 0x87, 0x62, 0xe8, 0x53, 0x76, 0xf1, 0x3b, 0x14,
];

#[derive(Clone, Debug)]
pub struct Deployment24 {
    pub pool: Pubkey,
    pub mint: Pubkey,
    pub token_program: Pubkey,
    pub registry_program: Pubkey,
    pub verifier: Pubkey,
    pub upload: Pubkey,
    pub domain: [u8; 32],
    pub asset_id: u32,
    pub unit: u64,
    pub profile: [u8; 32],
    pub release: [u8; 32],
}

impl Deployment24 {
    pub fn is_native_sol(&self) -> bool {
        self.mint == NATIVE_SOL_ASSET_MINT
    }

    pub fn master(&self) -> Pubkey {
        pool_v1_pair_forest_master_address(&self.pool, &self.mint).0
    }

    pub fn vault(&self) -> (Pubkey, u8) {
        let master = self.master();
        if self.is_native_sol() {
            pool_v1_native_vault_address(&self.pool, &master)
        } else {
            pool_v1_vault_token_account_address(&self.pool, &master)
        }
    }

    pub fn vault_authority(&self) -> (Pubkey, u8) {
        let master = self.master();
        pool_v1_vault_authority_address(&self.pool, &master)
    }
}

pub fn p(s: &str) -> Result<Pubkey, String> {
    Pubkey::from_str(s).map_err(|e| format!("invalid pubkey {s}: {e}"))
}

pub fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

pub fn unhex(s: &str) -> Result<Vec<u8>, String> {
    if s.len() % 2 != 0 {
        return Err("odd hex length".into());
    }
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).map_err(|_| "bad hex".to_string()))
        .collect()
}

pub fn unhex_fixed<const N: usize>(s: &str) -> Result<[u8; N], String> {
    let v = unhex(s)?;
    v.try_into().map_err(|_| format!("expected {N} bytes"))
}

pub fn dg24(v: &Value) -> Result<Digest24, String> {
    let s = v.as_str().ok_or("expected hex digest24")?;
    let bytes: [u8; DIGEST24_BYTES] = unhex_fixed(s)?;
    decode_digest24_canonical(&bytes).map_err(|_| "non-canonical digest24".into())
}

pub fn opening24(n: &Value, default_asset_id: u32) -> Result<NoteOpening24, String> {
    let owner: [u8; DIGEST24_BYTES] = unhex_fixed(n["owner"].as_str().ok_or("owner")?)?;
    let salt: [u8; DIGEST24_BYTES] = unhex_fixed(n["salt"].as_str().ok_or("salt")?)?;
    let value = n["value"].as_u64().ok_or("value")? as u32;
    let asset_id = n
        .get("asset")
        .and_then(Value::as_u64)
        .map(|x| x as u32)
        .unwrap_or(default_asset_id);
    NoteOpening24::new(owner, value, asset_id, salt).map_err(|e| format!("{e:?}"))
}

pub fn cm24(n: &Value, asset_id: u32) -> Result<Digest24, String> {
    let o = opening24(n, asset_id)?;
    Ok(compute_note_commitment_24(&o.owner_key(), o.value(), asset_id, &o.salt()))
}

pub fn output24(n: &Value) -> Result<OutputNoteWitness24, String> {
    Ok(OutputNoteWitness24 {
        owner_key: dg24(&n["owner"])?,
        value: n["value"].as_u64().ok_or("value")? as u32,
    })
}

pub fn deployment24(v: &Value) -> Result<Deployment24, String> {
    let d = v.get("deployment").unwrap_or(v);
    let pool = p(d["pool"].as_str().ok_or("deployment.pool")?)?;
    let mint = d
        .get("mint")
        .and_then(Value::as_str)
        .map(p)
        .transpose()?
        .unwrap_or(NATIVE_SOL_ASSET_MINT);
    let is_native = mint == NATIVE_SOL_ASSET_MINT;
    let token_program = d
        .get("token_program")
        .and_then(Value::as_str)
        .map(p)
        .transpose()?
        .unwrap_or_else(|| {
            if is_native {
                NATIVE_SOL_TOKEN_PROGRAM_ID
            } else {
                LEGACY_SPL_TOKEN_PROGRAM_ID
            }
        });
    let registry_program = p(d
        .get("registry_program")
        .or_else(|| d.get("registry"))
        .and_then(Value::as_str)
        .ok_or("deployment.registry_program")?)?;
    let verifier = p(d["verifier"].as_str().ok_or("deployment.verifier")?)?;
    let upload = p(d["upload"].as_str().ok_or("deployment.upload")?)?;
    let domain = match d.get("domain").and_then(Value::as_str) {
        Some(h) => unhex_fixed(h)?,
        None => DEFAULT_DOMAIN,
    };
    let asset_id = d
        .get("asset_id")
        .and_then(Value::as_u64)
        .map(|x| x as u32)
        .unwrap_or(if is_native { 1 } else { 77 });
    let unit = d
        .get("unit")
        .and_then(Value::as_u64)
        .unwrap_or(if is_native { 1_000_000 } else { 1_000 });
    let profile = match d.get("profile").and_then(Value::as_str) {
        Some(h) => unhex_fixed(h)?,
        None => DEFAULT_PROFILE,
    };
    let release = match d.get("release").and_then(Value::as_str) {
        Some(h) => unhex_fixed(h)?,
        None => DEFAULT_RELEASE,
    };
    Ok(Deployment24 {
        pool,
        mint,
        token_program,
        registry_program,
        verifier,
        upload,
        domain,
        asset_id,
        unit,
        profile,
        release,
    })
}

/// Replay all `AS2D` and `ASQ2` Pool instructions into the 8 width-24 lane leaf lists.
pub fn forest24(events: &[Value], asset_id: u32) -> Result<[Vec<PairLeafWitness24>; 8], String> {
    let mut leaves: [Vec<PairLeafWitness24>; 8] = Default::default();
    for ev in events {
        let data = unhex(ev.as_str().ok_or("event hex")?)?;
        if data.starts_with(&POOL_V24_DEPOSIT_MAGIC) {
            let dep = decode_pair_forest_deposit_w24_instruction(&data)
                .map_err(|e| format!("decode AS2D: {e:?}"))?;
            let lane = usize::from(dep.lane_id);
            let leaf_index = leaves[lane].len() as u64;
            if dep.expected_leaf_index != leaf_index {
                return Err(format!(
                    "AS2D expected_leaf_index mismatch: header={} replay={leaf_index}",
                    dep.expected_leaf_index
                ));
            }
            let salt = derive_deposit_salt_24(dep.lane_id, leaf_index)
                .map_err(|e| format!("derive deposit salt: {e:?}"))?;
            let cm = compute_note_commitment_24(&dep.owner_key, dep.amount, asset_id, &salt);
            let leaf = PairLeafWitness24::single_output(cm).map_err(|_| "single leaf")?;
            leaves[lane].push(leaf);
        } else if data.len() == TERMINAL_REQUEST_24_BYTES + W24_BUMP_HINTS_BYTES
            && data.starts_with(MAGIC_REQUEST_24)
        {
            let req = PairForestTerminalRequest24::decode(&data[..TERMINAL_REQUEST_24_BYTES])
                .map_err(|_| "decode ASQ2")?;
            let leaf = match req.payment {
                PaymentPublic24::PrivateTransfer(t) => {
                    PairLeafWitness24::two_outputs(t.recipient_commitment, t.change_commitment)
                        .map_err(|_| "transfer leaf")?
                }
                PaymentPublic24::Withdrawal(w) => {
                    PairLeafWitness24::single_output(w.change_commitment)
                        .map_err(|_| "withdrawal leaf")?
                }
            };
            let lane = pair_forest_output_lane_24(&req.payment.nullifier()).map_err(|_| "out lane")?;
            if lane != req.output_lane {
                return Err("ASQ2 output_lane mismatch".into());
            }
            leaves[usize::from(lane)].push(leaf);
        } else {
            return Err("unexpected Pool instruction in forest24".into());
        }
    }
    Ok(leaves)
}

/// Compute width-24 lane Merkle root and 20-level inclusion sibling path for `index`.
pub fn root_and_path_24(leaves: &[PairLeafWitness24], index: usize) -> (Digest24, [Digest24; 20]) {
    let mut nodes: Vec<Digest24> = leaves.iter().map(|x| x.leaf_digest()).collect();
    let mut path = [PAIR_EMPTY_ROOTS_24[0]; 20];
    let mut idx = index;
    for level in 0..20 {
        path[level] = nodes
            .get(idx ^ 1)
            .copied()
            .unwrap_or(PAIR_EMPTY_ROOTS_24[level]);
        idx >>= 1;
        if nodes.is_empty() {
            nodes.push(PAIR_EMPTY_ROOTS_24[level + 1]);
        } else {
            if nodes.len() % 2 == 1 {
                nodes.push(PAIR_EMPTY_ROOTS_24[level]);
            }
            nodes = nodes
                .chunks(2)
                .map(|pair| merkle_node_compress_24(&pair[0], &pair[1]))
                .collect();
        }
    }
    (nodes[0], path)
}

pub fn super_root_siblings_24(lane_roots: &[Digest24; 8], lane: usize) -> [Digest24; 3] {
    let s0 = lane_roots[lane ^ 1];
    let l1: [Digest24; 4] =
        core::array::from_fn(|i| merkle_node_compress_24(&lane_roots[2 * i], &lane_roots[2 * i + 1]));
    let s1 = l1[(lane >> 1) ^ 1];
    let l2: [Digest24; 2] =
        core::array::from_fn(|i| merkle_node_compress_24(&l1[2 * i], &l1[2 * i + 1]));
    let s2 = l2[(lane >> 2) ^ 1];
    [s0, s1, s2]
}

pub fn withdrawal_amount_24(v: &Value) -> Result<u32, String> {
    let value = v["input"]["value"].as_u64().ok_or("input.value")?;
    let amount = match v.get("amount").filter(|a| !a.is_null()) {
        Some(a) => a.as_u64().ok_or("amount")?,
        None => value,
    };
    if amount == 0 || amount > value || amount >= (1u64 << 30) {
        return Err("invalid withdrawal amount".into());
    }
    Ok(amount as u32)
}

/// Base58 encoding of `b"ASNF24V1"` for bulk marker `memcmp` queries.
pub const MARKER_24_MAGIC_B58: &str = "BvjpmSwK1yr";

/// Minimal synchronous RPC read interface needed by `prepare_24` and `verify_24`.
pub trait ReadRpc24 {
    fn read_owned(&mut self, address: Pubkey, owner: Pubkey) -> Result<Vec<u8>, String>;
    fn read_owned_many(
        &mut self,
        addresses: &[Pubkey],
        owner: Pubkey,
    ) -> Vec<Result<Vec<u8>, String>> {
        addresses
            .iter()
            .map(|a| self.read_owned(*a, owner))
            .collect()
    }
    fn read_program_accounts(
        &mut self,
        program: Pubkey,
        data_size: u64,
        memcmp_offset: usize,
        memcmp_b58: &str,
    ) -> Result<Vec<(Pubkey, Vec<u8>)>, String>;
    fn balance(&mut self, address: Pubkey) -> Result<u64, String>;
}

/// Read all 8 width-24 lane accounts in fixed lane order `0..8` in a single batched RPC request
/// so the RPC server never learns which 3-bit output lane a payment targets (matches V1
/// `crates/aspis-wallet/src/keeper.rs:48-69`, Defect D6).
pub fn read_all_8_lanes_24(
    rpc: &mut impl ReadRpc24,
    d: &Deployment24,
    master: &Pubkey,
) -> Result<([Pubkey; 8], [Result<Vec<u8>, String>; 8]), String> {
    let mut addrs = [Pubkey::default(); 8];
    for lane_idx in 0..8 {
        addrs[lane_idx] = pool_v1_pair_forest_lane_address(&d.pool, master, lane_idx as u8)
            .map_err(|_| "lane address")?
            .0;
    }
    let res = rpc.read_owned_many(&addrs, d.pool);
    if res.len() != 8 {
        return Err("expected 8 lane results".into());
    }
    let mut it = res.into_iter();
    let arr: [Result<Vec<u8>, String>; 8] =
        core::array::from_fn(|_| it.next().unwrap_or_else(|| Err("missing lane".into())));
    Ok((addrs, arr))
}

pub struct PreparedPayment24 {
    pub deployment: Deployment24,
    pub request: PairForestTerminalRequest24,
    pub statement: PairForestTerminalStatement24,
    pub trace: Trace24,
    pub carrier: Vec<u8>,
    pub bump_hints: [u8; W24_BUMP_HINTS_BYTES],
}

pub fn prepare_24(v: &Value, rpc: &mut impl ReadRpc24) -> Result<PreparedPayment24, String> {
    let d = deployment24(v)?;
    let master = d.master();
    if let Some(expected) = v.get("deployment").and_then(|x| x["pool_account"].as_str()) {
        if master != p(expected)? {
            return Err("pool_account mismatch".into());
        }
    }
    let live_events = v["events"].as_array().ok_or("events")?;
    let anchor_events = v
        .get("anchor_events")
        .and_then(Value::as_array)
        .unwrap_or(live_events);
    let live_leaves = forest24(live_events, d.asset_id)?;
    let anchor_leaves = forest24(anchor_events, d.asset_id)?;

    let input = &v["input"];
    let nk = dg24(&input["key"])?;
    let owner = dg24(&input["owner"])?;
    if owner_key_from_nullifier_key_24(&nk) != owner {
        return Err("input key/owner mismatch".into());
    }
    let salt = dg24(&input["salt"])?;
    let in_val = input["value"].as_u64().ok_or("input.value")? as u32;
    let in_cm = compute_note_commitment_24(&owner, in_val, d.asset_id, &salt);
    let (input_lane, leaf_idx, selected_second) = anchor_leaves
        .iter()
        .enumerate()
        .find_map(|(l, lane_leaves)| {
            lane_leaves.iter().enumerate().find_map(|(i, leaf)| {
                if leaf.first_commitment == in_cm {
                    Some((l, i, false))
                } else if leaf.second_commitment == in_cm {
                    Some((l, i, true))
                } else {
                    None
                }
            })
        })
        .ok_or("input commitment not found in anchor forest")?;

    let nullifier = derive_note_nullifier_24(&nk, &salt);
    let output_lane = pair_forest_output_lane_24(&nullifier).map_err(|_| "output lane")?;
    let (lane_pks, mut all_lanes_raw) = read_all_8_lanes_24(rpc, &d, &master)?;
    let ol_idx = usize::from(output_lane);
    let output_lane_pk = lane_pks[ol_idx];
    let live_lane_raw = std::mem::replace(&mut all_lanes_raw[ol_idx], Err("moved".into()))?;
    let live_lane =
        PairForestLaneState24::decode(&live_lane_raw).map_err(|_| "decode live lane24")?;
    let (live_expected_root, _) = root_and_path_24(&live_leaves[ol_idx], 0);
    if live_lane.tree.root != live_expected_root
        || live_lane.tree.next_leaf_index != live_leaves[ol_idx].len() as u64
    {
        return Err("live output lane mismatch with events".into());
    }

    let ckpt_seq = v["checkpoint"].as_u64().ok_or("checkpoint")?;
    let ckpt_pk = pool_v1_pair_forest_checkpoint_address(&d.pool, &master, ckpt_seq).0;
    let ckpt_raw = rpc.read_owned(ckpt_pk, d.pool)?;
    let ckpt = PairForestCheckpoint24::decode(&ckpt_raw).map_err(|_| "decode checkpoint24")?;
    let anchor_roots: [Digest24; 8] =
        core::array::from_fn(|l| root_and_path_24(&anchor_leaves[l], 0).0);
    let expected_global_root = pair_forest_global_root_24(&anchor_roots);
    if ckpt.global_root != expected_global_root || ckpt.sequence != ckpt_seq {
        return Err("checkpoint global_root mismatch".into());
    }

    let (_, mem_sibs) = root_and_path_24(&anchor_leaves[input_lane], leaf_idx);
    let super_sibs = super_root_siblings_24(&anchor_roots, input_lane);
    let input_w = PairInputNoteWitness24 {
        nullifier_key: nk,
        value: in_val,
        salt,
        pair_leaf: anchor_leaves[input_lane][leaf_idx],
        selected_second,
        membership_siblings: mem_sibs,
        membership_index: leaf_idx as u32,
        input_lane: input_lane as u8,
        super_root_siblings: super_sibs,
    };

    let snapshot = PairLiveSnapshot24 {
        pool: master.to_bytes(),
        deployment_domain: d.domain,
        sequence: live_lane.tree.next_leaf_index,
        next_pair_index: live_lane.tree.next_leaf_index,
        current_root: live_lane.tree.root,
        frontier: live_lane.tree.frontier,
    };

    let fee = v["fee"]["amount"].as_u64().ok_or("fee.amount")? as u32;
    let fee_payout_pk = if fee > 0 {
        p(v["fee"]["payout"].as_str().ok_or("fee.payout")?)?
    } else {
        Pubkey::default()
    };
    let fee_payout = fee_payout_pk.to_bytes();

    let change_key_bytes: [u8; 32] = unhex_fixed(v["change_key"].as_str().ok_or("change_key")?)?;
    let change_key = ChangeNoteKey::from_bytes(change_key_bytes);
    let (derived_change_salt, derived_recipient_salt) = derive_output_salts_24(&nk, &salt);
    let change_opening = opening24(&v["change"], d.asset_id)?;
    if change_opening.salt() != derived_change_salt {
        return Err("change salt does not match Option D1 derived change salt".into());
    }
    let change_w = output24(&v["change"])?;
    let change_cm = change_opening.commitment();

    let withdrawal = v["withdrawal"].as_bool() == Some(true);
    let (recipient_ct, change_ct, delivery_digest, payment, trace, statement) = if withdrawal {
        let amount = withdrawal_amount_24(v)?;
        if u64::from(change_w.value) + u64::from(amount) + u64::from(fee) != u64::from(in_val) {
            return Err("withdrawal conservation mismatch".into());
        }
        let dest_pk = p(v["destination"].as_str().ok_or("destination")?)?;
        if d.is_native_sol() && (dest_pk == d.vault().0 || (fee > 0 && dest_pk == fee_payout_pk)) {
            return Err("invalid native withdrawal destination".into());
        }
        if !d.is_native_sol() && (dest_pk == d.vault().0 || (fee > 0 && dest_pk == fee_payout_pk)) {
            return Err("invalid SPL withdrawal destination".into());
        }
        let chg_ctx = NoteContext24::new(
            master.to_bytes(),
            d.domain,
            snapshot.next_pair_index * 2,
            change_opening.commitment_bytes(),
        )
        .map_err(|e| format!("{e:?}"))?;
        let chg_ct: [u8; CHANGE_ENVELOPE_24_BYTES] =
            encrypt_change_note_24(&change_opening, &chg_ctx, &change_key)
                .map_err(|e| format!("{e:?}"))?;
        let digest = delivery_digest_24(None, &chg_ct);
        let pub_w = WithdrawalPublic24 {
            pool: master.to_bytes(),
            deployment_domain: d.domain,
            anchor_sequence: ckpt_seq,
            anchor_root: ckpt.global_root,
            nullifier,
            asset_id: M31(d.asset_id),
            amount,
            destination_token_account: dest_pk.to_bytes(),
            change_commitment: change_cm,
            fee_amount: fee,
            fee_payout_token_account: fee_payout,
            delivery_digest: digest,
        };
        let (trace, stmt) = build_withdrawal_trace_24(
            &pub_w,
            &input_w,
            &change_w,
            snapshot,
            output_lane,
            ckpt_seq,
        )
        .map_err(|e| format!("build_withdrawal_trace_24: {e:?}"))?;
        (
            None,
            chg_ct,
            digest,
            PaymentPublic24::Withdrawal(pub_w),
            trace,
            stmt,
        )
    } else {
        let rec_opening = opening24(&v["recipient"], d.asset_id)?;
        if rec_opening.salt() != derived_recipient_salt {
            return Err("recipient salt does not match Option D1 derived recipient salt".into());
        }
        let rec_w = output24(&v["recipient"])?;
        if u64::from(rec_w.value) + u64::from(change_w.value) + u64::from(fee) != u64::from(in_val) {
            return Err("transfer conservation mismatch".into());
        }
        let recipient_xwing = if let Some(hex_pk) = v.get("recipient_xwing").and_then(Value::as_str) {
            XWingPublicKey::from_slice(&unhex(hex_pk)?).map_err(|_| "bad recipient_xwing")?
        } else if let Some(addr_str) = v.get("recipient_address").and_then(Value::as_str) {
            *PqAddressV2::decode(addr_str)
                .map_err(|e| format!("bad recipient_address: {e:?}"))?
                .xwing_public_key()
        } else {
            return Err("missing recipient_xwing or recipient_address".into());
        };
        let rec_ctx = NoteContext24::new(
            master.to_bytes(),
            d.domain,
            snapshot.next_pair_index * 2,
            rec_opening.commitment_bytes(),
        )
        .map_err(|e| format!("{e:?}"))?;
        let chg_ctx = NoteContext24::new(
            master.to_bytes(),
            d.domain,
            snapshot.next_pair_index * 2 + 1,
            change_opening.commitment_bytes(),
        )
        .map_err(|e| format!("{e:?}"))?;
        let rec_ct: [u8; RECIPIENT_ENVELOPE_24_BYTES] =
            encrypt_recipient_note_24(&rec_opening, &rec_ctx, &recipient_xwing)
                .map_err(|e| format!("{e:?}"))?;
        let chg_ct: [u8; CHANGE_ENVELOPE_24_BYTES] =
            encrypt_change_note_24(&change_opening, &chg_ctx, &change_key)
                .map_err(|e| format!("{e:?}"))?;
        let digest = delivery_digest_24(Some(&rec_ct), &chg_ct);
        let pub_t = PrivateTransferPublic24 {
            pool: master.to_bytes(),
            deployment_domain: d.domain,
            anchor_sequence: ckpt_seq,
            anchor_root: ckpt.global_root,
            nullifier,
            asset_id: M31(d.asset_id),
            recipient_commitment: rec_opening.commitment(),
            change_commitment: change_cm,
            fee_amount: fee,
            fee_payout_token_account: fee_payout,
            delivery_digest: digest,
        };
        let (trace, stmt) = build_transfer_trace_24(
            &pub_t,
            &input_w,
            &rec_w,
            &change_w,
            snapshot,
            output_lane,
            ckpt_seq,
        )
        .map_err(|e| format!("build_transfer_trace_24: {e:?}"))?;
        (
            Some(rec_ct),
            chg_ct,
            digest,
            PaymentPublic24::PrivateTransfer(pub_t),
            trace,
            stmt,
        )
    };

    let request = PairForestTerminalRequest24 {
        verifier_profile: d.profile,
        verifier_release: d.release,
        pool: d.pool.to_bytes(),
        output_lane,
        checkpoint_sequence: ckpt_seq,
        payment,
    };
    let req_bytes = request.encode().map_err(|_| "encode request24")?;
    let req_hash: [u8; 32] = Sha256::digest(&req_bytes).into();
    let (carrier, carrier_digest) =
        encode_carrier_24(withdrawal, &req_hash, recipient_ct.as_ref(), &change_ct)
            .map_err(|e| format!("encode carrier: {e:?}"))?;
    if carrier_digest != delivery_digest {
        return Err("carrier digest mismatch".into());
    }

    // Compute exact 4-byte bump hints for V2-PIN-4:
    // [current_page_bump, next_page_bump, vault_auth_bump, vault_bump]
    let cur_seq = live_lane.tree.next_leaf_index;
    let next_seq = cur_seq + 1;
    let cur_page_num = cur_seq / (ROOT_PAGE_24_CAPACITY as u64);
    let next_page_num = next_seq / (ROOT_PAGE_24_CAPACITY as u64);
    let (_, cur_page_bump) = pool_v1_root_page_address(&d.pool, &output_lane_pk, cur_page_num);
    let next_page_bump = if next_page_num != cur_page_num {
        pool_v1_root_page_address(&d.pool, &output_lane_pk, next_page_num).1
    } else {
        0
    };
    let has_custody = withdrawal || fee > 0;
    let vault_auth_bump = if !d.is_native_sol() && has_custody {
        d.vault_authority().1
    } else {
        0
    };
    let vault_bump = if has_custody { d.vault().1 } else { 0 };
    let bump_hints = [cur_page_bump, next_page_bump, vault_auth_bump, vault_bump];

    Ok(PreparedPayment24 {
        deployment: d,
        request,
        statement,
        trace,
        carrier,
        bump_hints,
    })
}

/// Verify on-chain settlement after the relayer reports `settled`:
/// checks the deterministic B1 `ASNF24V1` nullifier marker via bulk Pool marker scan
/// (never querying `marker_pk` directly), reads all 8 lanes in fixed order (never querying
/// `output_lane_pk` directly), and checks exact destination SOL or SPL balance delta for withdrawals.
pub fn verify_settlement_24(
    v: &Value,
    request: &PairForestTerminalRequest24,
    rpc: &mut impl ReadRpc24,
) -> Result<Value, String> {
    let d = deployment24(v)?;
    let master = d.master();
    let nf_bytes = encode_digest24_canonical(&request.payment.nullifier());
    let (marker_pk, _) =
        pool_v1_pair_forest_nullifier_marker_24_address(&d.pool, &master, &nf_bytes)
            .map_err(|e| format!("marker address: {e:?}"))?;
    let bulk_markers = rpc.read_program_accounts(
        d.pool,
        NULLIFIER_MARKER_24_BYTES as u64,
        0,
        MARKER_24_MAGIC_B58,
    )?;
    let marker_found = bulk_markers.iter().any(|(pk, data)| {
        *pk == marker_pk
            && data.len() == NULLIFIER_MARKER_24_BYTES
            && &data[0..8] == NULLIFIER_MARKER_24_MAGIC
            && data[8..48] == nf_bytes[..]
    });
    if !marker_found {
        return Err("nullifier marker missing or invalid".into());
    }

    match request.payment {
        PaymentPublic24::Withdrawal(w) => {
            let dest = p(v["destination"].as_str().ok_or("destination")?)?;
            if w.destination_token_account != dest.to_bytes()
                || w.amount != withdrawal_amount_24(v)?
            {
                return Err("withdrawal request mismatch".into());
            }
            let unit = v.get("unit").and_then(Value::as_u64).unwrap_or(d.unit);
            let before = v["balance_before"].as_u64().ok_or("balance_before")?;
            let after = if d.is_native_sol() {
                rpc.balance(dest)?
            } else {
                let data = rpc.read_owned(dest, d.token_program)?;
                if data.len() != 165 || data[..32] != d.mint.to_bytes() {
                    return Err("SPL destination account invalid".into());
                }
                u64::from_le_bytes(data[64..72].try_into().unwrap())
            };
            if after != before + u64::from(w.amount) * unit {
                return Err(format!(
                    "destination balance delta mismatch: before={before} after={after} amount={} unit={unit}",
                    w.amount
                ));
            }
            Ok(json!({
                "nullifier_recorded": true,
                "marker": marker_pk.to_string(),
                "nullifier": hex(&nf_bytes),
                "change_commitment": hex(&encode_digest24_canonical(&w.change_commitment)),
                "destination": dest.to_string(),
                "withdrawn": w.amount,
                "balance_after": after,
            }))
        }
        PaymentPublic24::PrivateTransfer(t) => {
            if t.recipient_commitment != cm24(&v["recipient"], d.asset_id)?
                || t.change_commitment != cm24(&v["change"], d.asset_id)?
            {
                return Err("transfer commitments mismatch".into());
            }
            let events = v["events"].as_array().ok_or("events")?;
            let mut leaves = forest24(events, d.asset_id)?;
            let ol = usize::from(request.output_lane);
            let index = leaves[ol].len();
            leaves[ol].push(
                PairLeafWitness24::two_outputs(t.recipient_commitment, t.change_commitment)
                    .map_err(|_| "two_outputs")?,
            );
            let (_lane_pks, mut all_lanes_raw) = read_all_8_lanes_24(rpc, &d, &master)?;
            let after_raw = std::mem::replace(&mut all_lanes_raw[ol], Err("moved".into()))?;
            let after = PairForestLaneState24::decode(&after_raw)
                .map_err(|_| "decode lane after")?;
            let (expected_root, _) = root_and_path_24(&leaves[ol], 0);
            if after.tree.next_leaf_index != index as u64 + 1 || after.tree.root != expected_root {
                return Err("output lane root or index mismatch after transfer".into());
            }
            Ok(json!({
                "nullifier_recorded": true,
                "recipient_in_tree": true,
                "marker": marker_pk.to_string(),
                "nullifier": hex(&nf_bytes),
                "recipient_commitment": hex(&encode_digest24_canonical(&t.recipient_commitment)),
                "change_commitment": hex(&encode_digest24_canonical(&t.change_commitment)),
                "lane": ol,
                "index": index,
                "root": hex(&encode_digest24_canonical(&after.tree.root)),
            }))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct RecordingRpc {
        single_reads: Vec<Pubkey>,
        batch_reads: Vec<Vec<Pubkey>>,
        gpa_calls: Vec<(Pubkey, u64, usize, String)>,
    }

    impl ReadRpc24 for RecordingRpc {
        fn read_owned(&mut self, address: Pubkey, _owner: Pubkey) -> Result<Vec<u8>, String> {
            self.single_reads.push(address);
            Err("mock".into())
        }
        fn read_owned_many(
            &mut self,
            addresses: &[Pubkey],
            _owner: Pubkey,
        ) -> Vec<Result<Vec<u8>, String>> {
            self.batch_reads.push(addresses.to_vec());
            addresses.iter().map(|_| Err("mock".into())).collect()
        }
        fn read_program_accounts(
            &mut self,
            program: Pubkey,
            data_size: u64,
            memcmp_offset: usize,
            memcmp_b58: &str,
        ) -> Result<Vec<(Pubkey, Vec<u8>)>, String> {
            self.gpa_calls
                .push((program, data_size, memcmp_offset, memcmp_b58.to_string()));
            Ok(vec![])
        }
        fn balance(&mut self, _address: Pubkey) -> Result<u64, String> {
            Ok(0)
        }
    }

    /// Regression test for Defect D6: `read_all_8_lanes_24` and `verify_settlement_24`
    /// never issue single-lane or single-marker `getAccountInfo` queries; they always read
    /// all 8 lanes in fixed order `0..8` and bulk `ASNF24V1` markers.
    #[test]
    fn d6_rpc_reads_are_lane_and_marker_independent() {
        let d = Deployment24 {
            pool: Pubkey::new_from_array([0x41; 32]),
            mint: NATIVE_SOL_ASSET_MINT,
            token_program: NATIVE_SOL_TOKEN_PROGRAM_ID,
            registry_program: Pubkey::new_from_array([0x44; 32]),
            verifier: Pubkey::new_from_array([0x45; 32]),
            upload: Pubkey::new_from_array([0x46; 32]),
            domain: DEFAULT_DOMAIN,
            asset_id: 1,
            unit: 1_000_000,
            profile: DEFAULT_PROFILE,
            release: DEFAULT_RELEASE,
        };
        let master = d.master();
        let mut rpc = RecordingRpc {
            single_reads: vec![],
            batch_reads: vec![],
            gpa_calls: vec![],
        };
        let (pks, _) = read_all_8_lanes_24(&mut rpc, &d, &master).unwrap();
        assert!(rpc.single_reads.is_empty());
        assert_eq!(rpc.batch_reads.len(), 1);
        assert_eq!(rpc.batch_reads[0].len(), 8);
        assert_eq!(rpc.batch_reads[0].as_slice(), &pks[..]);

        // Verify settlement queries bulk markers rather than targeted `marker_pk`.
        let cfg = json!({
            "deployment": {
                "pool": d.pool.to_string(),
                "mint": d.mint.to_string(),
                "registry_program": d.registry_program.to_string(),
                "verifier": d.verifier.to_string(),
                "upload": d.upload.to_string(),
                "asset_id": 1,
                "unit": 1_000_000,
            },
            "events": [],
        });
        let req = PairForestTerminalRequest24 {
            verifier_profile: DEFAULT_PROFILE,
            verifier_release: DEFAULT_RELEASE,
            pool: d.pool.to_bytes(),
            output_lane: 3,
            checkpoint_sequence: 0,
            payment: PaymentPublic24::Withdrawal(WithdrawalPublic24 {
                pool: master.to_bytes(),
                deployment_domain: DEFAULT_DOMAIN,
                anchor_sequence: 0,
                anchor_root: [M31(1); 10],
                nullifier: [M31(7); 10],
                asset_id: M31(1),
                amount: 100,
                destination_token_account: [0x22; 32],
                change_commitment: [M31(9); 10],
                fee_amount: 0,
                fee_payout_token_account: [0; 32],
                delivery_digest: [0; 32],
            }),
        };
        let _ = verify_settlement_24(&cfg, &req, &mut rpc);
        assert!(
            rpc.single_reads.is_empty(),
            "verify_settlement_24 must not query marker_pk via getAccountInfo"
        );
        assert_eq!(rpc.gpa_calls.len(), 1);
        assert_eq!(rpc.gpa_calls[0].0, d.pool);
        assert_eq!(rpc.gpa_calls[0].1, NULLIFIER_MARKER_24_BYTES as u64);
        assert_eq!(rpc.gpa_calls[0].3, MARKER_24_MAGIC_B58);
    }

    #[test]
    fn pin5_root_and_path_uses_pair_leaf_occupancy_and_internal_nodes() {
        use aspis_statement::poseidon24::pair_leaf_compress_24;
        let a = [M31(1); 10];
        let b = [M31(2); 10];
        let zero = [M31::ZERO; 10];
        let l0 = PairLeafWitness24::single_output(a).unwrap();
        let l1 = PairLeafWitness24::two_outputs(a, b).unwrap();
        assert_eq!(l0.leaf_digest(), pair_leaf_compress_24(&a, &zero, false));
        assert_eq!(l1.leaf_digest(), pair_leaf_compress_24(&a, &b, true));
        let (root, sibs) = root_and_path_24(&[l0.clone(), l1.clone()], 0);
        assert_eq!(sibs[0], l1.leaf_digest());
        let mut expected = merkle_node_compress_24(&l0.leaf_digest(), &l1.leaf_digest());
        for level in 1..20 {
            assert_eq!(sibs[level], PAIR_EMPTY_ROOTS_24[level]);
            expected = merkle_node_compress_24(&expected, &PAIR_EMPTY_ROOTS_24[level]);
        }
        assert_eq!(root, expected);
    }
}
