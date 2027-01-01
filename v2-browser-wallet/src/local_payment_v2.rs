//! Width-24 forest reconstruction, witness/statement preparation, and on-chain
//! settlement verification for the Aspis V2 browser wallet (SOL and SPL, fee 0 and 37).

use crate::envelope_v2::{
    delivery_digest_24_with_digest, encode_carrier_24_with_digest, encrypt_change_note_24,
    encrypt_change_note_24_with_salt, encrypt_recipient_note_24, NoteContext24, CHANGE_ENVELOPE_24_BYTES,
    RECIPIENT_ENVELOPE_24_BYTES,
};
use crate::note_format_v2::{
    compute_note_commitment_24, derive_deposit_salt_24,
    derive_note_nullifier_24, derive_output_salts_24, owner_key_from_nullifier_key_24,
    HostDigest24, NoteOpening24, DIGEST24_BYTES,
};
use crate::pq_address_v2::PqAddressV2;
use aspis_core::digest::Digest32;
use aspis_core::field::{M31, P};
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
use solana_program::pubkey::Pubkey;
use std::str::FromStr;

pub const DEFAULT_DOMAIN: [u8; 32] = [
    0x82, 0x00, 0xb5, 0xa3, 0x70, 0x70, 0xe6, 0x62, 0x83, 0xf8, 0xe0, 0x51, 0x97, 0x53, 0x42, 0x57,
    0xec, 0x9a, 0xbe, 0x2c, 0x80, 0xb7, 0x61, 0xbb, 0x1b, 0x61, 0x67, 0xe6, 0x81, 0xed, 0x9d, 0x64,
];
pub const DEFAULT_PROFILE: [u8; 32] = [
    0xac, 0x15, 0x44, 0xc2, 0xba, 0x5e, 0x98, 0x3b, 0x8b, 0x99, 0x3f, 0x7e, 0x57, 0xb6, 0x2d, 0x09,
    0xf1, 0x27, 0x2d, 0x55, 0x6a, 0x2b, 0xd2, 0x93, 0x54, 0x66, 0x49, 0xc5, 0xa7, 0x6c, 0x8a, 0x6f,
];
pub const DEFAULT_RELEASE: [u8; 32] = [
    0x9b, 0x22, 0xe0, 0xff, 0x66, 0x40, 0xd8, 0x78, 0x85, 0xa7, 0x1f, 0x93, 0x9e, 0xaa, 0x5e, 0xc0,
    0x42, 0x3a, 0x3d, 0x38, 0x9f, 0x8f, 0x8e, 0x51, 0x4a, 0xb8, 0xd5, 0x9c, 0xed, 0x62, 0xb6, 0xf7,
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

use aspis_r1_cost_probe::f5w24_prover::client_wallet as pure;
pub fn dg24(v: &Value) -> Result<Digest24, String> {
    let s = v.as_str().ok_or("expected hex digest24")?;
    let bytes: [u8; DIGEST24_BYTES] = unhex_fixed(s)?;
    pure::dg24(&bytes).map_err(|_| "non-canonical digest24".into())
}

pub fn opening24(n: &Value, default_asset_id: u32) -> Result<NoteOpening24, String> {
    let owner: [u8; DIGEST24_BYTES] = unhex_fixed(n["owner"].as_str().ok_or("owner")?)?;
    let salt: [u8; DIGEST24_BYTES] = unhex_fixed(n["salt"].as_str().ok_or("salt")?)?;
    let value = parse_u32_value(&n["value"], "value")?;
    let asset_id = match n.get("asset") {
        Some(a) => parse_u32_field(a, "asset")?,
        None => {
            if default_asset_id >= P {
                return Err(format!("non-canonical default asset_id: {default_asset_id}"));
            }
            default_asset_id
        }
    };
    NoteOpening24::new(owner, value, asset_id, salt).map_err(|e| format!("{e:?}"))
}

pub fn cm24(n: &Value, asset_id: u32) -> Result<Digest24, String> {
    let o = opening24(n, asset_id)?;
    Ok(compute_note_commitment_24(&o.owner_key(), o.value(), asset_id, &o.salt()))
}

pub fn output24(n: &Value) -> Result<OutputNoteWitness24, String> {
    Ok(OutputNoteWitness24 {
        owner_key: dg24(&n["owner"])?,
        value: parse_u32_value(&n["value"], "output.value")?,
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
    let asset_id = match d.get("asset_id") {
        Some(a) => parse_u32_field(a, "deployment.asset_id")?,
        None => if is_native { 1 } else { 77 },
    };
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
        let event = if data.starts_with(&POOL_V24_DEPOSIT_MAGIC) {
            let dep = decode_pair_forest_deposit_w24_instruction(&data)
                .map_err(|e| format!("decode AS2D: {e:?}"))?;
            pure::Event::Deposit(dep.lane_id, dep.expected_leaf_index, dep.owner_key, dep.amount)
        } else if data.len() == TERMINAL_REQUEST_24_BYTES + W24_BUMP_HINTS_BYTES
            && data.starts_with(MAGIC_REQUEST_24)
        {
            let req = PairForestTerminalRequest24::decode(&data[..TERMINAL_REQUEST_24_BYTES])
                .map_err(|_| "decode ASQ2")?;
            pure::Event::Spend(req)
        } else {
            return Err("unexpected Pool instruction in forest24".into());
        };
        use pure::ReplayError::*;
        pure::forest24(&mut leaves, asset_id, event).map_err(|err| match err {
            Position(header, leaf_index) => format!(
                "AS2D expected_leaf_index mismatch: header={header} replay={leaf_index}"),
            Salt => "derive deposit salt: InvalidDepositPosition".to_string(),
            Single => "single leaf".to_string(),
            Transfer => "transfer leaf".to_string(),
            Withdrawal => "withdrawal leaf".to_string(),
            Lane => "out lane".to_string(),
            Output => "ASQ2 output_lane mismatch".to_string(),
        })?;
    }
    Ok(leaves)
}

pub use pure::{root_and_path_24, super_root_siblings_24};

/// Lane of a stored Pool event (deposit `AS2D` or terminal request `ASQ2`); each event appends
/// one pair leaf to that lane.
pub fn event_lane_24(data: &[u8]) -> Result<usize, String> {
    if data.starts_with(&POOL_V24_DEPOSIT_MAGIC) {
        let dep = decode_pair_forest_deposit_w24_instruction(data)
            .map_err(|e| format!("decode AS2D: {e:?}"))?;
        Ok(usize::from(dep.lane_id))
    } else if data.len() >= TERMINAL_REQUEST_24_BYTES && data.starts_with(MAGIC_REQUEST_24) {
        let req = PairForestTerminalRequest24::decode(&data[..TERMINAL_REQUEST_24_BYTES])
            .map_err(|_| "decode ASQ2")?;
        Ok(usize::from(
            pair_forest_output_lane_24(&req.payment.nullifier())
                .map_err(|_| "output lane")?,
        ))
    } else {
        Err("unexpected Pool instruction in event list".into())
    }
}

/// The pool's events as of a checkpoint: the first `ckpt_lane_seqs[lane]` events of every lane,
/// in their original order. The anchor forest built from these has the checkpoint's root.
pub fn anchor_events_at_24(events: &[Value], ckpt_lane_seqs: &[u64; 8]) -> Result<Vec<Value>, String> {
    let mut counts = [0u64; 8];
    let mut out = Vec::new();
    for ev in events {
        let data = unhex(ev.as_str().ok_or("event hex")?)?;
        let lane = event_lane_24(&data)?;
        if counts[lane] < ckpt_lane_seqs[lane] {
            out.push(ev.clone());
        }
        counts[lane] += 1;
    }
    if (0..8).any(|i| counts[i] < ckpt_lane_seqs[i]) {
        return Err("wallet events are behind the pool checkpoint; sync and retry".into());
    }
    Ok(out)
}

/// Lane and pair index of the leaf holding commitment `cm` in the event forest.
pub fn note_position_24(events: &[Value], asset_id: u32, cm: &Value) -> Result<(usize, u64), String> {
    let want = dg24(cm)?;
    let forest = forest24(events, asset_id)?;
    for (lane, leaves) in forest.iter().enumerate() {
        if let Some(i) = leaves
            .iter()
            .position(|l| l.first_commitment == want || l.second_commitment == want)
        {
            return Ok((lane, i as u64));
        }
    }
    Err("input note is not in the wallet's event forest; sync and retry".into())
}

pub fn withdrawal_amount_24(v: &Value) -> Result<u32, String> {
    let value = v["input"]["value"].as_u64().ok_or("input.value")?;
    let amount = match v.get("amount").filter(|a| !a.is_null()) {
        Some(a) => a.as_u64().ok_or("amount")?,
        None => value,
    };
    if !withdrawal_amount_valid_24(amount, value) {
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
    /// Lamports of a native withdrawal destination. Wallets override this to read through the
    /// relayer's account-facts endpoint (RELAYDEST.md) so the RPC provider does not receive the
    /// destination; the default reads the RPC directly.
    fn destination_native_balance(&mut self, dest: Pubkey) -> Result<u64, String> {
        self.balance(dest)
    }
    /// Token amount of an SPL withdrawal destination; same routing rule as
    /// `destination_native_balance`.
    fn destination_token_amount(
        &mut self,
        dest: Pubkey,
        token_program: Pubkey,
        mint: Pubkey,
    ) -> Result<u64, String> {
        let data = self.read_owned(dest, token_program)?;
        if data.len() != 165 || data[..32] != mint.to_bytes() {
            return Err("SPL destination account invalid".into());
        }
        Ok(u64::from_le_bytes(data[64..72].try_into().unwrap()))
    }
}

/// Amount held by a withdrawal destination, from the facts object returned by the relayer's
/// `POST /account-facts` (`native`: lamports, 0 when the account does not exist; SPL: the token
/// amount of an initialized token account of `token_program` and `mint`).
pub fn destination_amount_from_facts_24(
    facts: &Value,
    native: bool,
    token_program: Pubkey,
    mint: Pubkey,
) -> Result<u64, String> {
    if facts["commitment"].as_str() != Some("finalized") || !facts["exists"].is_boolean() {
        return Err("destination facts malformed".into());
    }
    let exists = facts["exists"].as_bool().unwrap_or(false);
    if native {
        if !exists {
            return Ok(0);
        }
        return facts["lamports"]
            .as_u64()
            .ok_or_else(|| "destination facts malformed".to_string());
    }
    if !exists || facts["owner"].as_str() != Some(&token_program.to_string()) {
        return Err("SPL destination account invalid".into());
    }
    let tok = &facts["token"];
    if facts["data_len"].as_u64() != Some(165)
        || tok["mint"].as_str() != Some(&mint.to_string())
    {
        return Err("SPL destination account invalid".into());
    }
    tok["amount"]
        .as_u64()
        .ok_or_else(|| "destination facts malformed".to_string())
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

/// Assemble a pure `WithdrawalPublic24` statement without `serde_json` or host SHA-256 GATs.
pub fn assemble_withdrawal_public_24(
    pool: [u8; 32],
    deployment_domain: [u8; 32],
    anchor_sequence: u64,
    anchor_root: Digest24,
    nullifier: Digest24,
    asset_id: u32,
    amount: u32,
    destination_token_account: [u8; 32],
    change_commitment: Digest24,
    fee_amount: u32,
    fee_payout_token_account: [u8; 32],
    delivery_digest: [u8; 32],
    expiry_slot: u32,
) -> WithdrawalPublic24 {
    WithdrawalPublic24 { expiry_slot,
        pool,
        deployment_domain,
        anchor_sequence,
        anchor_root,
        nullifier,
        asset_id: M31(asset_id),
        amount,
        destination_token_account,
        change_commitment,
        fee_amount,
        fee_payout_token_account,
        delivery_digest,
    }
}

/// Assemble a pure `PrivateTransferPublic24` statement without `serde_json` or host SHA-256 GATs.
pub fn assemble_transfer_public_24(
    pool: [u8; 32],
    deployment_domain: [u8; 32],
    anchor_sequence: u64,
    anchor_root: Digest24,
    nullifier: Digest24,
    asset_id: u32,
    recipient_commitment: Digest24,
    change_commitment: Digest24,
    fee_amount: u32,
    fee_payout_token_account: [u8; 32],
    delivery_digest: [u8; 32],
    expiry_slot: u32,
) -> PrivateTransferPublic24 {
    PrivateTransferPublic24 { expiry_slot,
        pool,
        deployment_domain,
        anchor_sequence,
        anchor_root,
        nullifier,
        asset_id: M31(asset_id),
        recipient_commitment,
        change_commitment,
        fee_amount,
        fee_payout_token_account,
        delivery_digest,
    }
}

/// Assemble `PairForestTerminalRequest24`, encode its canonical wire bytes, and hash
/// them through a generic `Digest32` provider (no `sha2 0.11.0` GAT).
pub fn assemble_and_hash_request_24_with_digest<D: Digest32>(
    verifier_profile: [u8; 32],
    verifier_release: [u8; 32],
    pool: [u8; 32],
    output_lane: u8,
    checkpoint_sequence: u64,
    payment: PaymentPublic24,
    digest: D,
) -> Result<(PairForestTerminalRequest24, [u8; 32]), ()> {
    let request = PairForestTerminalRequest24 {
        verifier_profile,
        verifier_release,
        pool,
        output_lane,
        checkpoint_sequence,
        payment,
    };
    let req_bytes = request.encode()?;
    let req_hash = digest.digest(&[&req_bytes]);
    Ok((request, req_hash))
}

/// Pure 32-byte equality check (no `PartialEq` slice/array indirection).
pub fn check_bytes32_eq(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut eq = true;
    let mut i = 0usize;
    while i < 32 {
        if a[i] != b[i] {
            eq = false;
        }
        i += 1;
    }
    eq
}

/// Pure 32-byte digest equality check for carrier-to-statement delivery binding.
pub fn check_carrier_digest_24(carrier_digest: &[u8; 32], delivery_digest: &[u8; 32]) -> bool {
    check_bytes32_eq(carrier_digest, delivery_digest)
}

/// Pure 10-limb `Digest24` equality check (used for Option D1 salt enforcement).
pub fn check_digest24_eq(a: &Digest24, b: &Digest24) -> bool {
    let mut eq = true;
    let mut i = 0usize;
    while i < 10 {
        if a[i].0 != b[i].0 {
            eq = false;
        }
        i += 1;
    }
    eq
}

/// Pure withdrawal amount range guard (`0 < amount <= input_value` and `amount < 2^30`).
pub fn withdrawal_amount_valid_24(amount: u64, input_value: u64) -> bool {
    if amount == 0 {
        return false;
    }
    if amount > input_value {
        return false;
    }
    if amount < (1u64 << 30u32) {
        true
    } else {
        false
    }
}

/// Pure withdrawal destination guard: destination cannot equal the pool vault, nor the
/// fee payout account when `fee > 0`.
pub fn destination_valid_24(
    dest: &[u8; 32],
    vault: &[u8; 32],
    fee: u32,
    fee_payout: &[u8; 32],
) -> bool {
    if check_bytes32_eq(dest, vault) {
        return false;
    }
    if fee > 0 && check_bytes32_eq(dest, fee_payout) {
        return false;
    }
    true
}

/// Pure page-rollover and custody plan for computing the 4-byte `V2-PIN-5` bump hints.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BumpHintsPlan24 {
    pub cur_page_num: u64,
    pub next_page_num: u64,
    pub need_next_page: bool,
    pub has_custody: bool,
    pub need_vault_auth: bool,
}

/// Pure calculation of root-page rollover and custody flags from `cur_seq`, payment kind,
/// `fee`, and native-SOL indicator.
pub fn bump_hints_plan_24(
    cur_seq: u64,
    withdrawal: bool,
    fee: u32,
    is_native_sol: bool,
) -> BumpHintsPlan24 {
    let cap = ROOT_PAGE_24_CAPACITY as u64;
    let cur_page_num = cur_seq / cap;
    let next_page_num = (cur_seq + 1) / cap;
    let need_next_page = if next_page_num != cur_page_num {
        true
    } else {
        false
    };
    let has_custody = if withdrawal {
        true
    } else if fee > 0 {
        true
    } else {
        false
    };
    let need_vault_auth = if is_native_sol { false } else { has_custody };
    BumpHintsPlan24 {
        cur_page_num,
        next_page_num,
        need_next_page,
        has_custody,
        need_vault_auth,
    }
}

/// Assemble the exact 4-byte `V2-PIN-5` bump hints array
/// `[current_page_bump, next_page_bump, vault_auth_bump, vault_bump]`.
pub fn select_bump_hints_24(
    plan: &BumpHintsPlan24,
    cur_page_bump: u8,
    next_page_bump: u8,
    vault_auth_bump: u8,
    vault_bump: u8,
) -> [u8; 4] {
    [
        cur_page_bump,
        if plan.need_next_page { next_page_bump } else { 0 },
        if plan.need_vault_auth { vault_auth_bump } else { 0 },
        if plan.has_custody { vault_bump } else { 0 },
    ]
}

/// Pure preparation errors emitted by the Aeneas-translatable core of `prepare_24`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrepareCoreError24 {
    OwnerKeyMismatch,
    InputNotFound,
    InvalidOutputLane,
    LaneRead(BridgeValidationError24),
    DecodeLane,
    LiveLaneMismatch,
    CheckpointRead(BridgeValidationError24),
    DecodeCheckpoint,
    CheckpointRootMismatch,
    EnvelopeEncrypt,
    ChangeSaltMismatch,
    RecipientSaltMismatch,
    InvalidWithdrawalAmount,
    ConservationMismatch,
    InvalidDestination,
    TraceBuild,
    EncodeRequest,
    InvalidCarrier,
    CarrierDigestMismatch,
    ExternalIo,
}

/// Maximum accepted Solana account payload size in `Bridge24` responses.
pub const MAX_RPC_ACCOUNT_DATA_BYTES: usize = 1_000_000;

/// Pure validation errors for `Bridge24` RPC response checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BridgeValidationError24 {
    NotFound,
    OwnerMismatch,
    DataTooLarge,
    LengthMismatch,
}

/// Pure fail-closed validation of a single owned-account RPC response.
pub fn validate_owned_account_24(
    is_null: bool,
    owner_matches: bool,
    data_len: usize,
) -> Result<(), BridgeValidationError24> {
    if is_null {
        return Err(BridgeValidationError24::NotFound);
    }
    if !owner_matches {
        return Err(BridgeValidationError24::OwnerMismatch);
    }
    if data_len > MAX_RPC_ACCOUNT_DATA_BYTES {
        return Err(BridgeValidationError24::DataTooLarge);
    }
    Ok(())
}

/// Pure fail-closed length check for `getMultipleAccounts` responses.
pub fn validate_multiple_accounts_len_24(
    expected: usize,
    got: usize,
) -> Result<(), BridgeValidationError24> {
    if got != expected {
        return Err(BridgeValidationError24::LengthMismatch);
    }
    Ok(())
}

/// Pure fail-closed interpretation of an OPFS `reserve_nonce` bridge response:
/// accepted if and only if the bridge returned `Ok(true)`.
pub fn reserve_nonce_accepted_24(response_ok: bool, response_val: bool) -> bool {
    response_ok && response_val
}

/// Fixed lane query order `0..8` used by bulk lane reads (Defect D6).
pub fn fixed_8_lane_order_24() -> [u8; 8] {
    [0, 1, 2, 3, 4, 5, 6, 7]
}

/// Typed owned-account RPC response decoupled from JSON/base64 transport parsing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RpcOwnedAccountResponse24 {
    pub is_null: bool,
    pub owner_matches: bool,
    pub data: Vec<u8>,
}

/// Pure trait abstracting the synchronous JS `demoRpcBridge` / `ReadRpc24` transport.
pub trait RpcBridgeTransport24 {
    fn fetch_owned_account(
        &mut self,
        slot: usize,
    ) -> Result<RpcOwnedAccountResponse24, BridgeValidationError24>;
    fn fetch_lanes_batch(
        &mut self,
        order: &[u8; 8],
    ) -> Result<Vec<RpcOwnedAccountResponse24>, BridgeValidationError24>;
    fn reserve_nonce_call(&mut self, statement: &[u8; 32], nonce: &[u8; 32]) -> Result<bool, ()>;
}

/// Pure fail-closed validation and extraction of a decoded owned-account response.
pub fn decode_owned_response_24(
    resp: RpcOwnedAccountResponse24,
) -> Result<Vec<u8>, BridgeValidationError24> {
    validate_owned_account_24(resp.is_null, resp.owner_matches, resp.data.len())?;
    Ok(resp.data)
}

/// Pure owned-account read through `RpcBridgeTransport24`.
pub fn bridge_read_owned_24<T: RpcBridgeTransport24>(
    transport: &mut T,
    slot: usize,
) -> Result<Vec<u8>, BridgeValidationError24> {
    let resp = transport.fetch_owned_account(slot)?;
    decode_owned_response_24(resp)
}

/// Pure bulk 8-lane read and lane selection (Defect D6): always queries all 8 lanes in
/// fixed order `[0, 1, 2, 3, 4, 5, 6, 7]` regardless of `output_lane`, verifies length `8`,
/// and validates the selected lane response fail-closed.
pub fn bridge_select_lane_from_8_24<T: RpcBridgeTransport24>(
    transport: &mut T,
    output_lane: u8,
) -> Result<Vec<u8>, BridgeValidationError24> {
    if output_lane >= 8 {
        return Err(BridgeValidationError24::LengthMismatch);
    }
    let order = fixed_8_lane_order_24();
    let mut vals = transport.fetch_lanes_batch(&order)?;
    validate_multiple_accounts_len_24(8, vals.len())?;
    let target = usize::from(output_lane);
    let mut selected: Option<RpcOwnedAccountResponse24> = None;
    let mut idx = 8usize;
    while idx > 0 {
        idx -= 1;
        if let Some(item) = vals.pop() {
            if idx == target {
                selected = Some(item);
            }
        }
    }
    match selected {
        Some(resp) => decode_owned_response_24(resp),
        None => Err(BridgeValidationError24::LengthMismatch),
    }
}

/// Pure fail-closed `reserve_nonce` core through `RpcBridgeTransport24`.
pub fn bridge_reserve_nonce_24<T: RpcBridgeTransport24>(
    transport: &mut T,
    statement: &[u8; 32],
    nonce: &[u8; 32],
) -> bool {
    match transport.reserve_nonce_call(statement, nonce) {
        Ok(v) => reserve_nonce_accepted_24(true, v),
        Err(_) => reserve_nonce_accepted_24(false, false),
    }
}

/// Pure canonical-check errors for `CanonicalTraceBuilderCore24`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CanonicalCheckError24 {
    NonCanonicalField,
    ValueOutOfRange,
    NonBooleanOccupancy,
    InvalidOutputLane,
    OutputLaneMismatch,
    RawTraceBuild,
    InvalidStatement,
    NonCanonicalTrace,
}

pub fn check_m31_canonical_24(word: M31) -> Result<(), CanonicalCheckError24> {
    if word.0 >= P {
        return Err(CanonicalCheckError24::NonCanonicalField);
    }
    Ok(())
}

pub fn check_digest24_canonical_24(d: &Digest24) -> Result<(), CanonicalCheckError24> {
    let mut i = 0usize;
    let mut ok = true;
    while i < 10 {
        if d[i].0 >= P {
            ok = false;
        }
        i += 1;
    }
    if !ok {
        return Err(CanonicalCheckError24::NonCanonicalField);
    }
    Ok(())
}

pub fn check_pair_leaf_canonical_24(leaf: &PairLeafWitness24) -> Result<(), CanonicalCheckError24> {
    check_digest24_canonical_24(&leaf.first_commitment)?;
    check_digest24_canonical_24(&leaf.second_commitment)?;
    if leaf.second_occupied.0 > 1 {
        return Err(CanonicalCheckError24::NonBooleanOccupancy);
    }
    check_m31_canonical_24(leaf.second_occupancy_inverse)?;
    Ok(())
}

pub fn check_input_witness_canonical_24(
    input: &PairInputNoteWitness24,
) -> Result<(), CanonicalCheckError24> {
    check_digest24_canonical_24(&input.nullifier_key)?;
    if input.value >= aspis_statement::VALUE_LIMIT {
        return Err(CanonicalCheckError24::ValueOutOfRange);
    }
    check_digest24_canonical_24(&input.salt)?;
    check_pair_leaf_canonical_24(&input.pair_leaf)?;
    let mut i = 0usize;
    let mut sibs_ok = true;
    while i < 20 {
        if check_digest24_canonical_24(&input.membership_siblings[i]).is_err() {
            sibs_ok = false;
        }
        i += 1;
    }
    if !sibs_ok {
        return Err(CanonicalCheckError24::NonCanonicalField);
    }
    let mut j = 0usize;
    let mut super_ok = true;
    while j < 3 {
        if check_digest24_canonical_24(&input.super_root_siblings[j]).is_err() {
            super_ok = false;
        }
        j += 1;
    }
    if !super_ok {
        return Err(CanonicalCheckError24::NonCanonicalField);
    }
    Ok(())
}

pub fn check_output_witness_canonical_24(
    out: &OutputNoteWitness24,
) -> Result<(), CanonicalCheckError24> {
    check_digest24_canonical_24(&out.owner_key)?;
    if out.value >= aspis_statement::VALUE_LIMIT {
        return Err(CanonicalCheckError24::ValueOutOfRange);
    }
    Ok(())
}

pub fn check_snapshot_canonical_24(
    snapshot: &PairLiveSnapshot24,
) -> Result<(), CanonicalCheckError24> {
    check_digest24_canonical_24(&snapshot.current_root)?;
    let mut i = 0usize;
    let mut frontier_ok = true;
    while i < 20 {
        if check_digest24_canonical_24(&snapshot.frontier[i]).is_err() {
            frontier_ok = false;
        }
        i += 1;
    }
    if !frontier_ok {
        return Err(CanonicalCheckError24::NonCanonicalField);
    }
    Ok(())
}

pub fn check_transfer_public_canonical_24(
    public: &PrivateTransferPublic24,
) -> Result<(), CanonicalCheckError24> {
    check_digest24_canonical_24(&public.anchor_root)?;
    check_digest24_canonical_24(&public.nullifier)?;
    check_m31_canonical_24(public.asset_id)?;
    check_digest24_canonical_24(&public.recipient_commitment)?;
    check_digest24_canonical_24(&public.change_commitment)?;
    if public.fee_amount >= aspis_statement::VALUE_LIMIT {
        return Err(CanonicalCheckError24::ValueOutOfRange);
    }
    Ok(())
}

pub fn check_withdrawal_public_canonical_24(
    public: &WithdrawalPublic24,
) -> Result<(), CanonicalCheckError24> {
    check_digest24_canonical_24(&public.anchor_root)?;
    check_digest24_canonical_24(&public.nullifier)?;
    check_m31_canonical_24(public.asset_id)?;
    if public.amount == 0 || public.amount >= aspis_statement::VALUE_LIMIT {
        return Err(CanonicalCheckError24::ValueOutOfRange);
    }
    check_digest24_canonical_24(&public.change_commitment)?;
    if public.fee_amount >= aspis_statement::VALUE_LIMIT {
        return Err(CanonicalCheckError24::ValueOutOfRange);
    }
    Ok(())
}

pub fn check_output_lane_matches_24(
    nullifier: &Digest24,
    output_lane: u8,
) -> Result<(), CanonicalCheckError24> {
    let expected_lane = match pair_forest_output_lane_24(nullifier) {
        Ok(l) => l,
        Err(_) => return Err(CanonicalCheckError24::InvalidOutputLane),
    };
    if output_lane != expected_lane {
        return Err(CanonicalCheckError24::OutputLaneMismatch);
    }
    Ok(())
}

/// Pure trait abstracting the raw `f5w24_trace` constructors and trace-cell canonicality check.
pub trait RawTraceBuilder24 {
    fn build_withdrawal_raw(
        &mut self,
        pub_w: &WithdrawalPublic24,
        input_w: &PairInputNoteWitness24,
        change_w: &OutputNoteWitness24,
        snapshot: PairLiveSnapshot24,
        output_lane: u8,
        ckpt_seq: u64,
    ) -> Result<(Trace24, PairForestTerminalStatement24), ()>;

    fn build_transfer_raw(
        &mut self,
        pub_t: &PrivateTransferPublic24,
        input_w: &PairInputNoteWitness24,
        rec_w: &OutputNoteWitness24,
        change_w: &OutputNoteWitness24,
        snapshot: PairLiveSnapshot24,
        output_lane: u8,
        ckpt_seq: u64,
    ) -> Result<(Trace24, PairForestTerminalStatement24), ()>;

    fn check_trace_canonical(&self, trace: &Trace24) -> bool;
}

/// Pure Aeneas-translatable core of `CanonicalTraceBuilder24`: enforces canonical M31 words,
/// value bounds, boolean occupancy, output-lane derivation, statement validation, and trace
/// canonicality around any `RawTraceBuilder24`.
pub struct CanonicalTraceBuilderCore24<R> {
    pub raw: R,
    pub last_error: Option<CanonicalCheckError24>,
}

impl<R> CanonicalTraceBuilderCore24<R> {
    pub fn new(raw: R) -> Self {
        Self {
            raw,
            last_error: None,
        }
    }
}

impl<R: RawTraceBuilder24> TraceBuilder24 for CanonicalTraceBuilderCore24<R> {
    fn build_withdrawal(
        &mut self,
        pub_w: &WithdrawalPublic24,
        input_w: &PairInputNoteWitness24,
        change_w: &OutputNoteWitness24,
        snapshot: PairLiveSnapshot24,
        output_lane: u8,
        ckpt_seq: u64,
    ) -> Result<(Trace24, PairForestTerminalStatement24), ()> {
        if let Err(e) = check_withdrawal_public_canonical_24(pub_w) {
            self.last_error = Some(e);
            return Err(());
        }
        if let Err(e) = check_input_witness_canonical_24(input_w) {
            self.last_error = Some(e);
            return Err(());
        }
        if let Err(e) = check_output_witness_canonical_24(change_w) {
            self.last_error = Some(e);
            return Err(());
        }
        if let Err(e) = check_snapshot_canonical_24(&snapshot) {
            self.last_error = Some(e);
            return Err(());
        }
        if let Err(e) = check_output_lane_matches_24(&pub_w.nullifier, output_lane) {
            self.last_error = Some(e);
            return Err(());
        }
        let (trace, stmt) = match self.raw.build_withdrawal_raw(
            pub_w,
            input_w,
            change_w,
            snapshot,
            output_lane,
            ckpt_seq,
        ) {
            Ok(v) => v,
            Err(_) => {
                self.last_error = Some(CanonicalCheckError24::RawTraceBuild);
                return Err(());
            }
        };
        if stmt.validate().is_err() {
            self.last_error = Some(CanonicalCheckError24::InvalidStatement);
            return Err(());
        }
        if !self.raw.check_trace_canonical(&trace) {
            self.last_error = Some(CanonicalCheckError24::NonCanonicalTrace);
            return Err(());
        }
        Ok((trace, stmt))
    }

    fn build_transfer(
        &mut self,
        pub_t: &PrivateTransferPublic24,
        input_w: &PairInputNoteWitness24,
        rec_w: &OutputNoteWitness24,
        change_w: &OutputNoteWitness24,
        snapshot: PairLiveSnapshot24,
        output_lane: u8,
        ckpt_seq: u64,
    ) -> Result<(Trace24, PairForestTerminalStatement24), ()> {
        if let Err(e) = check_transfer_public_canonical_24(pub_t) {
            self.last_error = Some(e);
            return Err(());
        }
        if let Err(e) = check_input_witness_canonical_24(input_w) {
            self.last_error = Some(e);
            return Err(());
        }
        if let Err(e) = check_output_witness_canonical_24(rec_w) {
            self.last_error = Some(e);
            return Err(());
        }
        if let Err(e) = check_output_witness_canonical_24(change_w) {
            self.last_error = Some(e);
            return Err(());
        }
        if let Err(e) = check_snapshot_canonical_24(&snapshot) {
            self.last_error = Some(e);
            return Err(());
        }
        if let Err(e) = check_output_lane_matches_24(&pub_t.nullifier, output_lane) {
            self.last_error = Some(e);
            return Err(());
        }
        let (trace, stmt) = match self.raw.build_transfer_raw(
            pub_t,
            input_w,
            rec_w,
            change_w,
            snapshot,
            output_lane,
            ckpt_seq,
        ) {
            Ok(v) => v,
            Err(_) => {
                self.last_error = Some(CanonicalCheckError24::RawTraceBuild);
                return Err(());
            }
        };
        if stmt.validate().is_err() {
            self.last_error = Some(CanonicalCheckError24::InvalidStatement);
            return Err(());
        }
        if !self.raw.check_trace_canonical(&trace) {
            self.last_error = Some(CanonicalCheckError24::NonCanonicalTrace);
            return Err(());
        }
        Ok((trace, stmt))
    }
}

/// Pure prepared payment payload passed from `prepare_24` into `browser_payment_v2`.
pub struct PreparedCore24 {
    pub request: PairForestTerminalRequest24,
    pub statement: PairForestTerminalStatement24,
    pub trace: Trace24,
    pub carrier: Vec<u8>,
    pub bump_hints: [u8; 4],
}

/// Trait abstracting the canonical trace/statement builder so `prepare_finalize_*_24_with_digest`
/// stays transparent to Charon and Aeneas without unfolding `f5w24_trace`.
pub trait TraceBuilder24 {
    fn build_withdrawal(
        &mut self,
        pub_w: &WithdrawalPublic24,
        input_w: &PairInputNoteWitness24,
        change_w: &OutputNoteWitness24,
        snapshot: PairLiveSnapshot24,
        output_lane: u8,
        ckpt_seq: u64,
    ) -> Result<(Trace24, PairForestTerminalStatement24), ()>;

    fn build_transfer(
        &mut self,
        pub_t: &PrivateTransferPublic24,
        input_w: &PairInputNoteWitness24,
        rec_w: &OutputNoteWitness24,
        change_w: &OutputNoteWitness24,
        snapshot: PairLiveSnapshot24,
        output_lane: u8,
        ckpt_seq: u64,
    ) -> Result<(Trace24, PairForestTerminalStatement24), ()>;
}

/// Pure, `Digest32`-generic finalisation core of `prepare_24` for withdrawals:
/// enforces Option D1 change-salt equality, withdrawal amount range, value conservation,
/// destination validity, delivery digest binding, request encoding/hashing, `ASC8` carrier
/// encoding/digest verification, and 4-byte bump-hint assembly.
#[allow(clippy::too_many_arguments)]
pub fn prepare_finalize_withdrawal_24_with_digest<TB: TraceBuilder24, D: Digest32>(
    profile: [u8; 32],
    release: [u8; 32],
    pool_program: [u8; 32],
    master: [u8; 32],
    domain: [u8; 32],
    asset_id: u32,
    ckpt_seq: u64,
    anchor_root: Digest24,
    nullifier: Digest24,
    output_lane: u8,
    in_val: u32,
    amount: u32,
    fee: u32,
    fee_payout: [u8; 32],
    expiry_slot: u32,
    dest: [u8; 32],
    vault: [u8; 32],
    derived_change_salt: &Digest24,
    change_salt: &Digest24,
    change_cm: Digest24,
    input_w: &PairInputNoteWitness24,
    change_w: &OutputNoteWitness24,
    snapshot: PairLiveSnapshot24,
    change_ct: &[u8; CHANGE_ENVELOPE_24_BYTES],
    bump_hints: [u8; 4],
    builder: &mut TB,
    digest: D,
) -> Result<PreparedCore24, PrepareCoreError24> {
    if !check_digest24_eq(change_salt, derived_change_salt) {
        return Err(PrepareCoreError24::ChangeSaltMismatch);
    }
    if !withdrawal_amount_valid_24(u64::from(amount), u64::from(in_val)) {
        return Err(PrepareCoreError24::InvalidWithdrawalAmount);
    }
    if !pure::conserves(change_w.value, amount, fee, in_val) {
        return Err(PrepareCoreError24::ConservationMismatch);
    }
    if !destination_valid_24(&dest, &vault, fee, &fee_payout) {
        return Err(PrepareCoreError24::InvalidDestination);
    }
    let delivery_digest = delivery_digest_24_with_digest(None, change_ct, digest);
    let pub_w = assemble_withdrawal_public_24(
        master,
        domain,
        ckpt_seq,
        anchor_root,
        nullifier,
        asset_id,
        amount,
        dest,
        change_cm,
        fee,
        fee_payout,
        delivery_digest,
        expiry_slot,
    );
    let (trace, statement) = match builder.build_withdrawal(
        &pub_w,
        input_w,
        change_w,
        snapshot,
        output_lane,
        ckpt_seq,
    ) {
        Ok(v) => v,
        Err(_) => return Err(PrepareCoreError24::TraceBuild),
    };
    let (request, req_hash) = match assemble_and_hash_request_24_with_digest(
        profile,
        release,
        pool_program,
        output_lane,
        ckpt_seq,
        PaymentPublic24::Withdrawal(pub_w),
        digest,
    ) {
        Ok(v) => v,
        Err(_) => return Err(PrepareCoreError24::EncodeRequest),
    };
    let (carrier, carrier_digest) = match encode_carrier_24_with_digest(
        true,
        &req_hash,
        None,
        change_ct,
        digest,
    ) {
        Ok(v) => v,
        Err(_) => return Err(PrepareCoreError24::InvalidCarrier),
    };
    if !check_carrier_digest_24(&carrier_digest, &delivery_digest) {
        return Err(PrepareCoreError24::CarrierDigestMismatch);
    }
    Ok(PreparedCore24 {
        request,
        statement,
        trace,
        carrier,
        bump_hints,
    })
}

/// Pure, `Digest32`-generic finalisation core of `prepare_24` for private transfers:
/// enforces Option D1 change and recipient salt equality, value conservation, delivery
/// digest binding, request encoding/hashing, `ASC8` carrier encoding/digest verification,
/// and 4-byte bump-hint assembly.
#[allow(clippy::too_many_arguments)]
pub fn prepare_finalize_transfer_24_with_digest<TB: TraceBuilder24, D: Digest32>(
    profile: [u8; 32],
    release: [u8; 32],
    pool_program: [u8; 32],
    master: [u8; 32],
    domain: [u8; 32],
    asset_id: u32,
    ckpt_seq: u64,
    anchor_root: Digest24,
    nullifier: Digest24,
    output_lane: u8,
    in_val: u32,
    fee: u32,
    fee_payout: [u8; 32],
    expiry_slot: u32,
    derived_change_salt: &Digest24,
    derived_recipient_salt: &Digest24,
    change_salt: &Digest24,
    recipient_salt: &Digest24,
    recipient_cm: Digest24,
    change_cm: Digest24,
    input_w: &PairInputNoteWitness24,
    rec_w: &OutputNoteWitness24,
    change_w: &OutputNoteWitness24,
    snapshot: PairLiveSnapshot24,
    recipient_ct: &[u8; RECIPIENT_ENVELOPE_24_BYTES],
    change_ct: &[u8; CHANGE_ENVELOPE_24_BYTES],
    bump_hints: [u8; 4],
    builder: &mut TB,
    digest: D,
) -> Result<PreparedCore24, PrepareCoreError24> {
    if !check_digest24_eq(change_salt, derived_change_salt) {
        return Err(PrepareCoreError24::ChangeSaltMismatch);
    }
    if !check_digest24_eq(recipient_salt, derived_recipient_salt) {
        return Err(PrepareCoreError24::RecipientSaltMismatch);
    }
    if !pure::conserves(rec_w.value, change_w.value, fee, in_val) {
        return Err(PrepareCoreError24::ConservationMismatch);
    }
    let delivery_digest = delivery_digest_24_with_digest(Some(recipient_ct), change_ct, digest);
    let pub_t = assemble_transfer_public_24(
        master,
        domain,
        ckpt_seq,
        anchor_root,
        nullifier,
        asset_id,
        recipient_cm,
        change_cm,
        fee,
        fee_payout,
        delivery_digest,
        expiry_slot,
    );
    let (trace, statement) = match builder.build_transfer(
        &pub_t,
        input_w,
        rec_w,
        change_w,
        snapshot,
        output_lane,
        ckpt_seq,
    ) {
        Ok(v) => v,
        Err(_) => return Err(PrepareCoreError24::TraceBuild),
    };
    let (request, req_hash) = match assemble_and_hash_request_24_with_digest(
        profile,
        release,
        pool_program,
        output_lane,
        ckpt_seq,
        PaymentPublic24::PrivateTransfer(pub_t),
        digest,
    ) {
        Ok(v) => v,
        Err(_) => return Err(PrepareCoreError24::EncodeRequest),
    };
    let (carrier, carrier_digest) = match encode_carrier_24_with_digest(
        false,
        &req_hash,
        Some(recipient_ct),
        change_ct,
        digest,
    ) {
        Ok(v) => v,
        Err(_) => return Err(PrepareCoreError24::InvalidCarrier),
    };
    if !check_carrier_digest_24(&carrier_digest, &delivery_digest) {
        return Err(PrepareCoreError24::CarrierDigestMismatch);
    }
    Ok(PreparedCore24 {
        request,
        statement,
        trace,
        carrier,
        bump_hints,
    })
}

/// Pure payment intent variants consumed by `prepare_payment_core_24_with_digest`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PaymentIntent24 {
    Withdrawal {
        amount: u32,
        dest: [u8; 32],
        vault: [u8; 32],
    },
    Transfer {
        recipient_owner: Digest24,
        recipient_value: u32,
        recipient_salt: Digest24,
    },
}

/// Pure parsed input to the Aeneas-translatable `prepare_24` core pipeline.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrepareInput24 {
    pub profile: [u8; 32],
    pub release: [u8; 32],
    pub pool_program: [u8; 32],
    pub master: [u8; 32],
    pub domain: [u8; 32],
    pub asset_id: u32,
    pub is_native_sol: bool,
    pub ckpt_seq: u64,
    pub auth_secret: Digest24,
    pub nk: Digest24,
    pub owner: Digest24,
    pub in_salt: Digest24,
    pub in_val: u32,
    pub fee: u32,
    pub fee_payout: [u8; 32],
    /// Last slot in which the pool accepts the payment (clock slot <= expiry_slot).
    pub expiry_slot: u32,
    pub change_owner: Digest24,
    pub change_value: u32,
    pub change_salt: Digest24,
    pub intent: PaymentIntent24,
}

/// Pure trait abstracting PDA bump derivation and X-Wing/ChaCha20-Poly1305 note
/// encryption at the `prepare_24` boundary (note encryption stays outside the Rust
/// translation and is stated explicitly in the privacy theorem assumptions).
pub trait PrepareHost24 {
    fn derive_bumps(&mut self, output_lane: u8, plan: &BumpHintsPlan24) -> [u8; 4];

    fn encrypt_withdrawal_change(
        &mut self,
        next_pair_index: u64,
        change_cm: &Digest24,
    ) -> Result<[u8; CHANGE_ENVELOPE_24_BYTES], ()>;

    fn encrypt_transfer_envelopes(
        &mut self,
        next_pair_index: u64,
        rec_cm: &Digest24,
        change_cm: &Digest24,
    ) -> Result<([u8; RECIPIENT_ENVELOPE_24_BYTES], [u8; CHANGE_ENVELOPE_24_BYTES]), ()>;
}

/// Pure, `Digest32`-generic core of `prepare_24`: checks key/owner consistency, locates
/// the spent note in `anchor_leaves`, derives `(nullifier, output_lane)`, reads all 8
/// lanes in fixed order `[0..8]` through `bridge_select_lane_from_8_24`, decodes and
/// verifies the live lane against `live_leaves`, reads and decodes the checkpoint,
/// builds `(input_w, snapshot)` via `client_wallet::prepare_24`, derives Option D1 output
/// salts, computes 4-byte bump hints, enforces pre-encryption guards, seals envelopes via
/// `PrepareHost24`, and finalises via `prepare_finalize_{withdrawal,transfer}_24_with_digest`
/// backed by `CanonicalTraceBuilderCore24`.
#[allow(clippy::too_many_arguments)]
pub fn prepare_payment_core_24_with_digest<
    T: RpcBridgeTransport24,
    H: PrepareHost24,
    R: RawTraceBuilder24,
    D: Digest32,
>(
    input: &PrepareInput24,
    live_leaves: &[Vec<PairLeafWitness24>; 8],
    anchor_leaves: &[Vec<PairLeafWitness24>; 8],
    transport: &mut T,
    host: &mut H,
    trace_builder: &mut CanonicalTraceBuilderCore24<R>,
    digest: D,
) -> Result<PreparedCore24, PrepareCoreError24> {
    if !pure::owner_matches(&input.auth_secret, &input.nk, input.owner) {
        return Err(PrepareCoreError24::OwnerKeyMismatch);
    }
    let (input_lane, leaf_idx, selected_second) = match pure::locate(
        anchor_leaves,
        &input.owner,
        input.in_val,
        input.asset_id,
        &input.in_salt,
    ) {
        Some(v) => v,
        None => return Err(PrepareCoreError24::InputNotFound),
    };
    let (nullifier, output_lane) = match pure::output(&input.nk, &input.in_salt) {
        Ok(v) => v,
        Err(_) => return Err(PrepareCoreError24::InvalidOutputLane),
    };
    let live_lane_raw = match bridge_select_lane_from_8_24(transport, output_lane) {
        Ok(b) => b,
        Err(e) => return Err(PrepareCoreError24::LaneRead(e)),
    };
    let live_lane = match PairForestLaneState24::decode(&live_lane_raw) {
        Ok(l) => l,
        Err(_) => return Err(PrepareCoreError24::DecodeLane),
    };
    let ol_idx = usize::from(output_lane);
    if !pure::live_matches(&live_lane.tree, &live_leaves[ol_idx]) {
        return Err(PrepareCoreError24::LiveLaneMismatch);
    }
    let ckpt_raw = match bridge_read_owned_24(transport, 8) {
        Ok(b) => b,
        Err(e) => return Err(PrepareCoreError24::CheckpointRead(e)),
    };
    let ckpt = match PairForestCheckpoint24::decode(&ckpt_raw) {
        Ok(c) => c,
        Err(_) => return Err(PrepareCoreError24::DecodeCheckpoint),
    };
    let (input_w, snapshot) = match pure::prepare_24(
        anchor_leaves,
        &ckpt,
        input.ckpt_seq,
        input_lane,
        leaf_idx,
        selected_second,
        input.auth_secret,
        input.nk,
        input.in_val,
        input.in_salt,
        input.master,
        input.domain,
        &live_lane,
    ) {
        Ok(v) => v,
        Err(_) => return Err(PrepareCoreError24::CheckpointRootMismatch),
    };
    let (derived_change_salt, derived_recipient_salt) = pure::salts(&input.nk, &input.in_salt);
    if !check_digest24_eq(&input.change_salt, &derived_change_salt) {
        return Err(PrepareCoreError24::ChangeSaltMismatch);
    }
    let change_cm = compute_note_commitment_24(
        &input.change_owner,
        input.change_value,
        input.asset_id,
        &input.change_salt,
    );
    let change_w = OutputNoteWitness24 {
        owner_key: input.change_owner,
        value: input.change_value,
    };
    let is_withdrawal = match input.intent {
        PaymentIntent24::Withdrawal { .. } => true,
        PaymentIntent24::Transfer { .. } => false,
    };
    let hints_plan = bump_hints_plan_24(
        live_lane.tree.next_leaf_index,
        is_withdrawal,
        input.fee,
        input.is_native_sol,
    );
    let raw_bumps = host.derive_bumps(output_lane, &hints_plan);
    let bump_hints = select_bump_hints_24(
        &hints_plan,
        raw_bumps[0],
        raw_bumps[1],
        raw_bumps[2],
        raw_bumps[3],
    );
    match input.intent {
        PaymentIntent24::Withdrawal {
            amount,
            dest,
            vault,
        } => {
            if !withdrawal_amount_valid_24(u64::from(amount), u64::from(input.in_val)) {
                return Err(PrepareCoreError24::InvalidWithdrawalAmount);
            }
            if !pure::conserves(change_w.value, amount, input.fee, input.in_val) {
                return Err(PrepareCoreError24::ConservationMismatch);
            }
            if !destination_valid_24(&dest, &vault, input.fee, &input.fee_payout) {
                return Err(PrepareCoreError24::InvalidDestination);
            }
            let chg_ct = match host.encrypt_withdrawal_change(snapshot.next_pair_index, &change_cm) {
                Ok(ct) => ct,
                Err(_) => return Err(PrepareCoreError24::EnvelopeEncrypt),
            };
            prepare_finalize_withdrawal_24_with_digest(
                input.profile,
                input.release,
                input.pool_program,
                input.master,
                input.domain,
                input.asset_id,
                input.ckpt_seq,
                ckpt.global_root,
                nullifier,
                output_lane,
                input.in_val,
                amount,
                input.fee,
                input.fee_payout,
                input.expiry_slot,
                dest,
                vault,
                &derived_change_salt,
                &input.change_salt,
                change_cm,
                &input_w,
                &change_w,
                snapshot,
                &chg_ct,
                bump_hints,
                trace_builder,
                digest,
            )
        }
        PaymentIntent24::Transfer {
            recipient_owner,
            recipient_value,
            recipient_salt,
        } => {
            if !check_digest24_eq(&recipient_salt, &derived_recipient_salt) {
                return Err(PrepareCoreError24::RecipientSaltMismatch);
            }
            if !pure::conserves(recipient_value, change_w.value, input.fee, input.in_val) {
                return Err(PrepareCoreError24::ConservationMismatch);
            }
            let rec_cm = compute_note_commitment_24(
                &recipient_owner,
                recipient_value,
                input.asset_id,
                &recipient_salt,
            );
            let rec_w = OutputNoteWitness24 {
                owner_key: recipient_owner,
                value: recipient_value,
            };
            let (rec_ct, chg_ct) =
                match host.encrypt_transfer_envelopes(snapshot.next_pair_index, &rec_cm, &change_cm) {
                    Ok(v) => v,
                    Err(_) => return Err(PrepareCoreError24::EnvelopeEncrypt),
                };
            prepare_finalize_transfer_24_with_digest(
                input.profile,
                input.release,
                input.pool_program,
                input.master,
                input.domain,
                input.asset_id,
                input.ckpt_seq,
                ckpt.global_root,
                nullifier,
                output_lane,
                input.in_val,
                input.fee,
                input.fee_payout,
                input.expiry_slot,
                &derived_change_salt,
                &derived_recipient_salt,
                &input.change_salt,
                &recipient_salt,
                rec_cm,
                change_cm,
                &input_w,
                &rec_w,
                &change_w,
                snapshot,
                &rec_ct,
                &chg_ct,
                bump_hints,
                trace_builder,
                digest,
            )
        }
    }
}

/// Host `Digest32` instantiation (`HostDigest24`) of `prepare_payment_core_24_with_digest`.
#[allow(clippy::too_many_arguments)]
pub fn prepare_payment_core_24_host<
    T: RpcBridgeTransport24,
    H: PrepareHost24,
    R: RawTraceBuilder24,
>(
    input: &PrepareInput24,
    live_leaves: &[Vec<PairLeafWitness24>; 8],
    anchor_leaves: &[Vec<PairLeafWitness24>; 8],
    transport: &mut T,
    host: &mut H,
    trace_builder: &mut CanonicalTraceBuilderCore24<R>,
) -> Result<PreparedCore24, PrepareCoreError24> {
    prepare_payment_core_24_with_digest(
        input,
        live_leaves,
        anchor_leaves,
        transport,
        host,
        trace_builder,
        HostDigest24,
    )
}

pub(crate) struct HostRawTraceBuilder24;

impl RawTraceBuilder24 for HostRawTraceBuilder24 {
    fn build_withdrawal_raw(
        &mut self,
        pub_w: &WithdrawalPublic24,
        input_w: &PairInputNoteWitness24,
        change_w: &OutputNoteWitness24,
        snapshot: PairLiveSnapshot24,
        output_lane: u8,
        ckpt_seq: u64,
    ) -> Result<(Trace24, PairForestTerminalStatement24), ()> {
        pure::withdrawal(pub_w, input_w, change_w, snapshot, output_lane, ckpt_seq)
    }

    fn build_transfer_raw(
        &mut self,
        pub_t: &PrivateTransferPublic24,
        input_w: &PairInputNoteWitness24,
        rec_w: &OutputNoteWitness24,
        change_w: &OutputNoteWitness24,
        snapshot: PairLiveSnapshot24,
        output_lane: u8,
        ckpt_seq: u64,
    ) -> Result<(Trace24, PairForestTerminalStatement24), ()> {
        pure::transfer(
            pub_t,
            input_w,
            rec_w,
            change_w,
            snapshot,
            output_lane,
            ckpt_seq,
        )
    }

    fn check_trace_canonical(&self, trace: &Trace24) -> bool {
        check_trace_canonical(trace).is_ok()
    }
}

pub(crate) struct ReadRpcTransportAdapter24<'a, R: ReadRpc24> {
    pub(crate) rpc: &'a mut R,
    pub(crate) d: &'a Deployment24,
    pub(crate) master: Pubkey,
    pub(crate) ckpt_seq: u64,
    pub(crate) lane_pks: [Pubkey; 8],
    pub(crate) err_msg: Option<String>,
}

impl<'a, R: ReadRpc24> RpcBridgeTransport24 for ReadRpcTransportAdapter24<'a, R> {
    fn fetch_owned_account(
        &mut self,
        _slot: usize,
    ) -> Result<RpcOwnedAccountResponse24, BridgeValidationError24> {
        let ckpt_pk = pool_v1_pair_forest_checkpoint_address(&self.d.pool, &self.master, self.ckpt_seq).0;
        match self.rpc.read_owned(ckpt_pk, self.d.pool) {
            Ok(data) => Ok(RpcOwnedAccountResponse24 {
                is_null: false,
                owner_matches: true,
                data,
            }),
            Err(e) => {
                self.err_msg = Some(e);
                Err(BridgeValidationError24::NotFound)
            }
        }
    }

    fn fetch_lanes_batch(
        &mut self,
        order: &[u8; 8],
    ) -> Result<Vec<RpcOwnedAccountResponse24>, BridgeValidationError24> {
        let mut addrs = [Pubkey::default(); 8];
        for (slot, &lane_id) in order.iter().enumerate() {
            let pk = pool_v1_pair_forest_lane_address(&self.d.pool, &self.master, lane_id)
                .map_err(|_| BridgeValidationError24::LengthMismatch)?
                .0;
            addrs[slot] = pk;
            self.lane_pks[usize::from(lane_id)] = pk;
        }
        let res = self.rpc.read_owned_many(&addrs, self.d.pool);
        if res.len() != 8 {
            self.err_msg = Some("expected 8 lane results".into());
            return Err(BridgeValidationError24::LengthMismatch);
        }
        let mut out = Vec::with_capacity(8);
        for r in res {
            match r {
                Ok(data) => out.push(RpcOwnedAccountResponse24 {
                    is_null: false,
                    owner_matches: true,
                    data,
                }),
                Err(e) => {
                    if self.err_msg.is_none() {
                        self.err_msg = Some(e);
                    }
                    out.push(RpcOwnedAccountResponse24 {
                        is_null: true,
                        owner_matches: false,
                        data: Vec::new(),
                    });
                }
            }
        }
        Ok(out)
    }

    fn reserve_nonce_call(&mut self, _statement: &[u8; 32], _nonce: &[u8; 32]) -> Result<bool, ()> {
        Err(())
    }
}

pub(crate) struct HostPrepareHost24<'a> {
    pub(crate) d: &'a Deployment24,
    pub(crate) master: Pubkey,
    pub(crate) change_opening: NoteOpening24,
    pub(crate) change_key: ChangeNoteKey,
    pub(crate) rec_opening: Option<NoteOpening24>,
    pub(crate) recipient_xwing: Option<XWingPublicKey>,
    /// 24-byte KDF salt for the change envelope (the spend tag), or `None` for a random one.
    pub(crate) spent_tag: Option<[u8; 24]>,
    pub(crate) err_msg: Option<String>,
}

impl<'a> HostPrepareHost24<'a> {
    fn seal_change(&self, ctx: &NoteContext24) -> Result<[u8; CHANGE_ENVELOPE_24_BYTES], crate::envelope_v2::Envelope24Error> {
        match &self.spent_tag {
            Some(t) => encrypt_change_note_24_with_salt(&self.change_opening, ctx, &self.change_key, t),
            None => encrypt_change_note_24(&self.change_opening, ctx, &self.change_key),
        }
    }
}

impl<'a> PrepareHost24 for HostPrepareHost24<'a> {
    fn derive_bumps(&mut self, output_lane: u8, plan: &BumpHintsPlan24) -> [u8; 4] {
        let output_lane_pk =
            pool_v1_pair_forest_lane_address(&self.d.pool, &self.master, output_lane)
                .expect("valid lane_id < 8")
                .0;
        let (_, cur_page_bump) =
            pool_v1_root_page_address(&self.d.pool, &output_lane_pk, plan.cur_page_num);
        let next_page_bump = if plan.need_next_page {
            pool_v1_root_page_address(&self.d.pool, &output_lane_pk, plan.next_page_num).1
        } else {
            0
        };
        let vault_auth_bump = if plan.need_vault_auth {
            self.d.vault_authority().1
        } else {
            0
        };
        let vault_bump = if plan.has_custody {
            self.d.vault().1
        } else {
            0
        };
        [cur_page_bump, next_page_bump, vault_auth_bump, vault_bump]
    }

    fn encrypt_withdrawal_change(
        &mut self,
        next_pair_index: u64,
        _change_cm: &Digest24,
    ) -> Result<[u8; CHANGE_ENVELOPE_24_BYTES], ()> {
        let chg_ctx = NoteContext24::new(
            self.master.to_bytes(),
            self.d.domain,
            next_pair_index * 2,
            self.change_opening.commitment_bytes(),
        )
        .map_err(|e| {
            self.err_msg = Some(format!("{e:?}"));
        })?;
        self.seal_change(&chg_ctx).map_err(|e| {
            self.err_msg = Some(format!("{e:?}"));
        })
    }

    fn encrypt_transfer_envelopes(
        &mut self,
        next_pair_index: u64,
        _rec_cm: &Digest24,
        _change_cm: &Digest24,
    ) -> Result<([u8; RECIPIENT_ENVELOPE_24_BYTES], [u8; CHANGE_ENVELOPE_24_BYTES]), ()> {
        let rec_opening = self.rec_opening.as_ref().ok_or(())?;
        let recipient_xwing = self.recipient_xwing.as_ref().ok_or(())?;
        let rec_ctx = NoteContext24::new(
            self.master.to_bytes(),
            self.d.domain,
            next_pair_index * 2,
            rec_opening.commitment_bytes(),
        )
        .map_err(|e| {
            self.err_msg = Some(format!("{e:?}"));
        })?;
        let chg_ctx = NoteContext24::new(
            self.master.to_bytes(),
            self.d.domain,
            next_pair_index * 2 + 1,
            self.change_opening.commitment_bytes(),
        )
        .map_err(|e| {
            self.err_msg = Some(format!("{e:?}"));
        })?;
        let rec_ct = encrypt_recipient_note_24(rec_opening, &rec_ctx, recipient_xwing).map_err(|e| {
            self.err_msg = Some(format!("{e:?}"));
        })?;
        let chg_ct = self.seal_change(&chg_ctx).map_err(|e| {
            self.err_msg = Some(format!("{e:?}"));
        })?;
        Ok((rec_ct, chg_ct))
    }
}

pub(crate) struct ParsedPayment24 {
    pub(crate) deployment: Deployment24,
    pub(crate) master: Pubkey,
    pub(crate) input: PrepareInput24,
    pub(crate) live_leaves: [Vec<PairLeafWitness24>; 8],
    pub(crate) anchor_leaves: [Vec<PairLeafWitness24>; 8],
    pub(crate) change_opening: NoteOpening24,
    pub(crate) change_key: ChangeNoteKey,
    pub(crate) rec_opening: Option<NoteOpening24>,
    pub(crate) recipient_xwing: Option<XWingPublicKey>,
    pub(crate) spent_tag: Option<[u8; 24]>,
    pub(crate) withdrawal: bool,
}

pub(crate) fn parse_payment_24(v: &Value) -> Result<ParsedPayment24, String> {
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

    let input_v = &v["input"];
    let nk = dg24(&input_v["key"])?;
    let auth_secret = dg24(&input_v["auth_secret"])?;
    let owner = dg24(&input_v["owner"])?;
    let in_salt = dg24(&input_v["salt"])?;
    let in_val = parse_u32_value(&input_v["value"], "input.value")?;
    let ckpt_seq = v["checkpoint"].as_u64().ok_or("checkpoint")?;
    let expiry_slot: u32 = v["expiry_slot"]
        .as_u64()
        .and_then(|e| u32::try_from(e).ok())
        .ok_or("expiry_slot")?;

    let fee = parse_u32_value(&v["fee"]["amount"], "fee.amount")?;
    let fee_payout_pk = if fee > 0 {
        p(v["fee"]["payout"].as_str().ok_or("fee.payout")?)?
    } else {
        Pubkey::default()
    };
    let fee_payout = fee_payout_pk.to_bytes();

    let change_key_bytes: [u8; 32] = unhex_fixed(v["change_key"].as_str().ok_or("change_key")?)?;
    let change_key = ChangeNoteKey::from_bytes(change_key_bytes);
    let change_opening = opening24(&v["change"], d.asset_id)?;
    let change_w = output24(&v["change"])?;
    let change_salt = change_opening.salt();

    let withdrawal = v["withdrawal"].as_bool() == Some(true);
    let (intent, rec_opening, recipient_xwing) = if withdrawal {
        let amount = withdrawal_amount_24(v)?;
        let dest_pk = p(v["destination"].as_str().ok_or("destination")?)?;
        let vault_bytes = d.vault().0.to_bytes();
        (
            PaymentIntent24::Withdrawal {
                amount,
                dest: dest_pk.to_bytes(),
                vault: vault_bytes,
            },
            None,
            None,
        )
    } else {
        let rec_op = opening24(&v["recipient"], d.asset_id)?;
        let rec_w = output24(&v["recipient"])?;
        let rec_salt = rec_op.salt();
        let rec_xwing = if let Some(hex_pk) = v.get("recipient_xwing").and_then(Value::as_str) {
            XWingPublicKey::from_slice(&unhex(hex_pk)?).map_err(|_| "bad recipient_xwing")?
        } else if let Some(addr_str) = v.get("recipient_address").and_then(Value::as_str) {
            *PqAddressV2::decode(addr_str)
                .map_err(|e| format!("bad recipient_address: {e:?}"))?
                .xwing_public_key()
        } else {
            return Err("missing recipient_xwing or recipient_address".into());
        };
        (
            PaymentIntent24::Transfer {
                recipient_owner: rec_w.owner_key,
                recipient_value: rec_w.value,
                recipient_salt: rec_salt,
            },
            Some(rec_op),
            Some(rec_xwing),
        )
    };

    // Spend tag for the change envelope: only when the caller supplies the tag key.
    let spent_tag = match v.get("spent_tag_key").and_then(Value::as_str) {
        Some(k) => {
            let key: [u8; 32] = unhex_fixed(k)?;
            let cm = opening24(input_v, d.asset_id)?.commitment_bytes();
            Some(crate::history_v2::spent_tag(&key, &cm))
        }
        None => None,
    };

    let input = PrepareInput24 {
        profile: d.profile,
        release: d.release,
        pool_program: d.pool.to_bytes(),
        master: master.to_bytes(),
        domain: d.domain,
        asset_id: d.asset_id,
        is_native_sol: d.is_native_sol(),
        ckpt_seq,
        auth_secret,
        nk,
        owner,
        in_salt,
        in_val,
        fee,
        fee_payout,
        expiry_slot,
        change_owner: change_w.owner_key,
        change_value: change_w.value,
        change_salt,
        intent,
    };

    Ok(ParsedPayment24 {
        deployment: d,
        master,
        input,
        live_leaves,
        anchor_leaves,
        change_opening,
        change_key,
        rec_opening,
        recipient_xwing,
        spent_tag,
        withdrawal,
    })
}

pub(crate) fn format_prepare_error_24(
    e: PrepareCoreError24,
    withdrawal: bool,
    is_native_sol: bool,
    transport_err: Option<String>,
    host_err: Option<String>,
    trace_err: Option<CanonicalCheckError24>,
) -> String {
    match e {
        PrepareCoreError24::OwnerKeyMismatch => "input key/owner mismatch".into(),
        PrepareCoreError24::InputNotFound => "input commitment not found in anchor forest".into(),
        PrepareCoreError24::InvalidOutputLane => "output lane".into(),
        PrepareCoreError24::LaneRead(_) => transport_err.unwrap_or_else(|| "lane read failed".into()),
        PrepareCoreError24::DecodeLane => "decode live lane24".into(),
        PrepareCoreError24::LiveLaneMismatch => "live output lane mismatch with events".into(),
        PrepareCoreError24::CheckpointRead(_) => {
            transport_err.unwrap_or_else(|| "checkpoint read failed".into())
        }
        PrepareCoreError24::DecodeCheckpoint => "decode checkpoint24".into(),
        PrepareCoreError24::CheckpointRootMismatch => "checkpoint global_root mismatch".into(),
        PrepareCoreError24::ChangeSaltMismatch => {
            "change salt does not match Option D1 derived change salt".into()
        }
        PrepareCoreError24::RecipientSaltMismatch => {
            "recipient salt does not match Option D1 derived recipient salt".into()
        }
        PrepareCoreError24::InvalidWithdrawalAmount => "invalid withdrawal amount".into(),
        PrepareCoreError24::ConservationMismatch => {
            if withdrawal {
                "withdrawal conservation mismatch".into()
            } else {
                "transfer conservation mismatch".into()
            }
        }
        PrepareCoreError24::InvalidDestination => {
            if is_native_sol {
                "invalid native withdrawal destination".into()
            } else {
                "invalid SPL withdrawal destination".into()
            }
        }
        PrepareCoreError24::EnvelopeEncrypt => {
            host_err.unwrap_or_else(|| "envelope encryption failed".into())
        }
        PrepareCoreError24::TraceBuild => format!("trace build failed: {trace_err:?}"),
        PrepareCoreError24::EncodeRequest => "encode request24".into(),
        PrepareCoreError24::InvalidCarrier => "encode carrier: InvalidCarrier".into(),
        PrepareCoreError24::CarrierDigestMismatch => "carrier digest mismatch".into(),
        PrepareCoreError24::ExternalIo => "external IO failed".into(),
    }
}

pub fn prepare_24(v: &Value, rpc: &mut impl ReadRpc24) -> Result<PreparedPayment24, String> {
    let parsed = parse_payment_24(v)?;
    let mut transport = ReadRpcTransportAdapter24 {
        rpc,
        d: &parsed.deployment,
        master: parsed.master,
        ckpt_seq: parsed.input.ckpt_seq,
        lane_pks: [Pubkey::default(); 8],
        err_msg: None,
    };
    let mut host = HostPrepareHost24 {
        d: &parsed.deployment,
        master: parsed.master,
        change_opening: parsed.change_opening,
        change_key: parsed.change_key,
        rec_opening: parsed.rec_opening,
        recipient_xwing: parsed.recipient_xwing,
        spent_tag: parsed.spent_tag,
        err_msg: None,
    };
    let mut trace_builder = CanonicalTraceBuilderCore24::new(HostRawTraceBuilder24);

    let core = prepare_payment_core_24_host(
        &parsed.input,
        &parsed.live_leaves,
        &parsed.anchor_leaves,
        &mut transport,
        &mut host,
        &mut trace_builder,
    )
    .map_err(|e| {
        format_prepare_error_24(
            e,
            parsed.withdrawal,
            parsed.deployment.is_native_sol(),
            transport.err_msg,
            host.err_msg,
            trace_builder.last_error,
        )
    })?;

    Ok(PreparedPayment24 {
        deployment: parsed.deployment,
        request: core.request,
        statement: core.statement,
        trace: core.trace,
        carrier: core.carrier,
        bump_hints: core.bump_hints,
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
                rpc.destination_native_balance(dest)?
            } else {
                rpc.destination_token_amount(dest, d.token_program, d.mint)?
            };
            let expected = before + u64::from(w.amount) * unit;
            let dest_paid_fee = v
                .get("destination_pays_fee")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            let exact_cost = v.get("destination_pays_exact_cost").and_then(Value::as_u64);
            let ok_delta = if dest_paid_fee && d.is_native_sol() {
                match exact_cost {
                    Some(cost) => expected.checked_sub(cost) == Some(after),
                    None => after <= expected && after >= expected.saturating_sub(5_000_000),
                }
            } else {
                after == expected
            };
            if !ok_delta {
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

// Canonical field-word validation and trace-builder wrappers for V2-PIN-5R4.
// Rejects any non-canonical M31 word (word >= P = 2^31 - 1), non-Boolean occupancy,
// out-of-range value/amount/fee (>= VALUE_LIMIT = 2^30), or mismatched output lane
// before invoking the pinned V2-PIN-5 trace builders, and checks the returned trace.

pub fn parse_u32_field(v: &Value, label: &str) -> Result<u32, String> {
    let raw = v.as_u64().ok_or_else(|| format!("expected integer {label}"))?;
    let word = u32::try_from(raw).map_err(|_| format!("{label} exceeds u32 range"))?;
    if word >= P {
        return Err(format!("non-canonical field word for {label}: {word}"));
    }
    Ok(word)
}

pub fn parse_u32_value(v: &Value, label: &str) -> Result<u32, String> {
    let raw = v.as_u64().ok_or_else(|| format!("expected integer {label}"))?;
    let val = u32::try_from(raw).map_err(|_| format!("{label} exceeds u32 range"))?;
    if val >= aspis_statement::VALUE_LIMIT {
        return Err(format!("{label} out of range: {val}"));
    }
    Ok(val)
}

pub fn validate_deposit_amount_u64(raw: u64) -> Result<u32, String> {
    let amount = u32::try_from(raw).map_err(|_| "deposit amount exceeds u32 range".to_string())?;
    if amount == 0 || amount >= aspis_statement::VALUE_LIMIT {
        return Err(format!("invalid deposit amount: {amount}"));
    }
    Ok(amount)
}

pub fn validate_browser_note_args(
    value: u32,
    pay: u32,
    fee: u32,
    asset_id: u32,
) -> Result<(), String> {
    if asset_id >= P {
        return Err(format!("non-canonical asset_id: {asset_id}"));
    }
    if value >= aspis_statement::VALUE_LIMIT
        || pay >= aspis_statement::VALUE_LIMIT
        || fee >= aspis_statement::VALUE_LIMIT
    {
        return Err("note value, pay, or fee out of range".into());
    }
    if u64::from(pay) + u64::from(fee) > u64::from(value) {
        return Err("payment and fee exceed note value".into());
    }
    Ok(())
}

pub fn check_m31_canonical(word: M31, label: &str) -> Result<(), String> {
    if word.0 >= P {
        return Err(format!("non-canonical M31 word for {label}: {}", word.0));
    }
    Ok(())
}

pub fn check_digest24_canonical(d: &Digest24, label: &str) -> Result<(), String> {
    for (i, limb) in d.iter().enumerate() {
        if limb.0 >= P {
            return Err(format!("non-canonical M31 word for {label}[{i}]: {}", limb.0));
        }
    }
    Ok(())
}

pub fn check_pair_leaf_canonical(leaf: &PairLeafWitness24, label: &str) -> Result<(), String> {
    check_digest24_canonical(&leaf.first_commitment, &format!("{label}.first_commitment"))?;
    check_digest24_canonical(&leaf.second_commitment, &format!("{label}.second_commitment"))?;
    if leaf.second_occupied.0 > 1 {
        return Err(format!(
            "non-boolean occupancy for {label}.second_occupied: {}",
            leaf.second_occupied.0
        ));
    }
    check_m31_canonical(
        leaf.second_occupancy_inverse,
        &format!("{label}.second_occupancy_inverse"),
    )?;
    Ok(())
}

pub fn check_input_witness_canonical(input: &PairInputNoteWitness24) -> Result<(), String> {
    check_digest24_canonical(&input.auth_secret, "input.auth_secret")?;
    check_digest24_canonical(&input.nullifier_key, "input.nullifier_key")?;
    if input.value >= aspis_statement::VALUE_LIMIT {
        return Err(format!("input.value out of range: {}", input.value));
    }
    check_digest24_canonical(&input.salt, "input.salt")?;
    check_pair_leaf_canonical(&input.pair_leaf, "input.pair_leaf")?;
    for (i, sib) in input.membership_siblings.iter().enumerate() {
        check_digest24_canonical(sib, &format!("input.membership_siblings[{i}]"))?;
    }
    for (i, sib) in input.super_root_siblings.iter().enumerate() {
        check_digest24_canonical(sib, &format!("input.super_root_siblings[{i}]"))?;
    }
    Ok(())
}

pub fn check_output_witness_canonical(out: &OutputNoteWitness24, label: &str) -> Result<(), String> {
    check_digest24_canonical(&out.owner_key, &format!("{label}.owner_key"))?;
    if out.value >= aspis_statement::VALUE_LIMIT {
        return Err(format!("{label}.value out of range: {}", out.value));
    }
    Ok(())
}

pub fn check_snapshot_canonical(snapshot: &PairLiveSnapshot24) -> Result<(), String> {
    check_digest24_canonical(&snapshot.current_root, "snapshot.current_root")?;
    for (i, node) in snapshot.frontier.iter().enumerate() {
        check_digest24_canonical(node, &format!("snapshot.frontier[{i}]"))?;
    }
    Ok(())
}

pub fn check_transfer_public_canonical(public: &PrivateTransferPublic24) -> Result<(), String> {
    check_digest24_canonical(&public.anchor_root, "public.anchor_root")?;
    check_digest24_canonical(&public.nullifier, "public.nullifier")?;
    check_m31_canonical(public.asset_id, "public.asset_id")?;
    check_digest24_canonical(&public.recipient_commitment, "public.recipient_commitment")?;
    check_digest24_canonical(&public.change_commitment, "public.change_commitment")?;
    if public.fee_amount >= aspis_statement::VALUE_LIMIT {
        return Err(format!("public.fee_amount out of range: {}", public.fee_amount));
    }
    Ok(())
}

pub fn check_withdrawal_public_canonical(public: &WithdrawalPublic24) -> Result<(), String> {
    check_digest24_canonical(&public.anchor_root, "public.anchor_root")?;
    check_digest24_canonical(&public.nullifier, "public.nullifier")?;
    check_m31_canonical(public.asset_id, "public.asset_id")?;
    if public.amount == 0 || public.amount >= aspis_statement::VALUE_LIMIT {
        return Err(format!("public.amount out of range: {}", public.amount));
    }
    check_digest24_canonical(&public.change_commitment, "public.change_commitment")?;
    if public.fee_amount >= aspis_statement::VALUE_LIMIT {
        return Err(format!("public.fee_amount out of range: {}", public.fee_amount));
    }
    Ok(())
}

pub fn check_trace_canonical(trace: &Trace24) -> Result<(), String> {
    for (c, col) in trace.state.iter().enumerate() {
        if col.len() != aspis_statement::pool_v1::f5w24_trace::TRACE_ROWS_24 {
            return Err(format!("trace.state[{c}] unexpected length {}", col.len()));
        }
        for (r, cell) in col.iter().enumerate() {
            if cell.0 >= P {
                return Err(format!(
                    "non-canonical trace cell at state[{c}][{r}]: {}",
                    cell.0
                ));
            }
        }
    }
    for (c, col) in trace.aux.iter().enumerate() {
        if col.len() != aspis_statement::pool_v1::f5w24_trace::TRACE_ROWS_24 {
            return Err(format!("trace.aux[{c}] unexpected length {}", col.len()));
        }
        for (r, cell) in col.iter().enumerate() {
            if cell.0 >= P {
                return Err(format!(
                    "non-canonical trace cell at aux[{c}][{r}]: {}",
                    cell.0
                ));
            }
        }
    }
    Ok(())
}

pub fn build_transfer_trace_24_canonical(
    public: &PrivateTransferPublic24,
    input: &PairInputNoteWitness24,
    recipient: &OutputNoteWitness24,
    change: &OutputNoteWitness24,
    snapshot: PairLiveSnapshot24,
    output_lane: u8,
    checkpoint_sequence: u64,
) -> Result<(Trace24, PairForestTerminalStatement24), String> {
    let mut builder = CanonicalTraceBuilderCore24::new(HostRawTraceBuilder24);
    builder
        .build_transfer(
            public,
            input,
            recipient,
            change,
            snapshot,
            output_lane,
            checkpoint_sequence,
        )
        .map_err(|()| format!("build_transfer_trace_24_canonical: {:?}", builder.last_error))
}

pub fn build_withdrawal_trace_24_canonical(
    public: &WithdrawalPublic24,
    input: &PairInputNoteWitness24,
    change: &OutputNoteWitness24,
    snapshot: PairLiveSnapshot24,
    output_lane: u8,
    checkpoint_sequence: u64,
) -> Result<(Trace24, PairForestTerminalStatement24), String> {
    let mut builder = CanonicalTraceBuilderCore24::new(HostRawTraceBuilder24);
    builder
        .build_withdrawal(
            public,
            input,
            change,
            snapshot,
            output_lane,
            checkpoint_sequence,
        )
        .map_err(|()| format!("build_withdrawal_trace_24_canonical: {:?}", builder.last_error))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn destination_amount_from_relayer_facts() {
        let tp = Pubkey::new_from_array([3u8; 32]);
        let mint = Pubkey::new_from_array([4u8; 32]);
        let missing = json!({"commitment":"finalized","exists":false,"lamports":0,"owner":null,"data_len":0,"token":null});
        assert_eq!(destination_amount_from_facts_24(&missing, true, tp, mint), Ok(0));
        assert!(destination_amount_from_facts_24(&missing, false, tp, mint).is_err());
        let sol = json!({"commitment":"finalized","exists":true,"lamports":5_000_000u64,"owner":"11111111111111111111111111111111","data_len":0,"token":null});
        assert_eq!(destination_amount_from_facts_24(&sol, true, tp, mint), Ok(5_000_000));
        let tok = json!({"commitment":"finalized","exists":true,"lamports":2_039_280u64,"owner":tp.to_string(),"data_len":165,
            "token":{"mint":mint.to_string(),"amount":42u64,"state":1,"is_native_flag":0}});
        assert_eq!(destination_amount_from_facts_24(&tok, false, tp, mint), Ok(42));
        let mut wrong_mint = tok.clone();
        wrong_mint["token"]["mint"] = json!(Pubkey::new_from_array([5u8; 32]).to_string());
        assert!(destination_amount_from_facts_24(&wrong_mint, false, tp, mint).is_err());
        let mut wrong_owner = tok.clone();
        wrong_owner["owner"] = json!("11111111111111111111111111111111");
        assert!(destination_amount_from_facts_24(&wrong_owner, false, tp, mint).is_err());
        let mut wrong_len = tok.clone();
        wrong_len["data_len"] = json!(82);
        assert!(destination_amount_from_facts_24(&wrong_len, false, tp, mint).is_err());
        let mut not_final = sol.clone();
        not_final["commitment"] = json!("confirmed");
        assert!(destination_amount_from_facts_24(&not_final, true, tp, mint).is_err());
    }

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
            payment: PaymentPublic24::Withdrawal(WithdrawalPublic24 { expiry_slot: u32::MAX,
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

    fn canonical_case(
        nk0: u32,
    ) -> (
        PrivateTransferPublic24,
        WithdrawalPublic24,
        PairInputNoteWitness24,
        OutputNoteWitness24,
        OutputNoteWitness24,
        PairLiveSnapshot24,
        u8,
    ) {
        use aspis_statement::pool_v1::f5w24_types::IncrementalMerkleTree24;
        use aspis_statement::poseidon24::{derive_auth_key_24, note_commitment_24, split_owner};
        let mut nk = [M31(17); 10];
        nk[0] = M31(nk0);
        let mut sk = [M31(29); 10];
        sk[0] = M31((nk0.wrapping_add(7)) % aspis_core::field::P);
        let ak = derive_auth_key_24(&sk);
        let salt = derive_deposit_salt_24(0, 0).unwrap();
        let asset_id = M31(77);
        let cm = note_commitment_24(&split_owner(&ak, &nk), 1000, asset_id, &salt);
        let leaf = PairLeafWitness24::single_output(cm).unwrap();
        let tree = IncrementalMerkleTree24::empty();
        let mut roots = [tree.root; 8];
        roots[0] = tree.append_one(leaf.leaf_digest()).unwrap().0.root;
        let pair = merkle_node_compress_24(&roots[2], &roots[3]);
        let input = PairInputNoteWitness24 {
            auth_secret: sk,
            nullifier_key: nk,
            value: 1000,
            salt,
            pair_leaf: leaf,
            selected_second: false,
            membership_siblings: core::array::from_fn(|i| PAIR_EMPTY_ROOTS_24[i]),
            membership_index: 0,
            input_lane: 0,
            super_root_siblings: [roots[1], pair, merkle_node_compress_24(&pair, &pair)],
        };
        let (chg_salt, rec_salt) = derive_output_salts_24(&nk, &salt);
        let rec = OutputNoteWitness24 {
            owner_key: [M31(41); 10],
            value: 600,
        };
        let chg = OutputNoteWitness24 {
            owner_key: split_owner(&ak, &nk),
            value: 363,
        };
        let public = PrivateTransferPublic24 { expiry_slot: u32::MAX,
            pool: [65; 32],
            deployment_domain: [85; 32],
            anchor_sequence: 1,
            anchor_root: pair_forest_global_root_24(&roots),
            nullifier: derive_note_nullifier_24(&nk, &salt),
            asset_id,
            recipient_commitment: note_commitment_24(&rec.owner_key, 600, asset_id, &rec_salt),
            change_commitment: note_commitment_24(&chg.owner_key, 363, asset_id, &chg_salt),
            fee_amount: 37,
            fee_payout_token_account: [153; 32],
            delivery_digest: [170; 32],
        };
        let wd = WithdrawalPublic24 { expiry_slot: u32::MAX,
            pool: public.pool,
            deployment_domain: public.deployment_domain,
            anchor_sequence: 1,
            anchor_root: public.anchor_root,
            nullifier: public.nullifier,
            asset_id,
            amount: 600,
            destination_token_account: [136; 32],
            change_commitment: public.change_commitment,
            fee_amount: 37,
            fee_payout_token_account: [153; 32],
            delivery_digest: [170; 32],
        };
        let lane = pair_forest_output_lane_24(&public.nullifier).unwrap();
        let live = if lane == 0 {
            tree.append_one(leaf.leaf_digest()).unwrap().0
        } else {
            tree
        };
        let snapshot = PairLiveSnapshot24 {
            pool: public.pool,
            deployment_domain: public.deployment_domain,
            sequence: live.next_leaf_index,
            next_pair_index: live.next_leaf_index,
            current_root: live.root,
            frontier: live.frontier,
        };
        (public, wd, input, rec, chg, snapshot, lane)
    }

    #[test]
    fn pin5r4_builders_accept_canonical_boundaries_and_reject_noncanonical_words() {
        use aspis_core::field::P;
        // Canonical boundaries: 0 and P - 1 (2^31 - 2) succeed with canonical traces.
        for ok_word in [0u32, P - 1] {
            let (pub_t, pub_w, input, rec, chg, snapshot, lane) = canonical_case(ok_word);
            let (tr_t, st_t) =
                build_transfer_trace_24_canonical(&pub_t, &input, &rec, &chg, snapshot, lane, 1)
                    .unwrap();
            assert!(st_t.validate().is_ok());
            assert!(check_trace_canonical(&tr_t).is_ok());
            let (tr_w, st_w) =
                build_withdrawal_trace_24_canonical(&pub_w, &input, &chg, snapshot, lane, 1)
                    .unwrap();
            assert!(st_w.validate().is_ok());
            assert!(check_trace_canonical(&tr_w).is_ok());
        }

        // Mismatched output_lane rejected before returning a trace.
        let (pub_t, pub_w, input, rec, chg, snapshot, lane) = canonical_case(0);
        assert!(build_transfer_trace_24_canonical(
            &pub_t,
            &input,
            &rec,
            &chg,
            snapshot,
            (lane + 1) % 8,
            1
        )
        .is_err());
        assert!(build_withdrawal_trace_24_canonical(
            &pub_w,
            &input,
            &chg,
            snapshot,
            (lane + 1) % 8,
            1
        )
        .is_err());

        // Non-canonical boundary words: p = 2^31 - 1, p + 1 = 2^31, and u32::MAX.
        for bad in [P, P + 1, u32::MAX] {
            assert_eq!(P, (1u32 << 31) - 1);

            // Exact COUPLING13 counterexample: non-canonical nullifier_key[0].
            let mut bad_input = input.clone();
            bad_input.nullifier_key[0] = M31(bad);
            assert!(build_transfer_trace_24_canonical(
                &pub_t, &bad_input, &rec, &chg, snapshot, lane, 1
            )
            .is_err());
            assert!(build_withdrawal_trace_24_canonical(
                &pub_w, &bad_input, &chg, snapshot, lane, 1
            )
            .is_err());

            // Non-canonical salt, pair_leaf, occupancy, and Merkle siblings.
            let mut bad_input = input.clone();
            bad_input.salt[0] = M31(bad);
            assert!(build_transfer_trace_24_canonical(
                &pub_t, &bad_input, &rec, &chg, snapshot, lane, 1
            )
            .is_err());

            let mut bad_input = input.clone();
            bad_input.pair_leaf.first_commitment[0] = M31(bad);
            assert!(build_withdrawal_trace_24_canonical(
                &pub_w, &bad_input, &chg, snapshot, lane, 1
            )
            .is_err());

            let mut bad_input = input.clone();
            bad_input.pair_leaf.second_commitment[0] = M31(bad);
            assert!(build_transfer_trace_24_canonical(
                &pub_t, &bad_input, &rec, &chg, snapshot, lane, 1
            )
            .is_err());

            let mut bad_input = input.clone();
            bad_input.pair_leaf.second_occupied = M31(bad);
            assert!(build_withdrawal_trace_24_canonical(
                &pub_w, &bad_input, &chg, snapshot, lane, 1
            )
            .is_err());

            let mut bad_input = input.clone();
            bad_input.pair_leaf.second_occupancy_inverse = M31(bad);
            assert!(build_transfer_trace_24_canonical(
                &pub_t, &bad_input, &rec, &chg, snapshot, lane, 1
            )
            .is_err());

            let mut bad_input = input.clone();
            bad_input.membership_siblings[0][0] = M31(bad);
            assert!(build_withdrawal_trace_24_canonical(
                &pub_w, &bad_input, &chg, snapshot, lane, 1
            )
            .is_err());

            let mut bad_input = input.clone();
            bad_input.super_root_siblings[0][0] = M31(bad);
            assert!(build_transfer_trace_24_canonical(
                &pub_t, &bad_input, &rec, &chg, snapshot, lane, 1
            )
            .is_err());

            // Non-canonical public fields.
            let mut bad_pub_t = pub_t;
            bad_pub_t.asset_id = M31(bad);
            assert!(build_transfer_trace_24_canonical(
                &bad_pub_t, &input, &rec, &chg, snapshot, lane, 1
            )
            .is_err());
            let mut bad_pub_w = pub_w;
            bad_pub_w.asset_id = M31(bad);
            assert!(build_withdrawal_trace_24_canonical(
                &bad_pub_w, &input, &chg, snapshot, lane, 1
            )
            .is_err());
            let mut bad_pub_t = pub_t;
            bad_pub_t.recipient_commitment[0] = M31(bad);
            assert!(build_transfer_trace_24_canonical(
                &bad_pub_t, &input, &rec, &chg, snapshot, lane, 1
            )
            .is_err());
            let mut bad_pub_w = pub_w;
            bad_pub_w.anchor_root[0] = M31(bad);
            assert!(build_withdrawal_trace_24_canonical(
                &bad_pub_w, &input, &chg, snapshot, lane, 1
            )
            .is_err());
            let mut bad_pub_t = pub_t;
            bad_pub_t.nullifier[0] = M31(bad);
            assert!(build_transfer_trace_24_canonical(
                &bad_pub_t, &input, &rec, &chg, snapshot, lane, 1
            )
            .is_err());
            let mut bad_pub_w = pub_w;
            bad_pub_w.change_commitment[0] = M31(bad);
            assert!(build_withdrawal_trace_24_canonical(
                &bad_pub_w, &input, &chg, snapshot, lane, 1
            )
            .is_err());

            // Non-canonical output owners and snapshot nodes.
            let mut bad_rec = rec;
            bad_rec.owner_key[0] = M31(bad);
            assert!(build_transfer_trace_24_canonical(
                &pub_t, &input, &bad_rec, &chg, snapshot, lane, 1
            )
            .is_err());
            let mut bad_chg = chg;
            bad_chg.owner_key[0] = M31(bad);
            assert!(build_withdrawal_trace_24_canonical(
                &pub_w, &input, &bad_chg, snapshot, lane, 1
            )
            .is_err());
            let mut bad_snap = snapshot;
            bad_snap.current_root[0] = M31(bad);
            assert!(build_transfer_trace_24_canonical(
                &pub_t, &input, &rec, &chg, bad_snap, lane, 1
            )
            .is_err());
            let mut bad_snap = snapshot;
            bad_snap.frontier[0][0] = M31(bad);
            assert!(build_withdrawal_trace_24_canonical(
                &pub_w, &input, &chg, bad_snap, lane, 1
            )
            .is_err());

            // Post-build trace check catches any non-canonical cell.
            let mut bad_trace = Trace24::zero();
            bad_trace.state[0][12] = M31(bad);
            assert!(check_trace_canonical(&bad_trace).is_err());
            let mut bad_trace = Trace24::zero();
            bad_trace.aux[2][2] = M31(bad);
            assert!(check_trace_canonical(&bad_trace).is_err());
        }
        // Non-boolean occupancy word 2 is also rejected.
        let mut bad_input = input;
        bad_input.pair_leaf.second_occupied = M31(2);
        assert!(build_transfer_trace_24_canonical(
            &pub_t, &bad_input, &rec, &chg, snapshot, lane, 1
        )
        .is_err());
    }

    #[test]
    fn pin5r4_json_and_browser_parsers_reject_noncanonical_and_truncating_words() {
        use aspis_core::field::P;
        let base_deploy = json!({
            "pool": Pubkey::new_from_array([0x41; 32]).to_string(),
            "registry_program": Pubkey::new_from_array([0x44; 32]).to_string(),
            "verifier": Pubkey::new_from_array([0x45; 32]).to_string(),
            "upload": Pubkey::new_from_array([0x46; 32]).to_string(),
            "asset_id": P - 1,
        });
        assert_eq!(deployment24(&base_deploy).unwrap().asset_id, P - 1);
        assert_eq!(parse_u32_field(&json!(P - 1), "asset_id").unwrap(), P - 1);

        let canon_d = hex(&encode_digest24_canonical(&[M31(1); 10]));
        assert!(dg24(&json!(canon_d)).is_ok());

        for bad in [u64::from(P), u64::from(P) + 1, u64::from(u32::MAX), 1u64 << 32, (1u64 << 32) + 1] {
            let mut d = base_deploy.clone();
            d["asset_id"] = json!(bad);
            assert!(deployment24(&d).is_err(), "deployment24 must reject asset_id={bad}");
            assert!(parse_u32_field(&json!(bad), "asset_id").is_err());
            assert!(parse_u32_value(&json!(bad), "value").is_err());
            assert!(validate_deposit_amount_u64(bad).is_err());
            assert!(opening24(&json!({"owner": canon_d, "salt": canon_d, "value": bad, "asset": 1}), 1).is_err());
            assert!(opening24(&json!({"owner": canon_d, "salt": canon_d, "value": 1, "asset": bad}), 1).is_err());
            assert!(output24(&json!({"owner": canon_d, "value": bad})).is_err());
            if let Ok(bad32) = u32::try_from(bad) {
                let mut raw = [0u8; DIGEST24_BYTES];
                raw[..4].copy_from_slice(&bad32.to_le_bytes());
                assert!(dg24(&json!(hex(&raw))).is_err(), "dg24 must reject word={bad32}");
                assert!(validate_browser_note_args(10, 5, 0, bad32).is_err());
                assert!(validate_browser_note_args(bad32, 0, 0, 1).is_err());
                assert!(validate_browser_note_args(10, bad32, 0, 1).is_err());
                assert!(validate_browser_note_args(10, 0, bad32, 1).is_err());
            }
        }
        assert!(validate_deposit_amount_u64(0).is_err());
        assert!(validate_deposit_amount_u64(u64::from(aspis_statement::VALUE_LIMIT)).is_err());
        assert_eq!(validate_deposit_amount_u64(u64::from(aspis_statement::VALUE_LIMIT - 1)).unwrap(), aspis_statement::VALUE_LIMIT - 1);
        assert!(validate_browser_note_args(10, 5, 5, P - 1).is_ok());
        assert!(validate_browser_note_args(10, 6, 5, 1).is_err());
    }

    #[test]
    fn pin5r7_pure_entry_helpers_match_host_behaviour() {
        use aspis_core::digest::{Digest32, LegacyHashFn};
        use aspis_prover::HOST_HASH;

        let parts: [&[u8]; 3] = [b"aspis-test", &[1, 2, 3, 4], &[0xff; 32]];
        assert_eq!(HostDigest24.digest(&parts), LegacyHashFn(HOST_HASH).digest(&parts));

        let req_hash = [0x42u8; 32];
        let chg_ct = [0x11u8; CHANGE_ENVELOPE_24_BYTES];
        let rec_ct = [0x22u8; RECIPIENT_ENVELOPE_24_BYTES];
        let (c_w, d_w) = encode_carrier_24_with_digest(true, &req_hash, None, &chg_ct, HostDigest24).unwrap();
        assert_eq!(c_w.len(), crate::envelope_v2::ASC8_V2_WITHDRAWAL_CARRIER_24_BYTES);
        assert_eq!(d_w, delivery_digest_24_with_digest(None, &chg_ct, HostDigest24));
        assert_eq!(&c_w[0..4], b"ASC8");
        assert_eq!(c_w[4], 2);
        assert_eq!(c_w[5], 2);
        assert_eq!(c_w[6], 0x02);
        assert_eq!(c_w[12], 0x03);
        assert_eq!(&c_w[208..], &chg_ct[..]);
        let (c_t, d_t) = encode_carrier_24_with_digest(false, &req_hash, Some(&rec_ct), &chg_ct, HostDigest24).unwrap();
        assert_eq!(c_t.len(), crate::envelope_v2::ASC8_V2_TRANSFER_CARRIER_24_BYTES);
        assert_eq!(d_t, delivery_digest_24_with_digest(Some(&rec_ct), &chg_ct, HostDigest24));
        assert_eq!(c_t[5], 1);
        assert_eq!(c_t[6], 0x03);
        assert_eq!(&c_t[208..208 + RECIPIENT_ENVELOPE_24_BYTES], &rec_ct[..]);
        assert_eq!(&c_t[208 + RECIPIENT_ENVELOPE_24_BYTES..], &chg_ct[..]);

        let vault = [0x01u8; 32];
        let payout = [0x02u8; 32];
        let dest = [0x03u8; 32];
        assert!(destination_valid_24(&dest, &vault, 37, &payout));
        assert!(!destination_valid_24(&vault, &vault, 0, &payout));
        assert!(!destination_valid_24(&payout, &vault, 37, &payout));
        assert!(destination_valid_24(&payout, &vault, 0, &payout));
        assert!(!withdrawal_amount_valid_24(0, 100));
        assert!(!withdrawal_amount_valid_24(101, 100));
        assert!(!withdrawal_amount_valid_24(1u64 << 30, 1u64 << 30));
        assert!(withdrawal_amount_valid_24(100, 100));

        let plan_roll = bump_hints_plan_24((ROOT_PAGE_24_CAPACITY as u64) - 1, true, 37, false);
        assert!(plan_roll.need_next_page && plan_roll.has_custody && plan_roll.need_vault_auth);
        assert_eq!(select_bump_hints_24(&plan_roll, 11, 22, 33, 44), [11, 22, 33, 44]);
        let plan_tx0 = bump_hints_plan_24(0, false, 0, true);
        assert!(!plan_tx0.need_next_page && !plan_tx0.has_custody && !plan_tx0.need_vault_auth);
        assert_eq!(select_bump_hints_24(&plan_tx0, 11, 22, 33, 44), [11, 0, 0, 0]);
    }

    #[test]
    fn pin5r8_wrap4_bridge_canonical_and_prepare_helpers() {
        // 1. Bridge24 pure validation & fail-closed 8-lane selection (D6).
        assert_eq!(
            decode_owned_response_24(RpcOwnedAccountResponse24 {
                is_null: true,
                owner_matches: true,
                data: vec![1, 2],
            }),
            Err(BridgeValidationError24::NotFound)
        );
        assert_eq!(
            decode_owned_response_24(RpcOwnedAccountResponse24 {
                is_null: false,
                owner_matches: false,
                data: vec![1, 2],
            }),
            Err(BridgeValidationError24::OwnerMismatch)
        );
        assert_eq!(
            decode_owned_response_24(RpcOwnedAccountResponse24 {
                is_null: false,
                owner_matches: true,
                data: vec![0u8; MAX_RPC_ACCOUNT_DATA_BYTES + 1],
            }),
            Err(BridgeValidationError24::DataTooLarge)
        );

        struct MockTransport {
            last_order: Option<[u8; 8]>,
            lanes: Vec<RpcOwnedAccountResponse24>,
            reserve_res: Result<bool, ()>,
        }
        impl RpcBridgeTransport24 for MockTransport {
            fn fetch_owned_account(
                &mut self,
                _slot: usize,
            ) -> Result<RpcOwnedAccountResponse24, BridgeValidationError24> {
                Ok(RpcOwnedAccountResponse24 {
                    is_null: false,
                    owner_matches: true,
                    data: vec![0xaa],
                })
            }
            fn fetch_lanes_batch(
                &mut self,
                order: &[u8; 8],
            ) -> Result<Vec<RpcOwnedAccountResponse24>, BridgeValidationError24> {
                self.last_order = Some(*order);
                Ok(self.lanes.clone())
            }
            fn reserve_nonce_call(
                &mut self,
                _statement: &[u8; 32],
                _nonce: &[u8; 32],
            ) -> Result<bool, ()> {
                self.reserve_res
            }
        }

        let lanes: Vec<_> = (0u8..8)
            .map(|i| RpcOwnedAccountResponse24 {
                is_null: false,
                owner_matches: true,
                data: vec![i, i + 10],
            })
            .collect();
        for lane in 0u8..8 {
            let mut tr = MockTransport {
                last_order: None,
                lanes: lanes.clone(),
                reserve_res: Ok(true),
            };
            let got = bridge_select_lane_from_8_24(&mut tr, lane).unwrap();
            assert_eq!(tr.last_order, Some([0, 1, 2, 3, 4, 5, 6, 7]));
            assert_eq!(got, vec![lane, lane + 10]);
        }
        let mut tr_short = MockTransport {
            last_order: None,
            lanes: lanes[..7].to_vec(),
            reserve_res: Ok(false),
        };
        assert_eq!(
            bridge_select_lane_from_8_24(&mut tr_short, 0),
            Err(BridgeValidationError24::LengthMismatch)
        );
        assert!(!bridge_reserve_nonce_24(&mut tr_short, &[1; 32], &[2; 32]));
        tr_short.reserve_res = Err(());
        assert!(!bridge_reserve_nonce_24(&mut tr_short, &[1; 32], &[2; 32]));
        tr_short.reserve_res = Ok(true);
        assert!(bridge_reserve_nonce_24(&mut tr_short, &[1; 32], &[2; 32]));

        // 2. CanonicalTraceBuilderCore24 enforces canonicality and lane match.
        let (pub_t, pub_w, input, rec, chg, snapshot, lane) = canonical_case(0);
        let mut cb = CanonicalTraceBuilderCore24::new(HostRawTraceBuilder24);
        assert!(cb
            .build_withdrawal(&pub_w, &input, &chg, snapshot, (lane + 1) % 8, 1)
            .is_err());
        assert_eq!(cb.last_error, Some(CanonicalCheckError24::OutputLaneMismatch));
        assert!(cb
            .build_transfer(&pub_t, &input, &rec, &chg, snapshot, lane, 1)
            .is_ok());
    }
}
