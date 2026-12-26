//! Fail-closed decoding of V2-PIN-5R Pool transactions, instructions, accounts,
//! checkpoints, root pages, nullifier markers, and `ASC8` v2 carriers.

use crate::types::{
    hex_encode, IndexedCarrierRecordV2, IndexedCheckpointV2, IndexedNullifierMarkerV2,
    IndexedRootPageV2, IndexerError, RpcCommitmentV2, NOOP_PROGRAM_ID,
};
use aspis_pool::pair_forest_w24::{
    decode_pair_forest_deposit_w24_instruction, pool_v1_pair_forest_nullifier_marker_24_address,
    NULLIFIER_MARKER_24_BYTES, NULLIFIER_MARKER_24_MAGIC, POOL_V24_CHECKPOINT_MAGIC,
    POOL_V24_DEPOSIT_HEADER_BYTES, POOL_V24_DEPOSIT_MAGIC, POOL_V24_INITIALIZE_MAGIC,
    W24_BUMP_HINTS_BYTES,
};
use aspis_pool::{
    pool_v1_pair_forest_checkpoint_address, pool_v1_pair_forest_lane_address,
    pool_v1_root_page_address,
};
use aspis_statement::pool_v1::f5w24_types::{
    pair_forest_output_lane_24, PairForestCheckpoint24, PairForestLaneState24,
    PairForestTerminalRequest24, PaymentPublic24, CHECKPOINT_ACCOUNT_24_BYTES,
    LANE_ACCOUNT_24_BYTES, MAGIC_REQUEST_24, ROOT_PAGE_24_ACCOUNT_BYTES, ROOT_PAGE_24_CAPACITY,
    ROOT_PAGE_24_CAPACITY_LOG2, ROOT_PAGE_24_DIGEST_VER, ROOT_PAGE_24_HEADER_BYTES,
    ROOT_PAGE_24_MAGIC, ROOT_PAGE_24_VERSION, TERMINAL_REQUEST_24_BYTES,
};
use aspis_statement::pool_v1::{
    POOL_V1_DELIVERY_CARRIER_KIND_OFFSET, POOL_V1_DELIVERY_CARRIER_MAGIC,
    POOL_V1_DELIVERY_DIGEST_DOMAIN, POOL_V2_DELIVERY_CARRIER_SCHEME_OFFSET,
    POOL_V2_DELIVERY_CARRIER_VERSION, POOL_V2_DELIVERY_RANGE_START,
};
use aspis_statement::poseidon24::{
    decode_digest24_canonical, encode_digest24_canonical, Digest24, POSEIDON24_DIGEST_BYTES,
};
use base64::{engine::general_purpose::STANDARD, Engine};
use serde_json::Value;
use sha2::{Digest as _, Sha256};
use solana_program::pubkey::Pubkey;

pub const ASC8_V2_SCHEME_W24_XWING: u8 = 0x03;
pub const ASC8_V2_RECIPIENT_ENV_BYTES: usize = 1_248;
pub const ASC8_V2_CHANGE_ENV_BYTES: usize = 152;
pub const ASC8_V2_TRANSFER_CARRIER_BYTES: usize =
    POOL_V2_DELIVERY_RANGE_START + ASC8_V2_RECIPIENT_ENV_BYTES + ASC8_V2_CHANGE_ENV_BYTES; // 1,608
pub const ASC8_V2_WITHDRAWAL_CARRIER_BYTES: usize =
    POOL_V2_DELIVERY_RANGE_START + ASC8_V2_CHANGE_ENV_BYTES; // 360

pub const MAX_BASE58_IX_BYTES: usize = 2_800;

/// Strict base58 decoder bounded by `max_out_bytes`.
pub fn decode_base58_bounded(input: &str, max_out_bytes: usize) -> Result<Vec<u8>, IndexerError> {
    if input.is_empty() {
        return Ok(Vec::new());
    }
    if input.len() > max_out_bytes.saturating_mul(2).saturating_add(8) {
        return Err(IndexerError::InvalidBase58("input exceeds bound".into()));
    }
    let alphabet = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let mut digits = Vec::<u8>::with_capacity(max_out_bytes);
    for b in input.bytes() {
        let mut carry = alphabet
            .iter()
            .position(|&x| x == b)
            .ok_or_else(|| IndexerError::InvalidBase58("non-base58 character".into()))?
            as u32;
        for d in &mut digits {
            carry += u32::from(*d) * 58;
            *d = (carry & 0xff) as u8;
            carry >>= 8;
        }
        while carry > 0 {
            if digits.len() >= max_out_bytes {
                return Err(IndexerError::InvalidBase58("decoded exceeds bound".into()));
            }
            digits.push((carry & 0xff) as u8);
            carry >>= 8;
        }
    }
    let leading_zeros = input.bytes().take_while(|&b| b == b'1').count();
    let total = leading_zeros
        .checked_add(digits.len())
        .ok_or_else(|| IndexerError::InvalidBase58("length overflow".into()))?;
    if total > max_out_bytes {
        return Err(IndexerError::InvalidBase58("decoded exceeds bound".into()));
    }
    let mut out = vec![0u8; leading_zeros];
    out.extend(digits.into_iter().rev());
    Ok(out)
}

pub fn decode_base64_exact(input: &str) -> Result<Vec<u8>, IndexerError> {
    STANDARD
        .decode(input)
        .map_err(|e| IndexerError::InvalidBase64(e.to_string()))
}

/// Decoded top-level instruction extracted from a finalized transaction.
#[derive(Clone, Debug)]
pub enum DecodedPoolIxV2 {
    Init {
        raw_hex: String,
    },
    Deposit {
        lane_id: u8,
        expected_leaf_index: u64,
        owner_key: Digest24,
        amount: u32,
        encrypted_payload: Vec<u8>,
        lane_account: String,
        raw_hex: String,
    },
    Checkpoint {
        checkpoint_account: Option<String>,
        raw_hex: String,
    },
    TerminalSpend {
        req: PairForestTerminalRequest24,
        output_lane: u8,
        is_withdrawal: bool,
        carrier_record: Option<IndexedCarrierRecordV2>,
        raw_hex: String,
    },
}

/// Validate `ASC8` v2 delivery carrier framing and `delivery_digest` binding.
pub fn validate_asc8_carrier_v2(
    raw: &[u8],
    is_withdrawal: bool,
    expected_delivery_digest: &[u8; 32],
) -> Result<(), String> {
    let expected_len = if is_withdrawal {
        ASC8_V2_WITHDRAWAL_CARRIER_BYTES
    } else {
        ASC8_V2_TRANSFER_CARRIER_BYTES
    };
    if raw.len() != expected_len {
        return Err(format!("carrier length {} != {}", raw.len(), expected_len));
    }
    if &raw[0..4] != POOL_V1_DELIVERY_CARRIER_MAGIC {
        return Err("carrier magic mismatch".into());
    }
    if raw[4] != POOL_V2_DELIVERY_CARRIER_VERSION {
        return Err(format!("carrier version {}", raw[4]));
    }
    let expected_kind = if is_withdrawal { 2u8 } else { 1u8 };
    if raw[POOL_V1_DELIVERY_CARRIER_KIND_OFFSET] != expected_kind {
        return Err("carrier kind mismatch".into());
    }
    if raw[POOL_V2_DELIVERY_CARRIER_SCHEME_OFFSET] != ASC8_V2_SCHEME_W24_XWING {
        return Err("carrier scheme mismatch".into());
    }
    let mut h = Sha256::new();
    h.update(POOL_V1_DELIVERY_DIGEST_DOMAIN);
    h.update(&raw[POOL_V2_DELIVERY_RANGE_START..]);
    let digest: [u8; 32] = h.finalize().into();
    if &digest != expected_delivery_digest {
        return Err("delivery_digest mismatch".into());
    }
    Ok(())
}

/// Extract ordered account keys from a JSON transaction (static + loaded writable + loaded readonly).
pub fn resolve_tx_account_keys(tx: &Value) -> Result<Vec<String>, IndexerError> {
    let version = &tx["version"];
    match version {
        Value::Null => {} // legacy
        Value::String(s) if s == "legacy" => {}
        Value::Number(n) if n.as_u64() == Some(0) || n.as_u64() == Some(1) => {}
        other => return Err(IndexerError::UnsupportedTxVersion(other.to_string())),
    }
    let msg = &tx["transaction"]["message"];
    let static_keys = msg["accountKeys"]
        .as_array()
        .ok_or_else(|| IndexerError::InvalidInstruction("missing accountKeys".into()))?;
    let mut keys = Vec::with_capacity(static_keys.len());
    for k in static_keys {
        if let Some(s) = k.as_str() {
            keys.push(s.to_owned());
        } else if let Some(s) = k.get("pubkey").and_then(Value::as_str) {
            keys.push(s.to_owned());
        } else {
            return Err(IndexerError::InvalidInstruction("non-string accountKey".into()));
        }
    }
    for group in ["writable", "readonly"] {
        if let Some(arr) = tx["meta"]["loadedAddresses"][group].as_array() {
            for k in arr {
                let s = k.as_str().ok_or_else(|| {
                    IndexerError::InvalidInstruction("non-string loadedAddress".into())
                })?;
                keys.push(s.to_owned());
            }
        }
    }
    Ok(keys)
}

/// Decode all top-level Pool instructions from one finalized RPC transaction.
///
/// Rejects non-finalized commitments and missing metadata. Failed transactions
/// (`meta.err != null`) return an empty instruction list so they never mutate
/// Pool state.
pub fn decode_finalized_pool_tx(
    tx: &Value,
    commitment: RpcCommitmentV2,
    pool: &Pubkey,
    master: &Pubkey,
    domain: &[u8; 32],
    next_leaf_hint: &[u64; 8],
) -> Result<(String, u64, Vec<DecodedPoolIxV2>), IndexerError> {
    commitment.require_finalized()?;
    if tx.is_null() || tx["meta"].is_null() {
        return Err(IndexerError::MissingMeta("null tx or meta".into()));
    }
    let sig = tx["transaction"]["signatures"][0]
        .as_str()
        .ok_or_else(|| IndexerError::InvalidInstruction("missing signature".into()))?
        .to_owned();
    let slot = tx["slot"]
        .as_u64()
        .ok_or_else(|| IndexerError::InvalidInstruction("missing slot".into()))?;
    if !tx["meta"]["err"].is_null() {
        return Ok((sig, slot, Vec::new()));
    }
    let keys = resolve_tx_account_keys(tx)?;
    let pool_s = pool.to_string();
    let master_s = master.to_string();
    let ixs = tx["transaction"]["message"]["instructions"]
        .as_array()
        .ok_or_else(|| IndexerError::InvalidInstruction("missing instructions".into()))?;

    let mut out = Vec::new();
    let mut local_counts = *next_leaf_hint;

    for (pos, ix) in ixs.iter().enumerate() {
        let prog_idx = ix["programIdIndex"]
            .as_u64()
            .ok_or_else(|| IndexerError::InvalidInstruction("missing programIdIndex".into()))?
            as usize;
        if keys.get(prog_idx).map(String::as_str) != Some(pool_s.as_str()) {
            continue;
        }
        let data_b58 = ix["data"]
            .as_str()
            .ok_or_else(|| IndexerError::InvalidInstruction("missing instruction data".into()))?;
        let data = decode_base58_bounded(data_b58, MAX_BASE58_IX_BYTES)?;
        let acct_indices = ix["accounts"]
            .as_array()
            .ok_or_else(|| IndexerError::InvalidInstruction("missing accounts".into()))?;
        let account_at = |i: usize| -> Result<String, IndexerError> {
            let idx = acct_indices
                .get(i)
                .and_then(Value::as_u64)
                .ok_or_else(|| IndexerError::InvalidInstruction("missing account index".into()))?
                as usize;
            keys.get(idx)
                .cloned()
                .ok_or_else(|| IndexerError::InvalidInstruction("account index out of bounds".into()))
        };
        if acct_indices.is_empty() || account_at(0)? != master_s {
            continue;
        }

        if data.starts_with(&POOL_V24_INITIALIZE_MAGIC) {
            out.push(DecodedPoolIxV2::Init {
                raw_hex: hex_encode(&data),
            });
        } else if data.starts_with(&POOL_V24_DEPOSIT_MAGIC) {
            let dep = decode_pair_forest_deposit_w24_instruction(&data)
                .map_err(|e| IndexerError::InvalidInstruction(format!("AS2D decode: {e:?}")))?;
            let expected_lane = pool_v1_pair_forest_lane_address(pool, master, dep.lane_id)
                .map_err(|_| IndexerError::InvalidAccount("lane PDA".into()))?
                .0;
            let lane_account = account_at(1)?;
            if lane_account != expected_lane.to_string() {
                return Err(IndexerError::LaneMismatch {
                    expected: dep.lane_id,
                    got: 255,
                });
            }
            let payload_end =
                POOL_V24_DEPOSIT_HEADER_BYTES + usize::from(dep.encrypted_note_payload_len);
            let encrypted_payload = data[POOL_V24_DEPOSIT_HEADER_BYTES..payload_end].to_vec();
            local_counts[usize::from(dep.lane_id)] += 1;
            out.push(DecodedPoolIxV2::Deposit {
                lane_id: dep.lane_id,
                expected_leaf_index: dep.expected_leaf_index,
                owner_key: dep.owner_key,
                amount: dep.amount,
                encrypted_payload,
                lane_account,
                raw_hex: hex_encode(&data),
            });
        } else if data.starts_with(&POOL_V24_CHECKPOINT_MAGIC) {
            // Checkpoint account is at index 1 in AS2C (after master at index 0).
            let checkpoint_account = if acct_indices.len() > 1 {
                Some(account_at(1)?)
            } else {
                None
            };
            out.push(DecodedPoolIxV2::Checkpoint {
                checkpoint_account,
                raw_hex: hex_encode(&data),
            });
        } else if data.len() == TERMINAL_REQUEST_24_BYTES + W24_BUMP_HINTS_BYTES
            && data.starts_with(MAGIC_REQUEST_24)
        {
            let req = PairForestTerminalRequest24::decode(&data[..TERMINAL_REQUEST_24_BYTES])
                .map_err(|_| IndexerError::InvalidInstruction("ASQ2 decode".into()))?;
            if req.pool != pool.to_bytes() {
                return Err(IndexerError::PoolMismatch);
            }
            let (p_master, p_domain, is_withdrawal, delivery_digest) = match req.payment {
                PaymentPublic24::PrivateTransfer(t) => (
                    t.pool,
                    t.deployment_domain,
                    false,
                    t.delivery_digest,
                ),
                PaymentPublic24::Withdrawal(w) => (
                    w.pool,
                    w.deployment_domain,
                    true,
                    w.delivery_digest,
                ),
            };
            if p_master != master.to_bytes() {
                return Err(IndexerError::MasterMismatch);
            }
            if &p_domain != domain {
                return Err(IndexerError::DomainMismatch);
            }
            let derived_lane = pair_forest_output_lane_24(&req.payment.nullifier())
                .map_err(|_| IndexerError::NonCanonicalDigest)?;
            if derived_lane != req.output_lane {
                return Err(IndexerError::LaneMismatch {
                    expected: derived_lane,
                    got: req.output_lane,
                });
            }
            let leaf_index = local_counts[usize::from(derived_lane)];
            local_counts[usize::from(derived_lane)] += 1;

            let carrier_record = pos.checked_sub(1).and_then(|prev_idx| {
                let prev = ixs.get(prev_idx)?;
                let cp = prev["programIdIndex"].as_u64()? as usize;
                if keys.get(cp).map(String::as_str) != Some(NOOP_PROGRAM_ID) {
                    return None;
                }
                let raw = decode_base58_bounded(prev["data"].as_str()?, MAX_BASE58_IX_BYTES).ok()?;
                if !raw.starts_with(&POOL_V1_DELIVERY_CARRIER_MAGIC) {
                    return None;
                }
                let skipped_reason = validate_asc8_carrier_v2(&raw, is_withdrawal, &delivery_digest).err();
                Some(IndexedCarrierRecordV2 {
                    signature: sig.clone(),
                    slot,
                    lane_id: derived_lane,
                    leaf_index,
                    note_index: leaf_index * 2,
                    is_withdrawal,
                    delivery_digest_hex: hex_encode(&delivery_digest),
                    carrier_len: raw.len(),
                    skipped_reason,
                })
            });

            out.push(DecodedPoolIxV2::TerminalSpend {
                req,
                output_lane: derived_lane,
                is_withdrawal,
                carrier_record,
                raw_hex: hex_encode(&data),
            });
        }
    }

    Ok((sig, slot, out))
}

/// Authenticate and decode one `ASPF24L1` v3 lane account (`928` bytes).
pub fn decode_authenticated_lane_v2(
    pubkey: &Pubkey,
    owner: &Pubkey,
    raw: &[u8],
    pool: &Pubkey,
    master: &Pubkey,
) -> Result<PairForestLaneState24, IndexerError> {
    if owner != pool {
        return Err(IndexerError::PoolMismatch);
    }
    if raw.len() != LANE_ACCOUNT_24_BYTES {
        return Err(IndexerError::InvalidAccount("lane length".into()));
    }
    let lane = PairForestLaneState24::decode(raw)
        .map_err(|_| IndexerError::InvalidAccount("lane decode".into()))?;
    if lane.master != master.to_bytes() {
        return Err(IndexerError::MasterMismatch);
    }
    let (expected, expected_bump) = pool_v1_pair_forest_lane_address(pool, master, lane.lane_id)
        .map_err(|_| IndexerError::InvalidAccount("lane PDA".into()))?;
    if *pubkey != expected || lane.bump != expected_bump {
        return Err(IndexerError::InvalidAccount("lane PDA or bump mismatch".into()));
    }
    Ok(lane)
}

/// Authenticate and decode one `ASPF24C3` checkpoint account (`200` bytes).
pub fn decode_authenticated_checkpoint_v2(
    pubkey: &Pubkey,
    owner: &Pubkey,
    raw: &[u8],
    pool: &Pubkey,
    master: &Pubkey,
    domain: &[u8; 32],
    slot: u64,
    signature: String,
) -> Result<(PairForestCheckpoint24, IndexedCheckpointV2), IndexerError> {
    if owner != pool {
        return Err(IndexerError::PoolMismatch);
    }
    if raw.len() != CHECKPOINT_ACCOUNT_24_BYTES {
        return Err(IndexerError::InvalidAccount("checkpoint length".into()));
    }
    let ckpt = PairForestCheckpoint24::decode(raw)
        .map_err(|_| IndexerError::InvalidAccount("checkpoint decode".into()))?;
    if ckpt.master != master.to_bytes() {
        return Err(IndexerError::MasterMismatch);
    }
    if &ckpt.deployment_domain != domain {
        return Err(IndexerError::DomainMismatch);
    }
    let (expected, expected_bump) =
        pool_v1_pair_forest_checkpoint_address(pool, master, ckpt.sequence);
    if *pubkey != expected || ckpt.bump != expected_bump {
        return Err(IndexerError::InvalidAccount("checkpoint PDA or bump mismatch".into()));
    }
    let indexed = IndexedCheckpointV2 {
        sequence: ckpt.sequence,
        global_root_hex: hex_encode(&encode_digest24_canonical(&ckpt.global_root)),
        lane_sequences: ckpt.lane_sequences,
        bump: ckpt.bump,
        slot,
        signature,
    };
    Ok((ckpt, indexed))
}

/// Authenticate and decode one `ASNF24V1` deterministic B1 nullifier marker (`48` bytes).
pub fn decode_authenticated_marker_v2(
    pubkey: &Pubkey,
    owner: &Pubkey,
    raw: &[u8],
    pool: &Pubkey,
    master: &Pubkey,
    slot: u64,
) -> Result<([u8; POSEIDON24_DIGEST_BYTES], IndexedNullifierMarkerV2), IndexerError> {
    if owner != pool {
        return Err(IndexerError::PoolMismatch);
    }
    if raw.len() != NULLIFIER_MARKER_24_BYTES || &raw[0..8] != NULLIFIER_MARKER_24_MAGIC {
        return Err(IndexerError::InvalidAccount("marker magic or length".into()));
    }
    let nf_bytes: [u8; POSEIDON24_DIGEST_BYTES] = raw[8..48]
        .try_into()
        .map_err(|_| IndexerError::InvalidAccount("marker slice".into()))?;
    decode_digest24_canonical(&nf_bytes).map_err(|_| IndexerError::NonCanonicalDigest)?;
    let (expected, _) = pool_v1_pair_forest_nullifier_marker_24_address(pool, master, &nf_bytes)
        .map_err(|_| IndexerError::MarkerAddressMismatch)?;
    if *pubkey != expected {
        return Err(IndexerError::MarkerAddressMismatch);
    }
    let rec = IndexedNullifierMarkerV2 {
        nullifier_hex: hex_encode(&nf_bytes),
        marker_address: pubkey.to_string(),
        slot,
    };
    Ok((nf_bytes, rec))
}

/// Authenticate and decode one `ASP2` width-24 per-lane root-history page account (`5,184` bytes).
pub fn decode_authenticated_root_page_v2(
    pubkey: &Pubkey,
    owner: &Pubkey,
    raw: &[u8],
    pool: &Pubkey,
    master: &Pubkey,
) -> Result<IndexedRootPageV2, IndexerError> {
    if owner != pool {
        return Err(IndexerError::PoolMismatch);
    }
    if raw.len() != ROOT_PAGE_24_ACCOUNT_BYTES {
        return Err(IndexerError::InvalidAccount("root page length".into()));
    }
    if raw[0..4] != ROOT_PAGE_24_MAGIC
        || raw[4] != ROOT_PAGE_24_VERSION
        || raw[5] != ROOT_PAGE_24_CAPACITY_LOG2
        || raw[6] != ROOT_PAGE_24_DIGEST_VER
        || raw[7] != 0
    {
        return Err(IndexerError::InvalidAccount("root page header".into()));
    }
    let page_lane_bytes: [u8; 32] = raw[8..40].try_into().unwrap();
    let mut matched_lane: Option<(u8, Pubkey)> = None;
    for l in 0..8u8 {
        if let Ok((lane_pk, _)) = pool_v1_pair_forest_lane_address(pool, master, l) {
            if lane_pk.to_bytes() == page_lane_bytes {
                matched_lane = Some((l, lane_pk));
                break;
            }
        }
    }
    let (lane_id, lane_pk) = matched_lane.ok_or(IndexerError::MasterMismatch)?;
    let page_number = u64::from_le_bytes(raw[40..48].try_into().unwrap());
    let first_sequence = u64::from_le_bytes(raw[48..56].try_into().unwrap());
    let filled = u64::from_le_bytes(raw[56..64].try_into().unwrap());
    if filled > ROOT_PAGE_24_CAPACITY as u64 {
        return Err(IndexerError::InvalidAccount("root page filled overflow".into()));
    }
    let expected_first = page_number
        .checked_mul(ROOT_PAGE_24_CAPACITY as u64)
        .ok_or_else(|| IndexerError::InvalidAccount("root page overflow".into()))?;
    if first_sequence != expected_first {
        return Err(IndexerError::InvalidAccount("root page first_sequence mismatch".into()));
    }
    let (expected_pda, _) = pool_v1_root_page_address(pool, &lane_pk, page_number);
    if *pubkey != expected_pda {
        return Err(IndexerError::InvalidAccount("root page PDA mismatch".into()));
    }
    let mut roots_hex = Vec::with_capacity(filled as usize);
    for i in 0..filled as usize {
        let off = ROOT_PAGE_24_HEADER_BYTES + i * POSEIDON24_DIGEST_BYTES;
        let slice: [u8; POSEIDON24_DIGEST_BYTES] = raw[off..off + POSEIDON24_DIGEST_BYTES]
            .try_into()
            .unwrap();
        decode_digest24_canonical(&slice).map_err(|_| IndexerError::NonCanonicalDigest)?;
        roots_hex.push(hex_encode(&slice));
    }
    Ok(IndexedRootPageV2 {
        lane_id,
        page_number,
        first_sequence,
        filled,
        roots_hex,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn base58_bounded_rejects_overflow_and_invalid_chars() {
        assert_eq!(decode_base58_bounded("111", 8).unwrap(), vec![0, 0, 0]);
        assert!(matches!(
            decode_base58_bounded("0OIl", 8),
            Err(IndexerError::InvalidBase58(_))
        ));
        assert!(matches!(
            decode_base58_bounded("222222222222", 2),
            Err(IndexerError::InvalidBase58(_))
        ));
    }

    #[test]
    fn asc8_carrier_validation_checks_header_and_digest() {
        let mut raw = vec![0u8; ASC8_V2_WITHDRAWAL_CARRIER_BYTES];
        raw[0..4].copy_from_slice(&POOL_V1_DELIVERY_CARRIER_MAGIC);
        raw[4] = POOL_V2_DELIVERY_CARRIER_VERSION;
        raw[POOL_V1_DELIVERY_CARRIER_KIND_OFFSET] = 2;
        raw[POOL_V2_DELIVERY_CARRIER_SCHEME_OFFSET] = ASC8_V2_SCHEME_W24_XWING;
        for (i, b) in raw[POOL_V2_DELIVERY_RANGE_START..].iter_mut().enumerate() {
            *b = (i as u8).wrapping_mul(3);
        }
        let mut h = Sha256::new();
        h.update(POOL_V1_DELIVERY_DIGEST_DOMAIN);
        h.update(&raw[POOL_V2_DELIVERY_RANGE_START..]);
        let digest: [u8; 32] = h.finalize().into();
        assert!(validate_asc8_carrier_v2(&raw, true, &digest).is_ok());
        assert!(validate_asc8_carrier_v2(&raw, false, &digest).is_err());
        let mut bad_digest = digest;
        bad_digest[0] ^= 1;
        assert!(validate_asc8_carrier_v2(&raw, true, &bad_digest).is_err());
        raw[POOL_V2_DELIVERY_CARRIER_SCHEME_OFFSET] = 0x02;
        assert!(validate_asc8_carrier_v2(&raw, true, &digest).is_err());
    }
}
