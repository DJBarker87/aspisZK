//! On-chain deposit limits (`ASDL` / `AS2L`) detection, pre-check, and instruction builder
//! for Aspis V2 width-24 pools (compatible with both V2-PIN-9 Pools without limits and
//! V2-PIN-10-POOL Pools with per-pool deposit limits).
//!
//! Automatic mode (`DepositLimitsMode::Auto`) inspects the deployed Pool on chain without
//! sending trial-and-error transactions:
//! 1. If the limits PDA `["aspis-deposit-limits", master]` already exists, is owned by the
//!    Pool program, and holds a valid `ASDL` v1 image for `master`, limits are enabled.
//! 2. Otherwise the client inspects the Pool program's `ProgramData` account (or the program
//!    account directly for non-upgradeable test loaders). It reads the 45-byte `ProgramData`
//!    header first to obtain `deploy_slot` and checks the process cache keyed by
//!    `(pool_program_id, deploy_slot)`. On a cache miss or after an in-place upgrade (which
//!    advances `deploy_slot`), it reads the ELF bytes, extracts the exact ELF64 image length
//!    so trailing zero padding from `solana program extend` does not perturb the hash,
//!    compares SHA-256 against the pinned V2-PIN-9 and V2-PIN-10-POOL Pool ELFs, and falls
//!    back to checking whether the ELF embeds the `"aspis-deposit-limits"` PDA seed for any
//!    other Pool build.

use sha2::{Digest, Sha256};
use solana_program::{
    instruction::{AccountMeta, Instruction},
    pubkey::Pubkey,
};
use std::collections::BTreeMap;
use std::sync::{Mutex, OnceLock};

pub const POOL_V24_SET_DEPOSIT_LIMITS_MAGIC: [u8; 4] = *b"AS2L";
pub const POOL_V24_SET_DEPOSIT_LIMITS_VERSION: u8 = 1;
pub const POOL_V24_SET_DEPOSIT_LIMITS_INSTRUCTION_BYTES: usize = 24;
pub const POOL_V24_SET_DEPOSIT_LIMITS_ACCOUNT_COUNT: usize = 5;

pub const POOL_V24_DEPOSIT_LIMITS_SEED: &[u8] = b"aspis-deposit-limits";
pub const POOL_V24_DEPOSIT_LIMITS_MAGIC: [u8; 4] = *b"ASDL";
pub const POOL_V24_DEPOSIT_LIMITS_VERSION: u8 = 1;
pub const POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES: usize = 64;

/// `UpgradeableLoaderState::ProgramData` metadata: u32 tag 3, u64 deploy slot, Option<Pubkey>.
pub const PROGRAMDATA_METADATA_BYTES: usize = 45;
pub const PROGRAMDATA_OPTION_OFFSET: usize = 12;

/// Solana BPFLoaderUpgradeable program ID (`BPFLoaderUpgradeab1e11111111111111111111111`).
pub const BPF_LOADER_UPGRADEABLE_ID: Pubkey =
    solana_program::pubkey!("BPFLoaderUpgradeab1e11111111111111111111111");

/// Pinned V2-PIN-7 / V2-PIN-8 / V2-PIN-9 Pool ELF SHA-256 (313,712 B, no deposit-limits account).
pub const PIN9_POOL_ELF_SHA256: &str =
    "6e7e3627667acc831ab71718c669706d6221e4ab213eb3981ab302bc28ac2c1a";

/// Pinned V2-PIN-10-POOL Pool ELF SHA-256 (326,968 B, requires trailing deposit-limits PDA on AS2D).
pub const PIN10_POOL_ELF_SHA256: &str =
    "632b264221ac2e3235c9109afdd647f6ee40faff412e9a66b6c89fd4805e7d66";

/// Custom error codes returned by the POOLCAP Pool program (`0x4153_2040..=0x4153_2045`).
pub const POOL_V24_ERR_DEPOSITS_PAUSED: u32 = 0x4153_2040;
pub const POOL_V24_ERR_DEPOSIT_ABOVE_LIMIT: u32 = 0x4153_2041;
pub const POOL_V24_ERR_POOL_TOTAL_ABOVE_LIMIT: u32 = 0x4153_2042;
pub const POOL_V24_ERR_INVALID_DEPOSIT_LIMITS_ACCOUNT: u32 = 0x4153_2043;
pub const POOL_V24_ERR_INVALID_LIMITS_AUTHORITY: u32 = 0x4153_2044;
pub const POOL_V24_ERR_LIMITS_AUTHORITY_REVOKED: u32 = 0x4153_2045;

/// Policy for whether deposits append the per-pool limits PDA and pre-check limits.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum DepositLimitsMode {
    /// Detect automatically from on-chain state (limits account and Pool ProgramData).
    #[default]
    Auto,
    /// Always append the limits PDA and enforce local pre-checks.
    Enabled,
    /// Never append the limits PDA (PIN-9 Pool account list).
    Disabled,
}

impl DepositLimitsMode {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s.trim().to_ascii_lowercase().as_str() {
            "" | "auto" => Ok(Self::Auto),
            "on" | "enabled" | "true" | "1" => Ok(Self::Enabled),
            "off" | "disabled" | "false" | "0" => Ok(Self::Disabled),
            other => Err(format!(
                "invalid deposit-limits mode {other:?}: expected auto, on, or off"
            )),
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::Enabled => "on",
            Self::Disabled => "off",
        }
    }
}

/// Decoded contents of an on-chain 64-byte `ASDL` v1 deposit-limits account.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DepositLimitsAccount {
    pub bump: u8,
    pub paused: bool,
    pub master: [u8; 32],
    pub max_deposit: u64,
    pub max_total: u64,
}

/// Result of inspecting the deployed Pool build on chain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PoolDepositLimitsDetection {
    pub supports_limits: bool,
    pub source: &'static str,
    pub deploy_slot: Option<u64>,
    pub elf_sha256: Option<String>,
    pub upgrade_authority: Option<Pubkey>,
}

/// Account metadata tuple returned by a caller-supplied RPC lookup.
#[derive(Clone, Debug)]
pub struct RpcAccountRaw {
    pub owner: Pubkey,
    pub data: Vec<u8>,
    pub lamports: u64,
}

/// Derive the per-pool deposit-limits PDA `["aspis-deposit-limits", master]`.
pub fn pool_v24_deposit_limits_address(program_id: &Pubkey, master: &Pubkey) -> (Pubkey, u8) {
    Pubkey::find_program_address(&[POOL_V24_DEPOSIT_LIMITS_SEED, master.as_ref()], program_id)
}

/// Derive the upgradeable loader's `ProgramData` PDA for `program_id`.
pub fn pool_v24_programdata_address(program_id: &Pubkey) -> Pubkey {
    Pubkey::find_program_address(&[program_id.as_ref()], &BPF_LOADER_UPGRADEABLE_ID).0
}

/// Encode an `ASDL` v1 deposit-limits account image (64 bytes).
pub fn encode_deposit_limits_account_v1(
    bump: u8,
    paused: bool,
    master: &[u8; 32],
    max_deposit: u64,
    max_total: u64,
) -> [u8; POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES] {
    let mut out = [0u8; POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES];
    out[0..4].copy_from_slice(&POOL_V24_DEPOSIT_LIMITS_MAGIC);
    out[4] = POOL_V24_DEPOSIT_LIMITS_VERSION;
    out[5] = bump;
    out[6] = u8::from(paused);
    out[8..40].copy_from_slice(master);
    out[40..48].copy_from_slice(&max_deposit.to_le_bytes());
    out[48..56].copy_from_slice(&max_total.to_le_bytes());
    out
}

/// Decode a 64-byte `ASDL` v1 deposit-limits account image.
pub fn decode_deposit_limits_account_v1(data: &[u8]) -> Result<DepositLimitsAccount, String> {
    if data.len() != POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES
        || data[0..4] != POOL_V24_DEPOSIT_LIMITS_MAGIC[..]
        || data[4] != POOL_V24_DEPOSIT_LIMITS_VERSION
        || data[7] != 0
        || data[56..64] != [0u8; 8][..]
    {
        return Err("invalid ASDL deposit-limits account image".into());
    }
    let paused = match data[6] {
        0 => false,
        1 => true,
        _ => return Err("invalid ASDL paused flag".into()),
    };
    let mut master = [0u8; 32];
    master.copy_from_slice(&data[8..40]);
    let max_deposit = u64::from_le_bytes(data[40..48].try_into().unwrap());
    let max_total = u64::from_le_bytes(data[48..56].try_into().unwrap());
    Ok(DepositLimitsAccount {
        bump: data[5],
        paused,
        master,
        max_deposit,
        max_total,
    })
}

/// Encode a 24-byte `AS2L` set-deposit-limits instruction payload.
pub fn encode_set_deposit_limits_instruction_v1(
    paused: bool,
    max_deposit: u64,
    max_total: u64,
) -> [u8; POOL_V24_SET_DEPOSIT_LIMITS_INSTRUCTION_BYTES] {
    let mut out = [0u8; POOL_V24_SET_DEPOSIT_LIMITS_INSTRUCTION_BYTES];
    out[0..4].copy_from_slice(&POOL_V24_SET_DEPOSIT_LIMITS_MAGIC);
    out[4] = POOL_V24_SET_DEPOSIT_LIMITS_VERSION;
    out[5] = u8::from(paused);
    out[8..16].copy_from_slice(&max_deposit.to_le_bytes());
    out[16..24].copy_from_slice(&max_total.to_le_bytes());
    out
}

/// Decode a 24-byte `AS2L` set-deposit-limits instruction payload.
pub fn decode_set_deposit_limits_instruction_v1(bytes: &[u8]) -> Result<(bool, u64, u64), String> {
    if bytes.len() != POOL_V24_SET_DEPOSIT_LIMITS_INSTRUCTION_BYTES
        || bytes[0..4] != POOL_V24_SET_DEPOSIT_LIMITS_MAGIC[..]
        || bytes[4] != POOL_V24_SET_DEPOSIT_LIMITS_VERSION
        || bytes[6] != 0
        || bytes[7] != 0
    {
        return Err("invalid AS2L instruction data".into());
    }
    let paused = match bytes[5] {
        0 => false,
        1 => true,
        _ => return Err("invalid AS2L paused flag".into()),
    };
    let max_deposit = u64::from_le_bytes(bytes[8..16].try_into().unwrap());
    let max_total = u64::from_le_bytes(bytes[16..24].try_into().unwrap());
    Ok((paused, max_deposit, max_total))
}

/// Build the `AS2L` instruction with its exact 5-account layout:
/// `[master (ro), limits_pda (rw), authority (signer, rw), programdata (ro), system_program (ro)]`.
pub fn build_set_deposit_limits_instruction_v1(
    pool_program_id: Pubkey,
    master: Pubkey,
    authority: Pubkey,
    paused: bool,
    max_deposit: u64,
    max_total: u64,
) -> Instruction {
    let (limits_pda, _) = pool_v24_deposit_limits_address(&pool_program_id, &master);
    let programdata = pool_v24_programdata_address(&pool_program_id);
    Instruction {
        program_id: pool_program_id,
        accounts: vec![
            AccountMeta::new_readonly(master, false),
            AccountMeta::new(limits_pda, false),
            AccountMeta::new(authority, true),
            AccountMeta::new_readonly(programdata, false),
            AccountMeta::new_readonly(Pubkey::default(), false),
        ],
        data: encode_set_deposit_limits_instruction_v1(paused, max_deposit, max_total).to_vec(),
    }
}

/// Plain refusal reason for a deposit of `amount_base_units` when `vault_spendable_before` base
/// units are currently in the vault, matching `deposit_limits_refusal_v1` in POOLCAP.
/// Returns `None` when the limits allow the deposit.
pub fn deposit_limits_refusal_v1(
    limits_data: Option<&[u8]>,
    expected_master: &Pubkey,
    amount_base_units: u64,
    vault_spendable_before: u64,
) -> Option<String> {
    let data = match limits_data {
        None => return None,
        Some(d) if d.is_empty() => return None,
        Some(d) => d,
    };
    let decoded = match decode_deposit_limits_account_v1(data) {
        Ok(v) => v,
        Err(_) => {
            return Some(
                "the pool's deposit-limits account is malformed; the Pool will refuse the deposit"
                    .into(),
            )
        }
    };
    if decoded.master != expected_master.to_bytes() {
        return Some(
            "the pool's deposit-limits account does not match this pool master; the Pool will refuse the deposit"
                .into(),
        );
    }
    if decoded.paused {
        return Some("deposits to this pool are paused; withdrawals and transfers still work".into());
    }
    if decoded.max_deposit != 0 && amount_base_units > decoded.max_deposit {
        return Some(format!(
            "the amount ({amount_base_units} base units) is above this pool's maximum single deposit ({} base units)",
            decoded.max_deposit
        ));
    }
    let total_after = vault_spendable_before.saturating_add(amount_base_units);
    if decoded.max_total != 0 && total_after > decoded.max_total {
        return Some(format!(
            "this deposit would take the pool total ({total_after} base units) above its cap ({} base units)",
            decoded.max_total
        ));
    }
    None
}

/// Map a custom Pool deposit-limits error code in an RPC/simulation error string to a plain message.
pub fn map_pool_deposit_limits_error(err_text: &str) -> Option<&'static str> {
    let pairs: &[(u32, &str, &str)] = &[
        (
            POOL_V24_ERR_DEPOSITS_PAUSED,
            "41532040",
            "deposits to this pool are paused; withdrawals and transfers still work",
        ),
        (
            POOL_V24_ERR_DEPOSIT_ABOVE_LIMIT,
            "41532041",
            "the amount is above this pool's maximum single deposit",
        ),
        (
            POOL_V24_ERR_POOL_TOTAL_ABOVE_LIMIT,
            "41532042",
            "this deposit would take the pool above its total cap",
        ),
        (
            POOL_V24_ERR_INVALID_DEPOSIT_LIMITS_ACCOUNT,
            "41532043",
            "the pool rejected the deposit-limits account",
        ),
        (
            POOL_V24_ERR_INVALID_LIMITS_AUTHORITY,
            "41532044",
            "only the Pool program's current upgrade authority may change deposit limits",
        ),
        (
            POOL_V24_ERR_LIMITS_AUTHORITY_REVOKED,
            "41532045",
            "the Pool program is immutable (upgrade authority revoked); deposit limits are frozen",
        ),
    ];
    let lower = err_text.to_ascii_lowercase();
    for &(code, hex_code, msg) in pairs {
        let dec = code.to_string();
        if lower.contains(&dec) || lower.contains(hex_code) {
            return Some(msg);
        }
    }
    None
}

/// Parse the 45-byte `UpgradeableLoaderState::ProgramData` header into
/// `(last_deployed_slot, upgrade_authority)`.
pub fn parse_programdata_header(data: &[u8]) -> Result<(u64, Option<Pubkey>), String> {
    if data.len() < PROGRAMDATA_METADATA_BYTES || data[0..4] != [3u8, 0, 0, 0][..] {
        return Err("invalid ProgramData account header".into());
    }
    let slot = u64::from_le_bytes(data[4..12].try_into().unwrap());
    let auth = match data[PROGRAMDATA_OPTION_OFFSET] {
        0 => None,
        1 => {
            let mut key = [0u8; 32];
            key.copy_from_slice(&data[PROGRAMDATA_OPTION_OFFSET + 1..PROGRAMDATA_METADATA_BYTES]);
            Some(Pubkey::new_from_array(key))
        }
        other => return Err(format!("invalid ProgramData authority tag {other}")),
    };
    Ok((slot, auth))
}

/// Extract the exact ELF64 image slice from a possibly zero-padded `ProgramData` ELF buffer.
///
/// Solana's `solana program deploy` and `solana program extend` allocate `ProgramData` larger
/// than the ELF binary and zero-fill the tail. Reading `e_shoff + e_shentsize * e_shnum` and
/// the program headers recovers the exact `.so` byte slice so its SHA-256 matches the pinned ELF.
pub fn elf_exact_slice(data: &[u8]) -> &[u8] {
    if data.len() < 64 || &data[0..4] != b"\x7fELF" || data[4] != 2 || data[5] != 1 {
        return data;
    }
    let e_phoff = u64::from_le_bytes(data[32..40].try_into().unwrap()) as usize;
    let e_shoff = u64::from_le_bytes(data[40..48].try_into().unwrap()) as usize;
    let e_phentsize = u16::from_le_bytes(data[54..56].try_into().unwrap()) as usize;
    let e_phnum = u16::from_le_bytes(data[56..58].try_into().unwrap()) as usize;
    let e_shentsize = u16::from_le_bytes(data[58..60].try_into().unwrap()) as usize;
    let e_shnum = u16::from_le_bytes(data[60..62].try_into().unwrap()) as usize;

    let mut end = 64usize;
    if let Some(sh_end) = e_shentsize.checked_mul(e_shnum).and_then(|n| e_shoff.checked_add(n)) {
        if sh_end <= data.len() {
            end = end.max(sh_end);
        }
    }
    if let Some(ph_end) = e_phentsize.checked_mul(e_phnum).and_then(|n| e_phoff.checked_add(n)) {
        if ph_end <= data.len() {
            end = end.max(ph_end);
            for i in 0..e_phnum {
                let off = e_phoff + i * e_phentsize;
                if e_phentsize >= 40 && off + 40 <= data.len() {
                    let p_offset = u64::from_le_bytes(data[off + 8..off + 16].try_into().unwrap()) as usize;
                    let p_filesz = u64::from_le_bytes(data[off + 32..off + 40].try_into().unwrap()) as usize;
                    if let Some(seg_end) = p_offset.checked_add(p_filesz) {
                        if seg_end <= data.len() {
                            end = end.max(seg_end);
                        }
                    }
                }
            }
        }
    }
    if end > 64 && end <= data.len() {
        &data[..end]
    } else {
        data
    }
}

fn contains_subslice(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() || haystack.len() < needle.len() {
        return false;
    }
    haystack.windows(needle.len()).any(|w| w == needle)
}

fn hex_lower(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

/// Classify a deployed Pool ELF slice into `(supports_limits, elf_sha256, detection_source)`.
pub fn classify_pool_elf(elf_buf: &[u8]) -> Result<(bool, String, &'static str), String> {
    let exact = elf_exact_slice(elf_buf);
    if exact.len() < 64 || &exact[0..4] != b"\x7fELF" {
        return Err("deployed Pool account data does not contain a valid ELF image".into());
    }
    let sha = hex_lower(&Sha256::digest(exact));
    if sha == PIN9_POOL_ELF_SHA256 {
        return Ok((false, sha, "pinned_pin9_elf"));
    }
    if sha == PIN10_POOL_ELF_SHA256 {
        return Ok((true, sha, "pinned_pin10_pool_elf"));
    }
    let has_seed = contains_subslice(exact, POOL_V24_DEPOSIT_LIMITS_SEED);
    Ok((
        has_seed,
        sha,
        if has_seed {
            "elf_seed_marker"
        } else {
            "elf_without_seed_marker"
        },
    ))
}

#[derive(Clone, Debug)]
struct CachedPoolBuild {
    supports_limits: bool,
    elf_sha256: String,
    upgrade_authority: Option<Pubkey>,
}

fn pool_build_cache() -> &'static Mutex<BTreeMap<(Pubkey, u64), CachedPoolBuild>> {
    static CACHE: OnceLock<Mutex<BTreeMap<(Pubkey, u64), CachedPoolBuild>>> = OnceLock::new();
    CACHE.get_or_init(|| Mutex::new(BTreeMap::new()))
}

/// Clear the process-wide Pool ProgramData detection cache (used by tests).
pub fn clear_pool_detection_cache() {
    if let Ok(mut g) = pool_build_cache().lock() {
        g.clear();
    }
}

/// Inspect the deployed Pool on chain and return `(detection, limits_account_raw)`.
///
/// `get_account` takes `(pubkey, optional_data_slice)` where `Some((offset, length))` requests a
/// `dataSlice` if the RPC supports it (callers/RPCs that ignore `dataSlice` and return the full
/// account are handled seamlessly without a second request).
pub fn detect_pool_deposit_limits<F>(
    pool: &Pubkey,
    master: &Pubkey,
    mode: DepositLimitsMode,
    mut get_account: F,
) -> Result<(PoolDepositLimitsDetection, Option<RpcAccountRaw>), String>
where
    F: FnMut(&Pubkey, Option<(usize, usize)>) -> Result<Option<RpcAccountRaw>, String>,
{
    if mode == DepositLimitsMode::Disabled {
        return Ok((
            PoolDepositLimitsDetection {
                supports_limits: false,
                source: "config_override_off",
                deploy_slot: None,
                elf_sha256: None,
                upgrade_authority: None,
            },
            None,
        ));
    }

    let (limits_pda, _) = pool_v24_deposit_limits_address(pool, master);
    let limits_acct = get_account(&limits_pda, None)?;

    if mode == DepositLimitsMode::Enabled {
        return Ok((
            PoolDepositLimitsDetection {
                supports_limits: true,
                source: "config_override_on",
                deploy_slot: None,
                elf_sha256: None,
                upgrade_authority: None,
            },
            limits_acct,
        ));
    }

    // Auto mode step 1: if the limits PDA is already initialized as a valid ASDL v1 account owned
    // by this Pool for this master, the Pool definitely supports deposit limits.
    if let Some(ref la) = limits_acct {
        if la.owner == *pool {
            if let Ok(dec) = decode_deposit_limits_account_v1(&la.data) {
                if dec.master == master.to_bytes() {
                    return Ok((
                        PoolDepositLimitsDetection {
                            supports_limits: true,
                            source: "limits_account",
                            deploy_slot: None,
                            elf_sha256: None,
                            upgrade_authority: None,
                        },
                        limits_acct,
                    ));
                }
            }
        }
    }

    // Auto mode step 2: inspect ProgramData header (45 B slice when supported) to get deploy_slot,
    // check the (pool, deploy_slot) cache, and fetch the ELF only on cache miss or upgrade.
    let programdata_pda = pool_v24_programdata_address(pool);
    if let Some(pd_head) = get_account(&programdata_pda, Some((0, PROGRAMDATA_METADATA_BYTES)))? {
        if pd_head.owner == BPF_LOADER_UPGRADEABLE_ID && pd_head.data.len() >= PROGRAMDATA_METADATA_BYTES {
            let (deploy_slot, upgrade_authority) = parse_programdata_header(&pd_head.data)?;
            if let Ok(guard) = pool_build_cache().lock() {
                if let Some(hit) = guard.get(&(*pool, deploy_slot)) {
                    return Ok((
                        PoolDepositLimitsDetection {
                            supports_limits: hit.supports_limits,
                            source: "programdata_cache",
                            deploy_slot: Some(deploy_slot),
                            elf_sha256: Some(hit.elf_sha256.clone()),
                            upgrade_authority: hit.upgrade_authority,
                        },
                        limits_acct,
                    ));
                }
            }
            // If the RPC ignored dataSlice (e.g. LiteSVM) and already returned the ELF bytes, reuse them.
            let full_data = if pd_head.data.len() > PROGRAMDATA_METADATA_BYTES + 64 {
                pd_head.data
            } else {
                let full = get_account(&programdata_pda, None)?
                    .ok_or_else(|| "Pool ProgramData account disappeared during read".to_string())?;
                if full.owner != BPF_LOADER_UPGRADEABLE_ID || full.data.len() <= PROGRAMDATA_METADATA_BYTES {
                    return Err("Pool ProgramData account is invalid".into());
                }
                full.data
            };
            let (supports_limits, elf_sha256, source) =
                classify_pool_elf(&full_data[PROGRAMDATA_METADATA_BYTES..])?;
            if let Ok(mut guard) = pool_build_cache().lock() {
                guard.insert(
                    (*pool, deploy_slot),
                    CachedPoolBuild {
                        supports_limits,
                        elf_sha256: elf_sha256.clone(),
                        upgrade_authority,
                    },
                );
            }
            return Ok((
                PoolDepositLimitsDetection {
                    supports_limits,
                    source,
                    deploy_slot: Some(deploy_slot),
                    elf_sha256: Some(elf_sha256),
                    upgrade_authority,
                },
                limits_acct,
            ));
        }
    }

    // Fallback for non-upgradeable BPFLoader2 test programs where the ELF lives directly in `pool`.
    if let Some(prog_acct) = get_account(pool, None)? {
        if prog_acct.data.len() >= 64 && &prog_acct.data[0..4] == b"\x7fELF" {
            let (supports_limits, elf_sha256, source) = classify_pool_elf(&prog_acct.data)?;
            return Ok((
                PoolDepositLimitsDetection {
                    supports_limits,
                    source,
                    deploy_slot: None,
                    elf_sha256: Some(elf_sha256),
                    upgrade_authority: None,
                },
                limits_acct,
            ));
        }
    }

    Err(format!(
        "cannot identify deployed Pool build at {pool} (ProgramData {programdata_pda} unavailable); pass an explicit deposit-limits override (on/off)"
    ))
}

/// Validate the owner/data of an optional limits account and run [`deposit_limits_refusal_v1`].
///
/// Only queries `read_vault_spendable` when the limits account is initialized (owned by `pool`
/// with non-empty data), saving an RPC call on unrestricted pools.
pub fn check_deposit_limits_before_send<V>(
    pool: &Pubkey,
    master: &Pubkey,
    limits_acct: Option<&RpcAccountRaw>,
    amount_base_units: u64,
    mut read_vault_spendable: V,
) -> Result<(), String>
where
    V: FnMut() -> Result<u64, String>,
{
    let system_id = Pubkey::default();
    let limits_data: Option<&[u8]> = match limits_acct {
        None => None,
        Some(a) if a.owner == system_id => {
            if !a.data.is_empty() {
                return Err(
                    "deposit-limits account is System-owned with non-empty data; the Pool will refuse the deposit"
                        .into(),
                );
            }
            None
        }
        Some(a) if a.owner == *pool => Some(&a.data),
        Some(a) => {
            return Err(format!(
                "deposit-limits account has unexpected owner {}; the Pool will refuse the deposit",
                a.owner
            ))
        }
    };
    if let Some(data) = limits_data {
        if !data.is_empty() {
            let spendable = read_vault_spendable()?;
            if let Some(why) =
                deposit_limits_refusal_v1(Some(data), master, amount_base_units, spendable)
            {
                return Err(format!("deposit not sent: {why}"));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn synthetic_elf(payload: &[u8]) -> Vec<u8> {
        // Minimal valid 64-bit little-endian ELF header with 1 section header right after payload.
        let mut elf = vec![0u8; 64];
        elf[0..4].copy_from_slice(b"\x7fELF");
        elf[4] = 2; // 64-bit
        elf[5] = 1; // little-endian
        elf.extend_from_slice(payload);
        let shoff = elf.len() as u64;
        elf[40..48].copy_from_slice(&shoff.to_le_bytes());
        elf[58..60].copy_from_slice(&64u16.to_le_bytes()); // e_shentsize
        elf[60..62].copy_from_slice(&1u16.to_le_bytes()); // e_shnum
        elf.extend_from_slice(&[0u8; 64]);
        elf
    }

    fn programdata_image(slot: u64, auth: Option<Pubkey>, elf: &[u8], trailing_zeros: usize) -> Vec<u8> {
        let mut out = vec![0u8; PROGRAMDATA_METADATA_BYTES];
        out[0..4].copy_from_slice(&[3, 0, 0, 0]);
        out[4..12].copy_from_slice(&slot.to_le_bytes());
        if let Some(a) = auth {
            out[12] = 1;
            out[13..45].copy_from_slice(a.as_ref());
        }
        out.extend_from_slice(elf);
        out.extend(std::iter::repeat_n(0u8, trailing_zeros));
        out
    }

    #[test]
    fn asdl_and_as2l_round_trip() {
        let master = [0x42u8; 32];
        let img = encode_deposit_limits_account_v1(251, true, &master, 100_000, 9_000_000);
        let dec = decode_deposit_limits_account_v1(&img).unwrap();
        assert_eq!(dec.bump, 251);
        assert!(dec.paused);
        assert_eq!(dec.master, master);
        assert_eq!(dec.max_deposit, 100_000);
        assert_eq!(dec.max_total, 9_000_000);

        let ix_data = encode_set_deposit_limits_instruction_v1(false, 50_000, 0);
        assert_eq!(decode_set_deposit_limits_instruction_v1(&ix_data).unwrap(), (false, 50_000, 0));

        let mut bad = img;
        bad[6] = 2;
        assert!(decode_deposit_limits_account_v1(&bad).is_err());
        let mut bad_ix = ix_data;
        bad_ix[7] = 1;
        assert!(decode_set_deposit_limits_instruction_v1(&bad_ix).is_err());
    }

    #[test]
    fn refusal_checks_paused_single_total_and_equality() {
        let master = Pubkey::new_from_array([7u8; 32]);
        assert!(deposit_limits_refusal_v1(None, &master, 1_000, 0).is_none());
        assert!(deposit_limits_refusal_v1(Some(&[]), &master, 1_000, 0).is_none());

        let paused = encode_deposit_limits_account_v1(255, true, &master.to_bytes(), 0, 0);
        let r = deposit_limits_refusal_v1(Some(&paused), &master, 1, 0).unwrap();
        assert!(r.contains("paused"));

        let capped = encode_deposit_limits_account_v1(255, false, &master.to_bytes(), 500, 1000);
        // Exact boundary passes
        assert!(deposit_limits_refusal_v1(Some(&capped), &master, 500, 500).is_none());
        // Single deposit exceeded
        assert!(deposit_limits_refusal_v1(Some(&capped), &master, 501, 0)
            .unwrap()
            .contains("maximum single deposit"));
        // Total cap exceeded
        assert!(deposit_limits_refusal_v1(Some(&capped), &master, 500, 501)
            .unwrap()
            .contains("cap"));
        // Wrong master rejected
        let other = Pubkey::new_from_array([9u8; 32]);
        assert!(deposit_limits_refusal_v1(Some(&capped), &other, 1, 0)
            .unwrap()
            .contains("master"));
    }

    #[test]
    fn elf_exact_slice_strips_programdata_padding_and_detects_upgrade_mid_session() {
        clear_pool_detection_cache();
        let pool = Pubkey::new_from_array([11u8; 32]);
        let master = Pubkey::new_from_array([12u8; 32]);
        let auth = Pubkey::new_from_array([13u8; 32]);
        let pd_key = pool_v24_programdata_address(&pool);

        let old_elf = synthetic_elf(b"aspis-pool-pin9-no-cap-seed");
        let new_elf = synthetic_elf(b"aspis-pool-pin10-with-aspis-deposit-limits-seed");

        // Exact slice ignores trailing zeros from `solana program extend`.
        let padded_old = programdata_image(100, Some(auth), &old_elf, 16_384);
        assert_eq!(elf_exact_slice(&padded_old[45..]), old_elf.as_slice());
        assert!(!classify_pool_elf(&padded_old[45..]).unwrap().0);

        let padded_new = programdata_image(200, Some(auth), &new_elf, 16_384);
        assert_eq!(elf_exact_slice(&padded_new[45..]), new_elf.as_slice());
        assert!(classify_pool_elf(&padded_new[45..]).unwrap().0);

        // Simulate RPC serving old ProgramData at slot 100 (supports dataSlice).
        let mut full_fetches = 0usize;
        let run_detect = |pd_bytes: &[u8], full_fetches: &mut usize| {
            detect_pool_deposit_limits(&pool, &master, DepositLimitsMode::Auto, |pk, slice| {
                if *pk == pd_key {
                    let data = match slice {
                        Some((off, len)) => pd_bytes[off..off + len].to_vec(),
                        None => {
                            *full_fetches += 1;
                            pd_bytes.to_vec()
                        }
                    };
                    Ok(Some(RpcAccountRaw {
                        owner: BPF_LOADER_UPGRADEABLE_ID,
                        data,
                        lamports: 1_000_000,
                    }))
                } else {
                    Ok(None)
                }
            })
            .unwrap()
            .0
        };

        // First call at slot 100 fetches full ELF and classifies as no-limits.
        let d1 = run_detect(&padded_old, &mut full_fetches);
        assert!(!d1.supports_limits);
        assert_eq!(d1.deploy_slot, Some(100));
        assert_eq!(full_fetches, 1);

        // Second call at same slot 100 hits cache (no full ELF download).
        let d2 = run_detect(&padded_old, &mut full_fetches);
        assert!(!d2.supports_limits);
        assert_eq!(d2.source, "programdata_cache");
        assert_eq!(full_fetches, 1);

        // Mid-session in-place upgrade advances deploy_slot to 200 -> cache miss -> detects limits!
        let d3 = run_detect(&padded_new, &mut full_fetches);
        assert!(d3.supports_limits);
        assert_eq!(d3.deploy_slot, Some(200));
        assert_eq!(full_fetches, 2);

        // Override off forces disabled even on upgraded pool.
        let d_off = detect_pool_deposit_limits(&pool, &master, DepositLimitsMode::Disabled, |_, _| {
            panic!("override off must not query ProgramData")
        })
        .unwrap()
        .0;
        assert!(!d_off.supports_limits);
    }

    #[test]
    fn custom_error_mapping_covers_all_six_codes() {
        for code in [
            POOL_V24_ERR_DEPOSITS_PAUSED,
            POOL_V24_ERR_DEPOSIT_ABOVE_LIMIT,
            POOL_V24_ERR_POOL_TOTAL_ABOVE_LIMIT,
            POOL_V24_ERR_INVALID_DEPOSIT_LIMITS_ACCOUNT,
            POOL_V24_ERR_INVALID_LIMITS_AUTHORITY,
            POOL_V24_ERR_LIMITS_AUTHORITY_REVOKED,
        ] {
            assert!(map_pool_deposit_limits_error(&format!("Custom({code})")).is_some());
            assert!(map_pool_deposit_limits_error(&format!("0x{code:x}")).is_some());
        }
    }
}
