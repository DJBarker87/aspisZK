//! Relayer stage 6: account-substitution fuzzer for the Pool payment instruction (ASQ8 v2), in-process.
//! LiteSVM, real verifier ELF, real SPL Token. For each of the four golden transitions (transfer/withdrawal x fee 0/>0)
//! it substitutes, aliases, reorders, drops and duplicates the instruction's accounts, flips bytes and changes owners and
//! sizes of account data, changes the carrier instruction, and checks that every mutant is rejected and that a rejected
//! transaction leaves every account unchanged and pays nothing. A mutant that is accepted is classified by its effects
//! against the unmutated transaction: identical effects (a benign free field) or different effects (a violation).
//! Rollover (a full current root page) is NOT covered: the real verifier needs a proof for a lane with 255 leaves.
//! No RPC, no network. Usage:
//!   relayer_stage6_fuzz <pool.so> <verifier.so> <noop.so> <fixture-cache-dir> <out.json> <cases> <seed> <label>
#[allow(dead_code, unused_imports, unused_variables, non_snake_case)]
#[path = "relayer_stage2.rs"]
mod stage2;
use anyhow::{anyhow, ensure, Result};
use aspis_pool::*;
use aspis_statement::pool_v1::*;
use litesvm::LiteSVM;
use solana_account::Account;
use solana_instruction::{account_meta::AccountMeta, Instruction};
use solana_message::{v1, VersionedMessage};
use solana_program::pubkey::Pubkey;
use solana_transaction::versioned::VersionedTransaction;
use stage2::{address, carrier, fixture, fixture_payload, meta, put, token_data};
use stage2::{DEST, MINT, OTHER_NOOP, PAYER, PAYOUT, POOL, VCHECK, VERIFIER};
use std::collections::{BTreeMap, BTreeSet};
use std::{fs, path::Path};

// The wallet carrier module (included by relayer_stage2) names these items at the crate root.
const POOL_V1_NOTE_ENCRYPTED_PAYLOAD_BYTES: usize = 144;
fn validate_encrypted_note_payload_v1(payload: &[u8]) -> std::result::Result<(), ()> {
    const HEADER: [u8; 16] = [b'A', b'S', b'N', b'E', 1, 0, 0, 0x20, 0, 1, 0, 3, 0, 96, 0, 0];
    if payload.len() == 144 && payload[..16] == HEADER {
        Ok(())
    } else {
        Err(())
    }
}
fn validate_recipient_envelope_v2(payload: &[u8]) -> std::result::Result<(), ()> {
    const HEADER: [u8; 16] = [b'A', b'S', b'N', b'E', 2, 0x01, 0x64, 0x7a, 0, 1, 0, 3, 0, 96, 0, 0];
    if payload.len() == 1232 && payload[..16] == HEADER {
        Ok(())
    } else {
        Err(())
    }
}
fn validate_change_envelope_v2(payload: &[u8]) -> std::result::Result<(), ()> {
    const HEADER: [u8; 15] = [b'A', b'S', b'N', b'E', 2, 0x02, 0, 0, 0, 1, 0, 3, 0, 96, 0];
    if payload.len() == 136 && payload[..15] == HEADER {
        Ok(())
    } else {
        Err(())
    }
}

fn main() -> Result<()> {
    ensure!(!cfg!(debug_assertions), "optimized fuzzer required");
    let a: Vec<String> = std::env::args().collect();
    ensure!(
        a.len() == 9 || a.len() == 10,
        "usage: relayer_stage6_fuzz <pool.so> <verifier.so> <noop.so> <cache> <out.json> <cases> <seed> <label> [d6|d9|native9]"
    );
    // Mint profile (pool-sol-unit): d6 (default, unit 1,000), d9 (unit 10^6), native9 (9 decimals, wrapped-SOL vault,
    // destination and payout, and a donation plus SyncNative to the vault before every run).
    let profile = match a.get(9).map(String::as_str) {
        None | Some("d6") => stage2::DEFAULT_PROFILE,
        Some("d9") => stage2::Profile { decimals: 9, native: false },
        Some("native9") => stage2::Profile { decimals: 9, native: true },
        Some(other) => return Err(anyhow!("unknown profile {other}")),
    };
    let pool = fs::read(&a[1])?;
    let verifier = fs::read(&a[2])?;
    let noop = fs::read(&a[3])?;
    let cache = Path::new(&a[4]);
    ensure!(!Path::new(&a[5]).exists());
    let cases: usize = a[6].parse()?;
    let seed: u64 = a[7].parse()?;
    let label = a[8].clone();
    let mut report = vec![];
    for (withdrawal, fee) in [(false, 0u32), (false, 37), (true, 0), (true, 37)] {
        eprintln!("== {label}: withdrawal={withdrawal} fee={fee}");
        let f = stage2::fixture_with(withdrawal, fee, cache, profile.native)?;
        let r = run_transition(&f, &pool, &verifier, &noop, withdrawal, fee, cases, seed, &label, profile)?;
        report.push(r);
    }
    fs::write(&a[5], serde_json::to_vec_pretty(&serde_json::json!({
        "label": label, "seed": seed, "cases_per_transition": cases,
        "profile": { "decimals": profile.decimals, "native": profile.native, "unit": profile.unit() },
        "pool_sha256": stage2::sha(&pool), "verifier_sha256": stage2::sha(&verifier),
        "transitions": report }))?)?;
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Mode {
    Normal,
    FlipRecipient,
    FlipChange,
    Missing,
    OtherProgram,
    NotAdjacent,
    AfterPool,
    DoubleCarrier,
}
impl Mode {
    /// Every carrier mode except `Normal` and `DoubleCarrier` (a second, earlier ASC8 is harmless) must be refused.
    fn must_reject(self) -> bool {
        !matches!(self, Mode::Normal | Mode::DoubleCarrier)
    }
}

fn fuzz_tx(s: &LiteSVM, ix: Instruction, mode: Mode, nonce: u64, withdrawal: bool) -> Result<VersionedTransaction> {
    let config = v1::TransactionConfig::empty()
        .with_priority_fee(0)
        .with_compute_unit_limit(1_400_000)
        .with_loaded_accounts_data_size_limit(8 * 1024 * 1024)
        .with_heap_size(256 * 1024);
    let (request_bytes, _) = split_pair_forest_terminal_bump_hints_v1(&ix.data)?;
    let request = stage2::checked(decode_pool_v1_pair_forest_terminal_request_v1(request_bytes))?;
    let payload = fixture_payload();
    let mut recipient_payload = payload;
    let mut change_payload = payload;
    if mode == Mode::FlipRecipient {
        recipient_payload[100] ^= 1;
    }
    if mode == Mode::FlipChange {
        change_payload[100] ^= 1;
    }
    let recipient = (!withdrawal).then_some(recipient_payload);
    let c = stage2::checked(carrier::TxV1CiphertextCarrierV2::from_terminal_v2(
        &request, [0x45; 32], 0, 1, recipient, change_payload,
    ))?;
    let ci = stage2::checked(carrier::build_tx_v1_ciphertext_carrier_instruction_v2(&c, PAYER))?;
    let carrier_ix = Instruction {
        program_id: address(if mode == Mode::OtherProgram { OTHER_NOOP } else { ci.program_id }),
        accounts: ci
            .accounts
            .into_iter()
            .map(|m| AccountMeta { pubkey: address(m.pubkey), is_signer: m.is_signer, is_writable: m.is_writable })
            .collect(),
        data: ci.data,
    };
    let filler = Instruction { program_id: address(OTHER_NOOP), accounts: vec![], data: vec![0] };
    let instructions = match mode {
        Mode::Missing => vec![ix],
        Mode::NotAdjacent => vec![carrier_ix, filler, ix],
        Mode::AfterPool => vec![ix, carrier_ix],
        Mode::DoubleCarrier => vec![carrier_ix.clone(), carrier_ix, ix],
        _ => vec![carrier_ix, ix],
    };
    let message = VersionedMessage::V1(v1::Message::try_compile_with_config(
        &address(PAYER),
        &instructions,
        s.latest_blockhash(),
        config,
    )?);
    let count = message.header().num_required_signatures as usize;
    let mut signature = [0u8; 64];
    signature[..8].copy_from_slice(&nonce.to_le_bytes());
    signature[8] = mode as u8;
    Ok(VersionedTransaction { signatures: (0..count).map(|_| signature.into()).collect(), message })
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % (n.max(1) as u64)) as usize
    }
}

/// One mutant under construction.
#[derive(Clone)]
struct Mutant {
    metas: Vec<AccountMeta>,
    overrides: BTreeMap<Pubkey, Account>,
    mode: Mode,
    desc: Vec<String>,
    classes: BTreeSet<&'static str>,
    /// Some flipped or resized account is owned by Pool/verifier/registry: not reachable by a submitter.
    state_corruption: bool,
    /// Roles (original positions) touched.
    roles: BTreeSet<String>,
    /// Single byte flips applied: (role, offset).
    flips: Vec<(String, usize)>,
}

struct Ctx<'a> {
    base: &'a LiteSVM,
    roles: Vec<String>,
    orig: Vec<AccountMeta>,
    donors: Vec<(String, Pubkey)>,
    registry_program: Pubkey,
}
impl Ctx<'_> {
    fn account(&self, m: &Mutant, k: &Pubkey) -> Option<Account> {
        m.overrides.get(k).cloned().or_else(|| self.base.get_account(&address(*k)))
    }
    fn role_of(&self, m: &Mutant, i: usize) -> String {
        // The role of the key now at position i, by its original position when present.
        let key = m.metas[i].pubkey;
        self.orig.iter().position(|o| o.pubkey == key).map(|p| self.roles[p].clone()).unwrap_or_else(|| format!("extra@{i}"))
    }
}
fn key_of(m: &AccountMeta) -> Pubkey {
    Pubkey::new_from_array(m.pubkey.to_bytes())
}

fn op_sub(c: &Ctx, m: &mut Mutant, i: usize, donor: (&str, Pubkey), flip_w: bool) {
    let role = c.role_of(m, i);
    let was = m.metas[i].clone();
    m.metas[i] = AccountMeta {
        pubkey: address(donor.1),
        is_signer: was.is_signer,
        is_writable: was.is_writable ^ flip_w,
    };
    m.desc.push(format!("sub[{i}:{role}]<-{}{}", donor.0, if flip_w { "(w^1)" } else { "" }));
    m.classes.insert("substitute");
    m.roles.insert(role);
}
fn op_drop(c: &Ctx, m: &mut Mutant, i: usize) {
    if m.metas.is_empty() {
        return;
    }
    let i = i % m.metas.len();
    let role = c.role_of(m, i);
    m.metas.remove(i);
    m.desc.push(format!("drop[{i}:{role}]"));
    m.classes.insert("drop");
    m.roles.insert(role);
}
fn op_dup(c: &Ctx, m: &mut Mutant, i: usize, j: usize) {
    let i = i % m.metas.len();
    let j = j % (m.metas.len() + 1);
    let role = c.role_of(m, i);
    let x = m.metas[i].clone();
    m.metas.insert(j, x);
    m.desc.push(format!("dup[{i}:{role}]@{j}"));
    m.classes.insert("duplicate");
    m.roles.insert(role);
}
fn op_swap(c: &Ctx, m: &mut Mutant, i: usize, j: usize, keys_only: bool) {
    let (i, j) = (i % m.metas.len(), j % m.metas.len());
    if i == j {
        return;
    }
    let (ri, rj) = (c.role_of(m, i), c.role_of(m, j));
    if keys_only {
        let (ki, kj) = (m.metas[i].pubkey, m.metas[j].pubkey);
        m.metas[i].pubkey = kj;
        m.metas[j].pubkey = ki;
    } else {
        m.metas.swap(i, j);
    }
    m.desc.push(format!("swap[{i}:{ri}<->{j}:{rj}]{}", if keys_only { "(keys)" } else { "" }));
    m.classes.insert("reorder");
    m.roles.insert(ri);
    m.roles.insert(rj);
}
fn op_flag(c: &Ctx, m: &mut Mutant, i: usize, signer: bool) {
    let i = i % m.metas.len();
    let role = c.role_of(m, i);
    if signer {
        m.metas[i].is_signer = !m.metas[i].is_signer;
    } else {
        m.metas[i].is_writable = !m.metas[i].is_writable;
    }
    m.desc.push(format!("flag[{i}:{role}]{}", if signer { "signer" } else { "writable" }));
    m.classes.insert("flag");
    m.roles.insert(role);
}
fn owned_by_trusted(c: &Ctx, owner: &Pubkey) -> bool {
    owner.to_bytes() == address(POOL).to_bytes()
        || owner.to_bytes() == address(VERIFIER).to_bytes()
        || *owner == c.registry_program
}
fn op_data(c: &Ctx, m: &mut Mutant, i: usize, off: usize, bit: u8, kind: u8) {
    let i = i % m.metas.len();
    let key = key_of(&m.metas[i]);
    let role = c.role_of(m, i);
    let Some(mut acct) = c.account(m, &key) else { return };
    if acct.executable || key == solana_program::sysvar::instructions::ID {
        return;
    }
    let owner = Pubkey::new_from_array(acct.owner.to_bytes());
    let trusted = owned_by_trusted(c, &owner);
    match kind {
        0 if !acct.data.is_empty() => {
            let o = off % acct.data.len();
            acct.data[o] ^= 1 << (bit % 8);
            m.desc.push(format!("flip[{i}:{role}]@{o}b{}", bit % 8));
            m.classes.insert("flip");
            m.flips.push((role.clone(), o));
        }
        1 => {
            // resize by one byte
            if acct.data.is_empty() || off % 2 == 0 {
                acct.data.push(1);
            } else {
                acct.data.pop();
            }
            m.desc.push(format!("resize[{i}:{role}]"));
            m.classes.insert("resize");
        }
        _ => {
            let owners = [Pubkey::default(), Pubkey::new_from_array(address(POOL).to_bytes()), Pubkey::new_from_array([0x55; 32])];
            let o = owners[off % owners.len()];
            if o == owner {
                return;
            }
            acct.owner = address(o);
            m.desc.push(format!("owner[{i}:{role}]->{}", ["system", "pool", "foreign"][off % 3]));
            m.classes.insert("owner");
        }
    }
    if trusted {
        m.state_corruption = true;
    }
    m.roles.insert(role);
    m.overrides.insert(key, acct);
}

#[derive(Default)]
struct Tally {
    cases: usize,
    rejected: usize,
    not_deliverable: usize,
    accepted_equivalent: usize,
    violations: usize,
    rejected_changed_state: usize,
    identity_noop: usize,
    unexplained: usize,
}

/// A change signature per touched account, ignoring system-owned empty accounts' lamports (payer fee, rent source).
fn effects(pre: &BTreeMap<Pubkey, Option<Account>>, post: &BTreeMap<Pubkey, Option<Account>>) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    let token = Pubkey::new_from_array(LEGACY_SPL_TOKEN_PROGRAM_ID.to_bytes());
    for (k, a) in pre {
        let b = &post[k];
        if a == b {
            continue;
        }
        if let (Some(x), Some(y)) = (a, b) {
            if x.owner == y.owner && x.owner == address(Pubkey::default()) && x.data.is_empty() && y.data.is_empty() {
                continue; // lamports of a system-owned empty account only
            }
            if x.owner == y.owner && x.owner.to_bytes() == token.to_bytes() && x.data.len() == 165 && y.data.len() == 165 {
                let mut xd = x.data.clone();
                let mut yd = y.data.clone();
                let ax = u64::from_le_bytes(xd[64..72].try_into().unwrap());
                let ay = u64::from_le_bytes(yd[64..72].try_into().unwrap());
                xd[64..72].fill(0);
                yd[64..72].fill(0);
                if xd == yd {
                    out.insert(k.to_string(), format!("token delta {}", ay as i128 - ax as i128));
                    continue;
                }
            }
        }
        let sig = match b {
            None => "closed".to_string(),
            Some(y) => format!("{}|{}|{}", Pubkey::new_from_array(y.owner.to_bytes()), y.lamports, stage2::sha(&y.data)),
        };
        out.insert(k.to_string(), sig);
    }
    out
}


/// Why an accepted mutant with the golden effects is not a defect, one reason per mutation step; `None` = unexplained.
fn explain_step(d: &str) -> Option<&'static str> {
    let role = d.split(':').nth(1).and_then(|r| r.split(']').next()).unwrap_or("");
    if d.starts_with("carrier:DoubleCarrier") {
        return Some("an earlier second ASC8 is harmless: the adjacent one is the one authenticated");
    }
    if d.starts_with("sub[") {
        let donor = d.split("<-").nth(1).unwrap_or("");
        let donor_name = donor.trim_end_matches("(w^1)");
        let flipped = donor.ends_with("(w^1)");
        let same_key = donor_name == format!("alias:{role}")
            || matches!((role, donor_name), ("verifier", "verifier-program") | ("system", "system-program") | ("instructions_sysvar", "ix-sysvar") | ("token_program", "spl-token-program") | ("payer", "payer"));
        if same_key && !flipped {
            return Some("same key at the same position (no change)");
        }
        if same_key && flipped && matches!(role, "system" | "instructions_sysvar" | "payer") {
            return Some("writable flag demoted by the runtime (sysvar / program / fee payer)");
        }
        if role == "proof" && donor_name == "proof-copy" && !flipped {
            return Some("proof buffer: key and owner are free; content is what is verified");
        }
        if role == "verifier_checkpoint" && donor_name.starts_with("verifier-owned-1768") && !flipped {
            return Some("verifier checkpoint: any verifier-owned account of the exact size; not read");
        }
        if role == "payer" && donor_name == "sys-empty" && !flipped {
            return Some("payer is any system-owned signer");
        }
    }
    if d.starts_with("flag[") && d.ends_with("writable") && matches!(role, "instructions_sysvar" | "system" | "payer") {
        return Some("writable flag demoted by the runtime (sysvar / program / fee payer)");
    }
    if d.starts_with("flag[") && d.ends_with("signer") && role == "payer" {
        return Some("the fee payer is a signer in the compiled message whatever its instruction flag");
    }
    if d.starts_with("flag[") && d.ends_with("signer") && role != "payer" {
        return Some("signer flag on a key nobody can sign for: cannot exist on chain (harness runs with sigverify off)");
    }
    if d.starts_with("owner[") && role == "proof" {
        return Some("proof buffer owner is free");
    }
    if d.starts_with("flip[") && matches!(role, "mint" | "vault" | "destination" | "payout") {
        return Some("token-program-owned field the Pool does not read (offsets in accepted_flip_offsets)");
    }
    None
}

fn snapshot(s: &LiteSVM, keys: &[Pubkey]) -> BTreeMap<Pubkey, Option<Account>> {
    keys.iter().map(|k| (*k, s.get_account(&address(*k)))).collect()
}

#[allow(clippy::too_many_arguments)]
fn run_transition(
    f: &stage2::Fixture,
    pool: &[u8],
    verifier: &[u8],
    noop: &[u8],
    withdrawal: bool,
    fee: u32,
    cases: usize,
    seed: u64,
    label: &str,
    profile: stage2::Profile,
) -> Result<serde_json::Value> {
    let (mut base, ix, keys) = stage2::setup_with(f, pool, verifier, withdrawal, fee, false, noop, profile)?;
    // Decoys the submitter could pass. Pool/verifier/registry-owned decoys are copies of real accounts at other keys
    // (a submitter cannot create such accounts at a key of its choice; they exist only to test what the Pool does
    // with another account of the right owner).
    let k = |b: u8| Pubkey::new_from_array([b; 32]);
    let token = Pubkey::new_from_array(LEGACY_SPL_TOKEN_PROGRAM_ID.to_bytes());
    let master = keys[0];
    let authority = pool_v1_vault_authority_address(&POOL, &master).0;
    let copy_of = |s: &LiteSVM, key: Pubkey| s.get_account(&address(key)).unwrap();
    let mut decoys: Vec<(String, Pubkey)> = vec![];
    let mut add = |base: &mut LiteSVM, name: &str, key: Pubkey, owner: Pubkey, data: Vec<u8>| -> Result<()> {
        put(base, key, owner, data)?;
        decoys.push((name.to_string(), key));
        Ok(())
    };
    add(&mut base, "sys-empty", k(0xa0), Pubkey::default(), vec![])?;
    add(&mut base, "token-acct(mint,payer,17)", k(0xa2), token, token_data(MINT, PAYER, 17))?;
    add(&mut base, "token-acct-badmint", k(0xa3), token, token_data(k(0x82), PAYER, 17))?;
    add(&mut base, "token-acct-fakevault", k(0xa4), token, token_data(MINT, authority, 1000))?;
    // Decoys: wrapped-SOL token account (must be refused on SPL) and fake Pool-owned 0-byte native vault.
    add(&mut base, "token-acct-native(mint,payer)", k(0xa5), token, stage2::token_data_p(stage2::Profile { decimals: 9, native: true }, MINT, PAYER, 17 * profile.unit()))?;
    add(&mut base, "pool-fake-native-vault", k(0xa6), POOL, vec![])?;
    let mc = copy_of(&base, keys[0]);
    let cc = copy_of(&base, keys[1]);
    let lc = copy_of(&base, keys[2]);
    let pc = copy_of(&base, keys[3]);
    let rc = copy_of(&base, keys[8]);
    let ec = copy_of(&base, keys[9]);
    let prc = copy_of(&base, keys[10]);
    let owner_of = |a: &Account| Pubkey::new_from_array(a.owner.to_bytes());
    add(&mut base, "pool-copy-master", k(0xb0), owner_of(&mc), mc.data.clone())?;
    add(&mut base, "pool-copy-checkpoint", k(0xb1), owner_of(&cc), cc.data.clone())?;
    add(&mut base, "pool-copy-lane", k(0xb2), owner_of(&lc), lc.data.clone())?;
    add(&mut base, "pool-copy-page", k(0xb3), owner_of(&pc), pc.data.clone())?;
    add(&mut base, "pool-zero-marker", k(0xb4), POOL, vec![0; POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES])?;
    add(&mut base, "pool-zero-page", k(0xb5), POOL, vec![0; POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES])?;
    add(&mut base, "registry-copy-registry", k(0xc0), owner_of(&rc), rc.data.clone())?;
    add(&mut base, "registry-copy-entry", k(0xc1), owner_of(&ec), ec.data.clone())?;
    add(&mut base, "verifier-owned-1768-zero", k(0xd0), VERIFIER, vec![0; 1768])?;
    add(&mut base, "verifier-owned-1768-junk", k(0xd1), VERIFIER, vec![0xa5; 1768])?;
    add(&mut base, "proof-copy", k(0xe0), owner_of(&prc), prc.data.clone())?;
    let mut bad = prc.data.clone();
    bad[688] ^= 1;
    add(&mut base, "proof-copy-flipped", k(0xe1), owner_of(&prc), bad)?;
    let registry_program = owner_of(&rc);
    // Existing accounts and programs as donors.
    let mut donors: Vec<(String, Pubkey)> = decoys.clone();
    donors.push(("absent".into(), k(0xa9)));
    for (n, key) in [
        ("spl-token-program", token),
        ("system-program", Pubkey::default()),
        ("pool-program", POOL),
        ("verifier-program", VERIFIER),
        ("ix-sysvar", solana_program::sysvar::instructions::ID),
        ("clock-sysvar", solana_program::sysvar::clock::ID),
        ("payer", PAYER),
        ("other-noop", OTHER_NOOP),
        ("pool-lane-5", {
            let master = keys[0];
            pool_v1_pair_forest_lane_address(&POOL, &master, 5).unwrap().0
        }),
    ] {
        donors.push((n.to_string(), key));
    }
    // Roles by original position.
    let mut roles: Vec<String> = ["master", "checkpoint", "lane", "page", "marker", "payer", "system", "registry", "entry", "verifier", "proof"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    if profile.native {
        if withdrawal {
            roles.extend(["vault", "destination"].map(String::from));
        } else if fee > 0 {
            roles.push("vault".into());
        }
        if fee > 0 {
            roles.push("payout".into());
        }
    } else {
        if withdrawal {
            roles.extend(["mint", "vault", "destination", "vault_authority", "token_program"].map(String::from));
        } else if fee > 0 {
            roles.extend(["mint", "vault", "vault_authority", "token_program"].map(String::from));
        }
        if fee > 0 {
            roles.push("payout".into());
        }
    }
    roles.extend(["verifier_checkpoint", "instructions_sysvar"].map(String::from));
    ensure!(roles.len() == ix.accounts.len(), "role table {} vs accounts {}", roles.len(), ix.accounts.len());
    let orig = ix.accounts.clone();
    // Other original accounts are donors too (aliases).
    for (i, m) in orig.iter().enumerate() {
        donors.push((format!("alias:{}", roles[i]), key_of(m)));
    }
    let mut universe: BTreeSet<Pubkey> = BTreeSet::new();
    universe.extend(keys.iter().copied());
    universe.extend(orig.iter().map(key_of));
    universe.extend(donors.iter().map(|d| d.1));
    universe.insert(authority);
    let universe: Vec<Pubkey> = universe.into_iter().collect();
    let ctx = Ctx { base: &base, roles: roles.clone(), orig: orig.clone(), donors: donors.clone(), registry_program };

    // Golden run.
    let mut nonce: u64 = 1;
    let golden = {
        let mut s = base.clone();
        let pre = snapshot(&s, &universe);
        let tx = fuzz_tx(&s, ix.clone(), Mode::Normal, nonce, withdrawal)?;
        nonce += 1;
        let r = s.send_transaction(tx).map_err(|e| anyhow!("golden rejected: {:?}", e.err))?;
        let post = snapshot(&s, &universe);
        let eff = effects(&pre, &post);
        ensure!(r.return_data.data == f.expected, "golden ASR8");
        eff
    };
    ensure!(!golden.is_empty());
    eprintln!("golden effects on {} accounts", golden.len());

    // Case generation: deterministic structural cases first, then random flips and compounds up to `cases`.
    let blank = Mutant {
        metas: orig.clone(),
        overrides: BTreeMap::new(),
        mode: Mode::Normal,
        desc: vec![],
        classes: BTreeSet::new(),
        state_corruption: false,
        roles: BTreeSet::new(),
        flips: vec![],
    };
    let mut list: Vec<Mutant> = vec![];
    let n = orig.len();
    for i in 0..n {
        for (dn, dk) in &ctx.donors {
            if *dk == key_of(&orig[i]) {
                continue;
            }
            for flip_w in [false, true] {
                let mut m = blank.clone();
                op_sub(&ctx, &mut m, i, (dn, *dk), flip_w);
                list.push(m);
            }
        }
        let mut m = blank.clone();
        op_drop(&ctx, &mut m, i);
        list.push(m);
        for j in 0..=n {
            let mut m = blank.clone();
            op_dup(&ctx, &mut m, i, j);
            list.push(m);
        }
        for j in (i + 1)..n {
            for keys_only in [false, true] {
                let mut m = blank.clone();
                op_swap(&ctx, &mut m, i, j, keys_only);
                list.push(m);
            }
        }
        for signer in [false, true] {
            let mut m = blank.clone();
            op_flag(&ctx, &mut m, i, signer);
            list.push(m);
        }
    }
    for mode in [Mode::FlipRecipient, Mode::FlipChange, Mode::Missing, Mode::OtherProgram, Mode::NotAdjacent, Mode::AfterPool, Mode::DoubleCarrier] {
        if withdrawal && mode == Mode::FlipRecipient {
            continue;
        }
        let mut m = blank.clone();
        m.mode = mode;
        m.desc.push(format!("carrier:{mode:?}"));
        m.classes.insert("carrier");
        list.push(m);
    }
    let deterministic = list.len();
    let mut rng = Rng(seed ^ ((withdrawal as u64) << 40) ^ ((fee as u64) << 48) ^ 0x9e3779b97f4a7c15);
    let mut guard = 0;
    while list.len() < cases && guard < 10 * cases {
        guard += 1;
        let mut m = blank.clone();
        let steps = if rng.below(3) == 0 { 1 } else { 2 + rng.below(3) };
        for _ in 0..steps {
            let len = m.metas.len().max(1);
            match rng.below(12) {
                0 | 1 | 2 | 3 | 4 => {
                    let i = rng.below(len);
                    // data flips: proof account (large) is sampled less often
                    let kind = rng.below(10) as u8;
                    let (kind, off, bit) = match kind {
                        0 => (1, rng.below(1 << 20), 0),
                        1 => (2, rng.below(3), 0),
                        _ => (0, if rng.below(4) == 0 { rng.below(8) } else { rng.below(1 << 20) }, rng.below(8) as u8),
                    };
                    op_data(&ctx, &mut m, i, off, bit, kind)
                }
                5 | 6 => {
                    let i = rng.below(len);
                    let d = &ctx.donors[rng.below(ctx.donors.len())];
                    op_sub(&ctx, &mut m, i, (&d.0, d.1), rng.below(2) == 0)
                }
                7 => op_drop(&ctx, &mut m, rng.below(len)),
                8 => op_dup(&ctx, &mut m, rng.below(len), rng.below(len + 1)),
                9 => op_swap(&ctx, &mut m, rng.below(len), rng.below(len), rng.below(2) == 0),
                10 => op_flag(&ctx, &mut m, rng.below(len), rng.below(4) == 0),
                _ => {
                    if rng.below(4) == 0 {
                        m.mode = [Mode::FlipChange, Mode::Missing, Mode::NotAdjacent, Mode::AfterPool, Mode::OtherProgram][rng.below(5)];
                        m.desc.push(format!("carrier:{:?}", m.mode));
                        m.classes.insert("carrier");
                    }
                }
            }
        }
        if m.desc.is_empty() {
            continue;
        }
        list.push(m);
    }
    eprintln!("{} cases ({} structural, {} random)", list.len(), deterministic, list.len() - deterministic);

    let mut tally = Tally::default();
    let mut by_class: BTreeMap<String, [usize; 4]> = BTreeMap::new(); // cases, rejected, equivalent, violations
    let mut errors: BTreeMap<String, usize> = BTreeMap::new();
    let mut equivalent: BTreeMap<String, (usize, String)> = BTreeMap::new();
    let mut state_corruption_accepted: BTreeMap<String, (usize, String)> = BTreeMap::new();
    let mut by_role: BTreeMap<String, [usize; 3]> = BTreeMap::new(); // cases, rejected, accepted
    let mut flip_offsets: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    let mut unread_offsets: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    let mut violations: Vec<String> = vec![];
    let mut changed_after_reject: Vec<String> = vec![];
    let started = std::time::Instant::now();
    for (idx, m) in list.iter().enumerate() {
        tally.cases += 1;
        let class = m.classes.iter().cloned().collect::<Vec<_>>().join("+");
        let slot = by_class.entry(class.clone()).or_insert([0; 4]);
        slot[0] += 1;
        if m.metas == orig && m.overrides.is_empty() && m.mode == Mode::Normal {
            tally.identity_noop += 1;
            tally.cases -= 1;
            continue;
        }
        let mut s = base.clone();
        for (key, acct) in &m.overrides {
            stage2::checked(s.set_account(address(*key), acct.clone()))?;
        }
        let mut mix = ix.clone();
        mix.accounts = m.metas.clone();
        let tx = match fuzz_tx(&s, mix, m.mode, nonce, withdrawal) {
            Ok(tx) => tx,
            Err(_) => {
                tally.not_deliverable += 1;
                slot[1] += 1;
                continue;
            }
        };
        nonce += 1;
        let pre = snapshot(&s, &universe);
        let outcome = s.send_transaction(tx);
        let post = snapshot(&s, &universe);
        let eff = effects(&pre, &post);
        match outcome {
            Err(e) => {
                tally.rejected += 1;
                slot[1] += 1;
                let text = format!("{:?}", e.err);
                let text = text.chars().take(70).collect::<String>();
                *errors.entry(text).or_default() += 1;
                if !eff.is_empty() {
                    tally.rejected_changed_state += 1;
                    changed_after_reject.push(format!("{} :: {:?}", m.desc.join(" "), eff));
                }
            }
            Ok(_) => {
                let same = eff == golden;
                let desc = m.desc.join(" ; ");
                if m.state_corruption {
                    // Not reachable by a submitter (Pool/verifier/registry-owned account altered): informational.
                    let e = state_corruption_accepted.entry(format!("{} (effects equal golden: {same})", m.roles.iter().cloned().collect::<Vec<_>>().join(","))).or_insert((0, desc.clone()));
                    e.0 += 1;
                    slot[2] += 1;
                    if m.desc.len() == 1 && same {
                        for (role, off) in &m.flips {
                            unread_offsets.entry(role.clone()).or_default().insert(*off);
                        }
                    }
                } else if same && !m.mode.must_reject() {
                    tally.accepted_equivalent += 1;
                    slot[2] += 1;
                    let reasons: Vec<Option<&'static str>> = m.desc.iter().map(|d| explain_step(d)).collect();
                    let label = if reasons.iter().all(|r| r.is_some()) {
                        let mut r: Vec<&str> = reasons.iter().map(|r| r.unwrap()).collect();
                        r.dedup();
                        r.join(" + ")
                    } else {
                        tally.unexplained += 1;
                        format!("UNEXPLAINED: {}", m.desc.join(" ; "))
                    };
                    if m.desc.len() == 1 {
                        for (role, off) in &m.flips {
                            flip_offsets.entry(role.clone()).or_default().insert(*off);
                        }
                    }
                    let key = format!("{} [{}]", label, m.roles.iter().cloned().collect::<Vec<_>>().join(","));
                    let e = equivalent.entry(key).or_insert((0, desc));
                    e.0 += 1;
                } else {
                    tally.violations += 1;
                    slot[3] += 1;
                    violations.push(format!("{} => effects {:?}", desc, eff));
                }
            }
        }
        for r in &m.roles {
            let e = by_role.entry(r.clone()).or_insert([0; 3]);
            e[0] += 1;
        }
        if idx % 500 == 499 {
            eprintln!("  {} / {} cases, {:.0}s, violations {}", idx + 1, list.len(), started.elapsed().as_secs_f64(), tally.violations);
        }
    }
    eprintln!(
        "{label} withdrawal={withdrawal} fee={fee}: cases {} rejected {} (not deliverable {}) accepted-equivalent {} (unexplained {}) violations {} rejected-but-changed {} identity-skipped {} in {:.0}s",
        tally.cases, tally.rejected, tally.not_deliverable, tally.accepted_equivalent, tally.unexplained, tally.violations, tally.rejected_changed_state, tally.identity_noop, started.elapsed().as_secs_f64()
    );
    Ok(serde_json::json!({
        "operation": if withdrawal {"withdrawal"} else {"transfer"}, "fee": fee,
        "accounts_in_instruction": n, "structural_cases": deterministic,
        "by_role_cases_touching": by_role, "tally": {"cases": tally.cases, "rejected": tally.rejected, "not_deliverable": tally.not_deliverable, "accepted_equivalent": tally.accepted_equivalent, "violations": tally.violations, "rejected_but_changed_state": tally.rejected_changed_state, "identity_noop_skipped": tally.identity_noop, "accepted_unexplained": tally.unexplained}, "by_class": by_class, "rejection_errors": errors,
        "accepted_equivalent_by_reason": equivalent.iter().map(|(k, v)| serde_json::json!({"reason_and_roles": k, "count": v.0, "example": v.1})).collect::<Vec<_>>(),
        "state_corruption_accepted_by_role": state_corruption_accepted.iter().map(|(k, v)| serde_json::json!({"roles": k, "count": v.0, "example": v.1})).collect::<Vec<_>>(),
        "state_corruption_accepted_offsets (Pool/verifier/registry-owned bytes whose flip changed nothing)": unread_offsets.iter().map(|(k, v)| (k.clone(), v.iter().cloned().collect::<Vec<_>>())).collect::<BTreeMap<_, _>>(), "accepted_flip_offsets": flip_offsets.iter().map(|(k, v)| (k.clone(), v.iter().cloned().collect::<Vec<_>>())).collect::<BTreeMap<_, _>>(), "violations": violations, "rejected_but_changed_state": changed_after_reject,
        "golden_effect_keys": golden.len(),
    }))
}
