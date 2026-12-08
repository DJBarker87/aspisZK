//! Offline Pool + actual ASQ8 verifier LiteSVM settlement/rollback gate.
//! Reuses the stage-1 account images and the existing pool_gate v1 harness.
//! No RPC, uploads, funded key creation or transaction submission to a network.
#[allow(dead_code, non_snake_case)]
#[path = "relayer_stage1.rs"]
mod stage1;
use anyhow::{anyhow, ensure, Context, Result};
use aspis_core::digest::LegacyHashFn;
use aspis_pool::*;
use aspis_prover::{r0_fixture, HOST_HASH};
use aspis_r1_cost_probe::{prover, transport::Variant, verifier::candidate::one_tx};
use aspis_statement::pool_v1::*;
use litesvm::LiteSVM;
use sha2::{Digest, Sha256};
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{account_meta::AccountMeta, Instruction};
use solana_message::{v1, VersionedMessage};
use solana_program::pubkey::Pubkey;
use solana_transaction::versioned::VersionedTransaction;
use std::{fs, path::Path};
#[allow(dead_code)]
#[path = "../../../../../../crates/aspis-pool-wallet-v1/src/tx_v1_ciphertext_carrier_v2.rs"]
pub(crate) mod carrier;
// The wallet carrier's public framing checks, with opaque fixture ciphertexts.
const POOL_V1_NOTE_ENCRYPTED_PAYLOAD_BYTES: usize = 144;
fn validate_encrypted_note_payload_v1(payload: &[u8]) -> std::result::Result<(), ()> {
    const HEADER: [u8; 16] = [
        b'A', b'S', b'N', b'E', 1, 0, 0, 0x20, 0, 1, 0, 3, 0, 96, 0, 0,
    ];
    if payload.len() == 144 && payload[..16] == HEADER {
        Ok(())
    } else {
        Err(())
    }
}
fn validate_recipient_envelope_v2(payload: &[u8]) -> std::result::Result<(), ()> {
    const HEADER: [u8; 16] = [
        b'A', b'S', b'N', b'E', 2, 0x01, 0x64, 0x7a, 0, 1, 0, 3, 0, 96, 0, 0,
    ];
    if payload.len() == 1232 && payload[..16] == HEADER {
        Ok(())
    } else {
        Err(())
    }
}
fn validate_change_envelope_v2(payload: &[u8]) -> std::result::Result<(), ()> {
    const HEADER: [u8; 15] = [
        b'A', b'S', b'N', b'E', 2, 0x02, 0, 0, 0, 1, 0, 3, 0, 96, 0,
    ];
    if payload.len() == 136 && payload[..15] == HEADER {
        Ok(())
    } else {
        Err(())
    }
}

/// Legacy v1 144-byte fixture payload (used to test v1 carrier rejection on Pool v2).
pub(crate) fn fixture_payload() -> [u8; 144] {
    let mut payload = [0x5a; 144];
    payload[..16].copy_from_slice(&[
        b'A', b'S', b'N', b'E', 1, 0, 0, 0x20, 0, 1, 0, 3, 0, 96, 0, 0,
    ]);
    payload
}
/// v2 PQ recipient X-Wing envelope fixture (1,232 B; bytes 14..16 reserved zero, no view tag).
pub(crate) fn fixture_recipient_payload_v2() -> [u8; 1232] {
    let mut payload = [0x5a; 1232];
    payload[..16].copy_from_slice(&[
        b'A', b'S', b'N', b'E', 2, 0x01, 0x64, 0x7a, 0, 1, 0, 3, 0, 96, 0, 0,
    ]);
    payload
}
/// v2 symmetric change envelope fixture (136 B).
pub(crate) fn fixture_change_payload_v2() -> [u8; 136] {
    let mut payload = [0x5b; 136];
    payload[..15].copy_from_slice(&[
        b'A', b'S', b'N', b'E', 2, 0x02, 0, 0, 0, 1, 0, 3, 0, 96, 0,
    ]);
    payload[15] = 0x24;
    payload
}
/// SHA-256(domain || recipient_1232 || change_136) for a transfer, change_136 only for a withdrawal.
fn fixture_digest(withdrawal: bool) -> [u8; 32] {
    let mut bytes = b"aspis-delivery-digest-v1".to_vec();
    if !withdrawal {
        bytes.extend_from_slice(&fixture_recipient_payload_v2());
    }
    bytes.extend_from_slice(&fixture_change_payload_v2());
    Sha256::digest(&bytes).into()
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum CarrierMode {
    Normal,
    FlipRecipient,
    FlipChange,
    Missing,
    OtherProgram,
    NotAdjacent,
    AfterPool,
    LegacyV1Carrier,
}
pub(crate) const OTHER_NOOP: Pubkey = Pubkey::new_from_array([0x91; 32]);
pub(crate) const POOL: Pubkey = Pubkey::new_from_array([0x41; 32]);
pub(crate) const VERIFIER: Pubkey = Pubkey::new_from_array([0x43; 32]);
pub(crate) const MINT: Pubkey = Pubkey::new_from_array([0x42; 32]);
pub(crate) const PAYER: Pubkey = Pubkey::new_from_array([0x48; 32]);
pub(crate) const VCHECK: Pubkey = Pubkey::new_from_array([0x47; 32]);
pub(crate) const PAYOUT: Pubkey = Pubkey::new_from_array([9; 32]);
pub(crate) const DEST: Pubkey = Pubkey::new_from_array([6; 32]);
pub(crate) fn address(p: Pubkey) -> Address {
    Address::new_from_array(p.to_bytes())
}
pub(crate) fn sha(b: &[u8]) -> String {
    format!("{:x}", Sha256::digest(b))
}
pub(crate) fn checked<T, E: std::fmt::Debug>(v: std::result::Result<T, E>) -> Result<T> {
    v.map_err(|e| anyhow!("{e:?}"))
}
pub(crate) fn token_data(mint: Pubkey, authority: Pubkey, amount: u64) -> Vec<u8> {
    let mut d = vec![0; 165];
    d[..32].copy_from_slice(mint.as_ref());
    d[32..64].copy_from_slice(authority.as_ref());
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    d[108] = 1;
    d
}
/// Mint profile of the LiteSVM world (pool-sol-unit): the mint's decimals and whether the vault, destination and fee
/// payout are wrapped-SOL (is_native) token accounts. Token balances are set in value units times the unit
/// `10^(decimals - 3)` (else 1), as the Pool scales them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Profile {
    pub(crate) decimals: u8,
    pub(crate) native: bool,
}
impl Profile {
    pub(crate) fn unit(self) -> u64 {
        10u64.pow(u32::from(self.decimals.saturating_sub(3)))
    }
}
/// The stage-2/6 default: a 6-decimal mint (unit 1,000 since pool-sol-unit), non-native accounts.
pub(crate) const DEFAULT_PROFILE: Profile = Profile { decimals: 6, native: false };
/// Rent-exempt minimum of a 0-byte Pool-owned native vault PDA (890,880 lamports at default Solana rent).
pub(crate) const NATIVE_RENT_MIN: u64 = 890_880;
/// Rent-exempt reserve of a 165-byte token account (used for wSOL decoy accounts).
pub(crate) const NATIVE_RESERVE: u64 = 2_039_280;
/// An outside lamport donation directly to the native vault PDA before the golden run.
pub(crate) const NATIVE_DONATION: u64 = 3_000_017;
/// A token account image; for a native profile is_native = Some(NATIVE_RESERVE).
pub(crate) fn token_data_p(p: Profile, mint: Pubkey, authority: Pubkey, amount: u64) -> Vec<u8> {
    let mut d = token_data(mint, authority, amount);
    if p.native {
        d[109..113].copy_from_slice(&1u32.to_le_bytes());
        d[113..121].copy_from_slice(&NATIVE_RESERVE.to_le_bytes());
    }
    d
}
/// `put` of a token account: a native account holds its rent reserve plus its token amount in lamports.
pub(crate) fn put_token(s: &mut LiteSVM, p: Profile, key: Pubkey, data: Vec<u8>) -> Result<()> {
    if !p.native {
        return put(s, key, LEGACY_SPL_TOKEN_PROGRAM_ID, data);
    }
    let amount = u64::from_le_bytes(data[64..72].try_into().unwrap());
    checked(s.set_account(
        address(key),
        Account {
            lamports: NATIVE_RESERVE + amount,
            data,
            owner: address(LEGACY_SPL_TOKEN_PROGRAM_ID),
            executable: false,
            rent_epoch: 0,
        },
    ))
}
/// Outside lamports to the native vault, then a real SPL Token SyncNative (discriminant 17) in its own transaction.
pub(crate) fn donate_and_sync_native(s: &mut LiteSVM, vault: Pubkey, lamports: u64) -> Result<()> {
    let mut account = s.get_account(&address(vault)).ok_or_else(|| anyhow!("vault missing"))?;
    account.lamports += lamports;
    checked(s.set_account(address(vault), account))?;
    let ix = Instruction {
        program_id: address(LEGACY_SPL_TOKEN_PROGRAM_ID),
        accounts: vec![meta(vault, true)],
        data: vec![17],
    };
    let config = v1::TransactionConfig::empty()
        .with_priority_fee(0)
        .with_compute_unit_limit(200_000)
        .with_loaded_accounts_data_size_limit(8 * 1024 * 1024);
    let message = VersionedMessage::V1(v1::Message::try_compile_with_config(
        &address(PAYER),
        &[ix],
        s.latest_blockhash(),
        config,
    )?);
    let count = message.header().num_required_signatures as usize;
    let mut signature = [0u8; 64];
    signature[..4].copy_from_slice(b"SYNC");
    let tx = VersionedTransaction { signatures: (0..count).map(|_| signature.into()).collect(), message };
    s.send_transaction(tx).map_err(|e| anyhow!("SyncNative: {:?}", e.err))?;
    Ok(())
}
pub(crate) fn put(s: &mut LiteSVM, key: Pubkey, owner: Pubkey, data: Vec<u8>) -> Result<()> {
    checked(s.set_account(
        address(key),
        Account {
            lamports: 1_000_000_000,
            data,
            owner: address(owner),
            executable: false,
            rent_epoch: 0,
        },
    ))
}
fn balance(s: &LiteSVM, p: Pubkey) -> u64 {
    let a = s.get_account(&address(p)).unwrap();
    u64::from_le_bytes(a.data[64..72].try_into().unwrap())
}
pub(crate) fn meta(p: Pubkey, writable: bool) -> AccountMeta {
    if writable {
        AccountMeta::new(address(p), false)
    } else {
        AccountMeta::new_readonly(address(p), false)
    }
}
fn transaction(s: &LiteSVM, ix: Instruction, limit: u32) -> Result<VersionedTransaction> {
    transaction_with(s, ix, limit, CarrierMode::Normal)
}
fn transaction_with(s: &LiteSVM, ix: Instruction, limit: u32, mode: CarrierMode) -> Result<VersionedTransaction> {
    // Identical wallet v1 resource envelope; no extra verifier top-level call.
    let config = v1::TransactionConfig::empty()
        .with_priority_fee(0)
        .with_compute_unit_limit(limit)
        .with_loaded_accounts_data_size_limit(8 * 1024 * 1024)
        .with_heap_size(256 * 1024);
    let (request_bytes, _) = split_pair_forest_terminal_bump_hints_v1(&ix.data)?;
    let request = checked(decode_pool_v1_pair_forest_terminal_request_v1(
        request_bytes,
    ))?;
    let proof = [0x45; 32];
    let is_transfer = matches!(
        request.public,
        PoolV1PairForestTerminalPaymentV1::PrivateTransfer(_)
    );
    let c = if mode == CarrierMode::LegacyV1Carrier {
        let v1_payload = fixture_payload();
        let recipient = is_transfer.then_some(v1_payload);
        checked(carrier::TxV1CiphertextCarrierV2::from_terminal_v2(
            &request, proof, 0, 1, recipient, v1_payload,
        ))?
    } else {
        let mut recipient_payload = fixture_recipient_payload_v2();
        let mut change_payload = fixture_change_payload_v2();
        if mode == CarrierMode::FlipRecipient {
            recipient_payload[100] ^= 1;
        }
        if mode == CarrierMode::FlipChange {
            change_payload[100] ^= 1;
        }
        let recipient = is_transfer.then_some(recipient_payload);
        checked(carrier::TxV1CiphertextCarrierV2::from_terminal_pq_v2(
            &request, proof, 0, 1, recipient, change_payload,
        ))?
    };
    let carrier = checked(carrier::build_tx_v1_ciphertext_carrier_instruction_v2(
        &c, PAYER,
    ))?;
    let carrier = Instruction {
        program_id: address(if mode == CarrierMode::OtherProgram {
            OTHER_NOOP
        } else {
            carrier.program_id
        }),
        accounts: carrier
            .accounts
            .into_iter()
            .map(|m| AccountMeta {
                pubkey: address(m.pubkey),
                is_signer: m.is_signer,
                is_writable: m.is_writable,
            })
            .collect(),
        data: carrier.data,
    };
    let filler = Instruction {
        program_id: address(OTHER_NOOP),
        accounts: vec![],
        data: vec![0],
    };
    let instructions = match mode {
        CarrierMode::Missing => vec![ix],
        CarrierMode::NotAdjacent => vec![carrier, filler, ix],
        CarrierMode::AfterPool => vec![ix, carrier],
        _ => vec![carrier, ix],
    };
    let message = VersionedMessage::V1(v1::Message::try_compile_with_config(
        &address(PAYER),
        &instructions,
        s.latest_blockhash(),
        config,
    )?);
    let count = message.header().num_required_signatures as usize;
    // Distinct deterministic signatures bypass only LiteSVM's signature cache.
    let mut signature = [0u8; 64];
    signature[..4].copy_from_slice(&limit.to_le_bytes());
    signature[4] = mode as u8;
    Ok(VersionedTransaction {
        signatures: (0..count).map(|_| signature.into()).collect(),
        message,
    })
}
fn snapshot(s: &LiteSVM, keys: &[Pubkey]) -> Vec<Option<Account>> {
    keys.iter().map(|k| s.get_account(&address(*k))).collect()
}
pub(crate) struct Fixture {
    pub(crate) images: Vec<stage1::Image>,
    pub(crate) request: PoolV1PairForestTerminalRequestV1,
    pub(crate) expected: Vec<u8>,
    pub(crate) proof_sha: String,
}
fn fixture_from_bytes(statement: &[u8], proof: &[u8], native: bool) -> Result<Fixture> {
    let decoded = checked(decode_pool_v1_pair_forest_terminal_statement_v1(statement))?;
    checked(one_tx::verify(
        decoded.semantic_public(),
        proof,
        LegacyHashFn(HOST_HASH),
        None,
    ))?;
    let (images, request, expected) =
        stage1::images_for_asset(VERIFIER, proof, statement, native).map_err(|e| anyhow!(e))?;
    Ok(Fixture {
        images,
        request: checked(decode_pool_v1_pair_forest_terminal_request_v1(&request))?,
        expected,
        proof_sha: sha(proof),
    })
}
pub(crate) fn fixture(withdrawal: bool, fee: u32, cache: &Path) -> Result<Fixture> {
    fixture_with(withdrawal, fee, cache, false)
}
pub(crate) fn fixture_with(withdrawal: bool, fee: u32, cache: &Path, native: bool) -> Result<Fixture> {
    fs::create_dir_all(cache)?;
    let mut binding = include_bytes!("relayer_stage1.rs").to_vec();
    binding.extend_from_slice(include_bytes!(
        "../../../../../../crates/aspis-prover/src/r0_fixture.rs"
    ));
    binding.extend_from_slice(&stage1::binding("PROFILE_BINDING"));
    binding.extend_from_slice(&stage1::binding("RELEASE_BINDING"));
    let path = cache.join(format!(
        "{}{}-{fee}-{}.bin",
        if withdrawal { "withdrawal" } else { "transfer" },
        if native { "-native" } else { "" },
        sha(&binding)
    ));
    if path.exists() {
        let bytes = fs::read(path)?;
        ensure!(
            bytes.len() > POOL_V1_PAIR_FOREST_TERMINAL_STATEMENT_BYTES,
            "short fixture cache"
        );
        let f = fixture_from_bytes(
            &bytes[..POOL_V1_PAIR_FOREST_TERMINAL_STATEMENT_BYTES],
            &bytes[POOL_V1_PAIR_FOREST_TERMINAL_STATEMENT_BYTES..],
            native,
        )?;
        let (cached_withdrawal, cached_fee) = match f.request.public {
            PoolV1PairForestTerminalPaymentV1::PrivateTransfer(p) => (false, p.fee_amount),
            PoolV1PairForestTerminalPaymentV1::Withdrawal(p) => (true, p.fee_amount),
        };
        ensure!(
            (cached_withdrawal, cached_fee) == (withdrawal, fee),
            "wrong fixture cache"
        );
        eprintln!("native-verified cached fixture");
        return Ok(f);
    }
    let mut f = r0_fixture::prepare_with_delivery(withdrawal, fee, fixture_digest(withdrawal));
    let asset_mint = if native { NATIVE_SOL_ASSET_MINT } else { MINT };
    let master = pool_v1_pair_forest_master_address(&POOL, &asset_mint).0;
    let checkpoint = pool_v1_pair_forest_checkpoint_address(&POOL, &master, 42).0;
    let lane_id = checked(pool_v1_pair_forest_output_lane_v1(f.statement.nullifier()))?;
    let lane = checked(pool_v1_pair_forest_lane_address(&POOL, &master, lane_id))?.0;
    let (common, public) = match &mut f.statement {
        PoolV1PairForestTerminalStatementV1::PrivateTransfer { common, public } => {
            public.pool = master.to_bytes();
            public.anchor_sequence = 42;
            (common, ())
        }
        PoolV1PairForestTerminalStatementV1::Withdrawal { common, public } => {
            public.pool = master.to_bytes();
            public.anchor_sequence = 42;
            (common, ())
        }
    };
    let _ = public;
    common.master_account = master.to_bytes();
    common.checkpoint_account = checkpoint.to_bytes();
    common.selected_lane_account = lane.to_bytes();
    common.checkpoint_sequence = 42;
    common.lane_transition.live_snapshot.pool = master.to_bytes();
    f.compiled.public_statement = f.statement.common().lane_transition;
    let (pinned, _) = checked(prover::prove_masked_fixture(
        f.public(),
        &f.compiled,
        Variant::S2,
        HOST_HASH,
        &[1; 32],
    ))?;
    let hash = LegacyHashFn(HOST_HASH);
    let proof = checked(one_tx::pack(f.public(), &pinned, hash))?;
    checked(one_tx::verify(f.public(), &proof, hash, None))?;
    let statement = checked(encode_pool_v1_pair_forest_terminal_statement_v1(
        &f.statement,
    ))?;
    let mut bytes = statement.to_vec();
    bytes.extend_from_slice(&proof);
    fs::write(path, bytes)?;
    fixture_from_bytes(&statement, &proof, native)
}
pub(crate) fn setup(
    f: &Fixture,
    pool_elf: &[u8],
    verifier_elf: &[u8],
    withdrawal: bool,
    fee: u32,
    before: bool,
    noop: &[u8],
) -> Result<(LiteSVM, Instruction, Vec<Pubkey>)> {
    setup_with(f, pool_elf, verifier_elf, withdrawal, fee, before, noop, DEFAULT_PROFILE)
}
#[allow(clippy::too_many_arguments)]
pub(crate) fn setup_with(
    f: &Fixture,
    pool_elf: &[u8],
    verifier_elf: &[u8],
    withdrawal: bool,
    fee: u32,
    before: bool,
    noop: &[u8],
    profile: Profile,
) -> Result<(LiteSVM, Instruction, Vec<Pubkey>)> {
    let unit = profile.unit();
    let mut s = LiteSVM::new().with_sigverify(false);
    s.warp_to_slot(150);
    checked(s.add_program(
        address(carrier::POOL_V1_TX_V1_CIPHERTEXT_CARRIER_PROGRAM_V2),
        noop,
    ))?;
    checked(s.add_program(address(OTHER_NOOP), noop))?;
    checked(s.add_program(address(POOL), pool_elf))?;
    checked(s.add_program(address(VERIFIER), verifier_elf))?;
    for i in &f.images {
        if i.name != "public" {
            put(&mut s, i.key, i.owner, i.data.clone())?;
        }
    }
    put(&mut s, PAYER, Pubkey::default(), vec![])?;
    put(&mut s, VCHECK, VERIFIER, vec![0; 1768])?;
    let asset_mint = if profile.native { NATIVE_SOL_ASSET_MINT } else { MINT };
    let master = pool_v1_pair_forest_master_address(&POOL, &asset_mint).0;
    let lane_id = checked(pool_v1_pair_forest_output_lane_v1(
        f.request.public.nullifier(),
    ))?;
    let lane = checked(pool_v1_pair_forest_lane_address(&POOL, &master, lane_id))?.0;
    let page = pool_v1_root_page_address(&POOL, &lane, 0).0;
    put(
        &mut s,
        page,
        POOL,
        vec![0; POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES],
    )?;
    let marker = checked(pool_v1_pair_forest_nullifier_marker_address(
        &POOL,
        &master,
        &aspis_statement::encode_digest_canonical(f.request.public.nullifier()),
    ))?
    .0;
    let vault = if profile.native {
        pool_v1_native_vault_address(&POOL, &master).0
    } else {
        pool_v1_vault_token_account_address(&POOL, &master).0
    };
    let authority = pool_v1_vault_authority_address(&POOL, &master).0;
    if profile.native {
        // Pool-owned 0-byte native vault holding rent_min + 1000 units + outside lamport donation.
        checked(s.set_account(
            address(vault),
            Account {
                lamports: NATIVE_RENT_MIN + 1000 * unit + NATIVE_DONATION,
                data: vec![],
                owner: address(POOL),
                executable: false,
                rent_epoch: 0,
            },
        ))?;
        checked(s.set_account(
            address(PAYOUT),
            Account {
                lamports: NATIVE_RENT_MIN + 17 * unit,
                data: vec![],
                owner: address(Pubkey::default()),
                executable: false,
                rent_epoch: 0,
            },
        ))?;
        checked(s.set_account(
            address(DEST),
            Account {
                lamports: NATIVE_RENT_MIN + 23 * unit,
                data: vec![],
                owner: address(Pubkey::default()),
                executable: false,
                rent_epoch: 0,
            },
        ))?;
    } else {
        let mut mint = vec![0; 82];
        mint[36..44].copy_from_slice(&10_000u64.to_le_bytes());
        mint[44] = profile.decimals;
        mint[45] = 1;
        put(&mut s, MINT, LEGACY_SPL_TOKEN_PROGRAM_ID, mint)?;
        put_token(&mut s, profile, vault, token_data_p(profile, MINT, authority, 1000 * unit))?;
        put_token(&mut s, profile, PAYOUT, token_data_p(profile, MINT, PAYER, 17 * unit))?;
        put_token(&mut s, profile, DEST, token_data_p(profile, MINT, PAYER, 23 * unit))?;
        put(&mut s, authority, Pubkey::default(), vec![])?;
    }
    let key = |name| f.images.iter().find(|i| i.name == name).unwrap().key;
    let mut accounts = vec![
        meta(master, false),
        meta(key("pool-checkpoint"), false),
        meta(lane, true),
        meta(page, true),
        meta(marker, true),
        AccountMeta::new(address(PAYER), true),
        meta(Pubkey::default(), false),
        meta(key("registry"), false),
        meta(key("entry"), false),
        meta(VERIFIER, false),
        meta(key("proof"), false),
    ];
    if profile.native {
        if withdrawal {
            accounts.extend([meta(vault, true), meta(DEST, true)]);
        } else if fee > 0 && !before {
            accounts.push(meta(vault, true));
        }
        if fee > 0 && !before {
            accounts.push(meta(PAYOUT, true));
        }
    } else {
        if withdrawal {
            accounts.extend([
                meta(MINT, false),
                meta(vault, true),
                meta(DEST, true),
                meta(authority, false),
                meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false),
            ]);
        } else if fee > 0 && !before {
            accounts.extend([
                meta(MINT, false),
                meta(vault, true),
                meta(authority, false),
                meta(LEGACY_SPL_TOKEN_PROGRAM_ID, false),
            ]);
        }
        if fee > 0 && !before {
            accounts.push(meta(PAYOUT, true));
        }
    }
    accounts.push(meta(VCHECK, false));
    // The Instructions sysvar is the last account: the Pool reads the ASC8 carrier from it.
    accounts.push(meta(solana_program::sysvar::instructions::ID, false));
    let hints = if profile.native {
        pool_v1_pair_forest_native_terminal_bump_hints_v1(
            &POOL,
            &master,
            &lane,
            0,
            withdrawal || (fee > 0 && !before),
        )
    } else {
        pool_v1_pair_forest_terminal_bump_hints_v1(
            &POOL,
            &master,
            &lane,
            0,
            withdrawal || (fee > 0 && !before),
        )
    };
    let body = checked(encode_pool_v1_pair_forest_terminal_request_v1(&f.request))?;
    let ix = Instruction {
        program_id: address(POOL),
        accounts,
        data: encode_pair_forest_terminal_instruction_data_v1(&body, hints),
    };
    let protected = vec![
        master,
        key("pool-checkpoint"),
        lane,
        page,
        marker,
        vault,
        PAYOUT,
        DEST,
        key("registry"),
        key("entry"),
        key("proof"),
        VCHECK,
    ];
    Ok((s, ix, protected))
}
fn main() -> Result<()> {
    ensure!(!cfg!(debug_assertions), "optimized gate required");
    let args: Vec<_> = std::env::args().collect();
    ensure!(
        args.len() == 7 || (args.len()==8 && args[7]=="--cpi-only"),
        "relayer_stage2 <before-pool.so> <after-pool.so> <verifier.so> <noop.so> <fault-token.so> <out.json> [--cpi-only]"
    );
    let before = fs::read(&args[1])?;
    let after = fs::read(&args[2])?;
    let verifier = fs::read(&args[3])?;
    let noop = fs::read(&args[4])?;
    let fault_token = fs::read(&args[5])?;
    ensure!(!Path::new(&args[6]).exists());
    let only_cpi = args.len() == 8;
    let cache = Path::new(&args[6])
        .parent()
        .unwrap()
        .join("stage2-fixtures");
    let mut rows = vec![];
    let mut rejections = vec![];
    for withdrawal in [false, true] {
        for fee in [0, 37] {
            if only_cpi && (!withdrawal || fee != 37) {
                continue;
            }
            eprintln!("fixture withdrawal={withdrawal} fee={fee}");
            let f = fixture(withdrawal, fee, &cache)?;
            // The stage-2b Pool cannot accept the 388-byte request or the sysvar account; its recorded numbers stay in STAGE2B.md.
            for baseline in [false] {
                let (mut s, ix, keys) = setup(
                    &f,
                    if baseline { &before } else { &after },
                    &verifier,
                    withdrawal,
                    fee,
                    baseline,
                    &noop,
                )?;
                let tx = transaction(&s, ix.clone(), 1_400_000)?;
                let wire = wincode::serialize(&tx)?.len();
                ensure!(wire <= 4096);
                let measured = checked(s.send_transaction(tx)).with_context(|| {
                    format!("terminal withdrawal={withdrawal} fee={fee} before={baseline}")
                })?;
                ensure!(measured.return_data.data == f.expected, "wrong ASR8");
                let token_success =
                    format!("Program {} success", address(LEGACY_SPL_TOKEN_PROGRAM_ID));
                let token_calls = measured
                    .logs
                    .iter()
                    .filter(|l| *l == &token_success)
                    .count();
                ensure!(
                    token_calls == usize::from(withdrawal) + usize::from(!baseline && fee > 0),
                    "unexpected number of token CPIs"
                );
                let unit = DEFAULT_PROFILE.unit();
                let paid = if baseline { 0 } else { fee as u64 * unit };
                ensure!(
                    balance(&s, keys[5]) == 1000 * unit - if withdrawal { 250 * unit } else { 0 } - paid,
                    "vault balance"
                );
                ensure!(balance(&s, PAYOUT) == 17 * unit + paid, "payout balance");
                ensure!(
                    balance(&s, DEST) == 23 * unit + if withdrawal { 250 * unit } else { 0 },
                    "withdrawal balance"
                );
                ensure!(s.get_account(&address(keys[4])).is_some(), "missing marker");
                checked(decode_pool_v1_nullifier_marker(
                    &s.get_account(&address(keys[4])).unwrap().data,
                ))?;
                let before_replay = snapshot(&s, &keys);
                let replay = s
                    .send_transaction(transaction(&s, ix, 1_399_999)?)
                    .expect_err("replay accepted");
                ensure!(
                    replay
                        .meta
                        .logs
                        .iter()
                        .any(|l| l.starts_with(&format!("Program {} failed:", address(POOL)))),
                    "replay did not reach Pool: {replay:?}"
                );
                ensure!(
                    snapshot(&s, &keys) == before_replay,
                    "replay changed state or paid twice"
                );
                rows.push(serde_json::json!({"operation":if withdrawal {"withdrawal"} else {"transfer"},"fee":fee,"before":baseline,
                "transaction_cu":measured.compute_units_consumed,"token_cpi_count":token_calls,"transaction_bytes":wire,"proof_sha256":f.proof_sha,
                "vault":balance(&s,keys[5]),"payout":balance(&s,PAYOUT),"destination":balance(&s,DEST),"replay_unchanged":true,"logs":measured.logs}));
                eprintln!(
                    "ok before={baseline} CU={}",
                    measured.compute_units_consumed
                );
            }
            let cases = if fee == 0 {
                vec!["extra_payout"]
            } else {
                let mut v = vec![
                    "wrong_key",
                    "wrong_mint",
                    "wrong_owner",
                    "readonly",
                    "payout_vault",
                    "missing_payout",
                    "insufficient_vault",
                    "payout_overflow",
                    "wrong_token_program",
                    "bad_vault_hint",
                    "proof_failure",
                ];
                if withdrawal {
                    v.push("payout_destination");
                    v.push("fee_cpi_failure");
                }
                v
            };
            // The ASC8 carrier of the same transaction must carry exactly the ciphertexts the proved statement
            // committed to: each substitution is refused by the Pool (real verifier deployed), nothing settles
            // and nothing is paid.
            let mut modes = vec![
                (CarrierMode::FlipChange, "DeliveryDigestMismatch", 0x4153_2039u32),
                (CarrierMode::LegacyV1Carrier, "legacy_v1_carrier_rejected", 0x4153_2038),
                (CarrierMode::Missing, "carrier_missing", 0x4153_2038),
                (CarrierMode::OtherProgram, "carrier_other_program", 0x4153_2038),
                (CarrierMode::NotAdjacent, "carrier_not_adjacent", 0x4153_2038),
                (CarrierMode::AfterPool, "carrier_after_pool", 0x4153_2038),
            ];
            if !withdrawal {
                modes.insert(0, (CarrierMode::FlipRecipient, "DeliveryDigestMismatch", 0x4153_2039));
            }
            for (mode, name, code) in modes {
                if only_cpi {
                    continue;
                }
                let (mut s, ix, keys) = setup(&f, &after, &verifier, withdrawal, fee, false, &noop)?;
                let prior = snapshot(&s, &keys);
                let error = s
                    .send_transaction(transaction_with(&s, ix, 1_400_000, mode)?)
                    .expect_err(name);
                ensure!(
                    format!("{:?}", error.err).contains(&format!("Custom({code})")),
                    "{mode:?}: wrong error {:?}",
                    error.err
                );
                ensure!(snapshot(&s, &keys) == prior, "{mode:?}: failed transaction changed state");
                ensure!(s.get_account(&address(keys[4])).is_none(), "{mode:?}: nullifier recorded");
                let unit = DEFAULT_PROFILE.unit();
                ensure!(balance(&s, PAYOUT) == 17 * unit && balance(&s, DEST) == 23 * unit && balance(&s, keys[5]) == 1000 * unit, "{mode:?}: something was paid");
                ensure!(
                    !error.meta.logs.iter().any(|l| l.starts_with(&format!("Program {} invoke", address(VERIFIER)))),
                    "{mode:?}: the verifier ran before the carrier was refused"
                );
                eprintln!("rejected carrier {mode:?} withdrawal={withdrawal} fee={fee}");
                rejections.push(serde_json::json!({"operation":if withdrawal {"withdrawal"} else {"transfer"},"fee":fee,"case":format!("{mode:?}"),"expected_code":code,"error":format!("{:?}",error.err),"unchanged":true,"nullifier_absent":true,"nothing_paid":true,"verifier_not_invoked":true}));
            }
            for case in cases {
                if only_cpi && case != "fee_cpi_failure" {
                    continue;
                }
                let (mut s, mut ix, keys) =
                    setup(&f, &after, &verifier, withdrawal, fee, false, &noop)?;
                let payout = ix.accounts.len() - 3;
                let limit = 1_400_000;
                match case {
                    "extra_payout" => ix.accounts.insert(payout + 1, meta(PAYOUT, true)),
                    "wrong_key" => {
                        let wrong = Pubkey::new_from_array([0x81; 32]);
                        put(
                            &mut s,
                            wrong,
                            LEGACY_SPL_TOKEN_PROGRAM_ID,
                            token_data(MINT, PAYER, 17),
                        )?;
                        ix.accounts[payout] = meta(wrong, true);
                    }
                    "wrong_mint" => put(
                        &mut s,
                        PAYOUT,
                        LEGACY_SPL_TOKEN_PROGRAM_ID,
                        token_data(Pubkey::new_from_array([0x82; 32]), PAYER, 17),
                    )?,
                    "wrong_owner" => put(
                        &mut s,
                        PAYOUT,
                        Pubkey::default(),
                        token_data(MINT, PAYER, 17),
                    )?,
                    "readonly" => ix.accounts[payout].is_writable = false,
                    "payout_vault" => {
                        ix.accounts[payout] = meta(keys[5], true);
                        ix.data[324..356].copy_from_slice(keys[5].as_ref());
                    }
                    "payout_destination" => {
                        ix.accounts[payout] = meta(DEST, true);
                        ix.data[324..356].copy_from_slice(DEST.as_ref());
                    }
                    "missing_payout" => {
                        ix.accounts.remove(payout);
                    }
                    "insufficient_vault" => {
                        let authority = pool_v1_vault_authority_address(&POOL, &keys[0]).0;
                        put(
                            &mut s,
                            keys[5],
                            LEGACY_SPL_TOKEN_PROGRAM_ID,
                            token_data(
                                MINT,
                                authority,
                                (fee as u64 + if withdrawal { 250 } else { 0 }) * DEFAULT_PROFILE.unit() - 1,
                            ),
                        )?;
                    }
                    "payout_overflow" => put(
                        &mut s,
                        PAYOUT,
                        LEGACY_SPL_TOKEN_PROGRAM_ID,
                        token_data(MINT, PAYER, u64::MAX),
                    )?,
                    "wrong_token_program" => {
                        let t = if withdrawal { 15 } else { 14 };
                        ix.accounts[t] = meta(Pubkey::new_from_array([0x83; 32]), false);
                    }
                    "bad_vault_hint" => {
                        let n = ix.data.len();
                        ix.data[n - 2] ^= 1;
                    }
                    "proof_failure" => {
                        let mut a = s.get_account(&address(keys[10])).unwrap();
                        a.data[688] ^= 1;
                        checked(s.set_account(address(keys[10]), a))?;
                    }
                    "fee_cpi_failure" => {
                        // Deterministic CPI fault injection after a successful withdrawal.
                        // This test alone replaces SPL Token; measured successes keep real SPL.
                        checked(s.add_program(address(LEGACY_SPL_TOKEN_PROGRAM_ID), &fault_token))?;
                    }
                    _ => unreachable!(),
                }
                let prior = snapshot(&s, &keys);
                let error = s
                    .send_transaction(transaction(&s, ix, limit)?)
                    .expect_err(case);
                if case == "fee_cpi_failure" {
                    let token = address(LEGACY_SPL_TOKEN_PROGRAM_ID).to_string();
                    ensure!(
                        error
                            .meta
                            .logs
                            .iter()
                            .filter(|l| *l == &format!("Program {token} success"))
                            .count()
                            == 1,
                        "withdrawal CPI did not succeed before fee fault"
                    );
                    ensure!(
                        error.meta.logs.iter().any(|l| l
                            == &format!("Program {token} failed: custom program error: 0xfee2")),
                        "fee CPI did not return injected error: {error:?}"
                    );
                    ensure!(
                        format!("{:?}", error.err).contains("Custom(65250)"),
                        "Pool did not propagate fee CPI error: {error:?}"
                    );
                }
                ensure!(
                    snapshot(&s, &keys) == prior,
                    "{case}: failed transaction changed state/token accounts/marker"
                );
                ensure!(
                    s.get_account(&address(keys[4])).is_none(),
                    "{case}: nullifier recorded"
                );
                ensure!(
                    error
                        .meta
                        .logs
                        .iter()
                        .any(|l| l.starts_with(&format!("Program {} failed:", address(POOL)))),
                    "{case}: failure did not reach Pool: {:?}",
                    error
                );
                eprintln!("rejected {case} withdrawal={withdrawal} fee={fee}");
                rejections.push(serde_json::json!({"operation":if withdrawal {"withdrawal"} else {"transfer"},"fee":fee,"case":case,"limit":limit,"error":format!("{:?}",error.err),"unchanged":true,"nullifier_absent":true,"logs":error.meta.logs}));
            }
        }
    }
    fs::write(
        &args[6],
        serde_json::to_vec_pretty(
            &serde_json::json!({"before_pool_bytes":before.len(),"before_pool_sha256":sha(&before),"after_pool_bytes":after.len(),"after_pool_sha256":sha(&after),"verifier_bytes":verifier.len(),"verifier_sha256":sha(&verifier),"noop_bytes":noop.len(),"noop_sha256":sha(&noop),"fault_token_bytes":fault_token.len(),"fault_token_sha256":sha(&fault_token),"transaction_version":1,"instructions":"ASC8 then ASQ8 Pool -> verifier + custody","rows":rows,"rejections":rejections}),
        )?,
    )?;
    Ok(())
}
