//! End-to-end integration tests, adversarial framing checks, size table, and
//! release micro-benchmarks for `aspis-pq-notes` (STEP 1).

use std::hint::black_box;
use std::time::Instant;

use aspis_pq_notes::*;

fn canonical_salt(tag: u32) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..8 {
        out[i * 4..(i + 1) * 4].copy_from_slice(&(tag + i as u32 + 17).to_le_bytes());
    }
    out
}

#[test]
fn end_to_end_solflare_payment_and_change_recovery() {
    let alice_sig = [0x1au8; 64];
    let bob_sig = [0x2bu8; 64];

    let alice = derive_pq_wallet_keys_from_solflare_signature(&alice_sig, 0);
    let bob = derive_pq_wallet_keys_from_solflare_signature(&bob_sig, 0);

    // Bob shares his 2,011-char address and 8-char fingerprint out-of-band.
    let bob_addr_text = bob.address().encode();
    let bob_fp = bob.address().fingerprint();
    assert_eq!(bob_addr_text.len(), 2011);
    assert_eq!(bob_fp.len(), 8);

    // Alice pastes Bob's address from a phone message (with auto-cap and line breaks).
    let pasted = format!(
        "  {}{}\n{}\n",
        bob_addr_text[..1].to_ascii_uppercase(),
        &bob_addr_text[1..1000],
        &bob_addr_text[1000..]
    );
    let parsed_bob = PqAddress::decode(&pasted).expect("mobile paste decodes cleanly");
    assert_eq!(parsed_bob.fingerprint(), bob_fp);

    let pool = [0x01u8; 32];
    let domain = [0x02u8; 32];

    // Alice creates recipient note (leaf 10) and symmetric change note (leaf 11).
    let recip_note = NoteOpening::new(*parsed_bob.owner_key(), 50_000, 77, canonical_salt(1)).unwrap();
    let recip_cm = recompute_note_commitment(&recip_note).unwrap();
    let recip_ctx = NoteContext::new(pool, domain, 10, recip_cm).unwrap();
    let recip_ct = encrypt_recipient_note(parsed_bob.xwing_public_key(), &recip_ctx, &recip_note).unwrap();

    let change_note = NoteOpening::new(*alice.owner_key_bytes(), 49_963, 77, canonical_salt(2)).unwrap();
    let change_cm = recompute_note_commitment(&change_note).unwrap();
    let change_ctx = NoteContext::new(pool, domain, 11, change_cm).unwrap();
    let change_ct = encrypt_change_note(alice.change_note_key(), &change_ctx, &change_note).unwrap();

    // Bob scans recipient note -> recovers opening and confirms spend authority.
    let recovered_bob = match scan_recipient_note(bob.xwing_decapsulation_key(), &recip_ctx, &recip_ct).unwrap() {
        ScanResult::RecoveredView(n) => n,
        ScanResult::NotForKey => panic!("Bob must recover recipient note"),
    };
    assert_eq!(recovered_bob.value(), 50_000);
    assert!(note_matches_spending_key(&recovered_bob, &bob.nullifier_key_bytes()).unwrap());
    assert!(!note_matches_spending_key(&recovered_bob, &alice.nullifier_key_bytes()).unwrap());

    // Alice cannot scan Bob's recipient note.
    assert!(matches!(
        scan_recipient_note(alice.xwing_decapsulation_key(), &recip_ctx, &recip_ct).unwrap(),
        ScanResult::NotForKey
    ));

    // Alice recovers her symmetric change note; Bob cannot.
    let recovered_alice = match scan_change_note(alice.change_note_key(), &change_ctx, &change_ct).unwrap() {
        ScanResult::RecoveredView(n) => n,
        ScanResult::NotForKey => panic!("Alice must recover change note"),
    };
    assert_eq!(recovered_alice.value(), 49_963);
    assert!(note_matches_spending_key(&recovered_alice, &alice.nullifier_key_bytes()).unwrap());
    assert!(matches!(
        scan_change_note(bob.change_note_key(), &change_ctx, &change_ct).unwrap(),
        ScanResult::NotForKey
    ));
}

#[test]
fn rejects_malformed_envelopes_and_mismatched_commitments() {
    let bob = derive_pq_wallet_keys_from_solflare_signature(&[0x77; 64], 0);
    let note = NoteOpening::new(*bob.owner_key_bytes(), 1000, 77, canonical_salt(5)).unwrap();
    let cm = recompute_note_commitment(&note).unwrap();
    let ctx = NoteContext::new([0x01; 32], [0x02; 32], 0, cm).unwrap();

    // Mismatched commitment fails closed BEFORE sealing.
    let wrong_note = NoteOpening::new(*bob.owner_key_bytes(), 1001, 77, canonical_salt(5)).unwrap();
    assert_eq!(
        encrypt_recipient_note(bob.address().xwing_public_key(), &ctx, &wrong_note),
        Err(EnvelopeError::CommitmentMismatch)
    );
    assert_eq!(
        encrypt_change_note(bob.change_note_key(), &ctx, &wrong_note),
        Err(EnvelopeError::CommitmentMismatch)
    );

    let recip = encrypt_recipient_note(bob.address().xwing_public_key(), &ctx, &note).unwrap();
    let chg = encrypt_change_note(bob.change_note_key(), &ctx, &note).unwrap();

    // Wrong length
    assert_eq!(validate_recipient_envelope(&recip[..1231]), Err(EnvelopeError::WrongEnvelopeLength));
    assert_eq!(validate_change_envelope(&chg[..135]), Err(EnvelopeError::WrongEnvelopeLength));

    // Wrong magic
    let mut bad = recip;
    bad[0] = b'X';
    assert_eq!(validate_recipient_envelope(&bad), Err(EnvelopeError::WrongEnvelopeMagic));

    // Wrong version
    let mut bad = recip;
    bad[4] = 1;
    assert_eq!(validate_recipient_envelope(&bad), Err(EnvelopeError::WrongEnvelopeVersion));

    // Wrong kind (swapped recipient/change kind)
    let mut bad = recip;
    bad[5] = ENVELOPE_KIND_CHANGE_SYMMETRIC;
    assert_eq!(validate_recipient_envelope(&bad), Err(EnvelopeError::WrongEnvelopeKind));

    // Wrong KEM ID
    let mut bad = recip;
    bad[6] = 0x00;
    assert_eq!(validate_recipient_envelope(&bad), Err(EnvelopeError::WrongCipherSuite));

    // Wrong AEAD ciphertext length field
    let mut bad = recip;
    bad[13] = 95;
    assert_eq!(validate_recipient_envelope(&bad), Err(EnvelopeError::WrongCiphertextLength));

    // Non-zero reserved byte
    let mut bad = recip;
    bad[14] = 0x01;
    assert_eq!(validate_recipient_envelope(&bad), Err(EnvelopeError::NonZeroReserved));

    // Cross-feeding recipient envelope into change scanner fails on length/kind.
    assert_eq!(
        scan_change_note(bob.change_note_key(), &ctx, &recip).unwrap_err(),
        EnvelopeError::WrongEnvelopeLength
    );
}

#[test]
fn size_table_and_timing_report() {
    let bob = derive_pq_wallet_keys_from_solflare_signature(&[0x88; 64], 0);
    let other = derive_pq_wallet_keys_from_solflare_signature(&[0x99; 64], 0);
    let note = NoteOpening::new(*bob.owner_key_bytes(), 42_000, 77, canonical_salt(99)).unwrap();
    let cm = recompute_note_commitment(&note).unwrap();
    let ctx = NoteContext::new([0x01; 32], [0x02; 32], 12, cm).unwrap();
    let recip = encrypt_recipient_note(bob.address().xwing_public_key(), &ctx, &note).unwrap();
    let chg = encrypt_change_note(bob.change_note_key(), &ctx, &note).unwrap();

    // Quick release micro-benchmarks (500 iters for KEM, 5000 for symmetric).
    let iters_kem = 500usize;
    let t0 = Instant::now();
    for _ in 0..iters_kem {
        let _ = black_box(encrypt_recipient_note(
            black_box(bob.address().xwing_public_key()),
            black_box(&ctx),
            black_box(&note),
        ));
    }
    let recip_enc_us = t0.elapsed().as_secs_f64() * 1e6 / iters_kem as f64;

    let t1 = Instant::now();
    for _ in 0..iters_kem {
        let _ = black_box(scan_recipient_note(
            black_box(other.xwing_decapsulation_key()),
            black_box(&ctx),
            black_box(&recip),
        ));
    }
    let recip_scan_miss_us = t1.elapsed().as_secs_f64() * 1e6 / iters_kem as f64;

    let iters_sym = 5000usize;
    let t2 = Instant::now();
    for _ in 0..iters_sym {
        let _ = black_box(scan_change_note(
            black_box(other.change_note_key()),
            black_box(&ctx),
            black_box(&chg),
        ));
    }
    let chg_scan_miss_us = t2.elapsed().as_secs_f64() * 1e6 / iters_sym as f64;

    println!("=== ASPIS-PQ-NOTES STEP 1 SIZE & TIMING TABLE ===");
    println!("X-Wing draft:             {XWING_DRAFT_VERSION} (KEM ID 0x{XWING_HPKE_KEM_ID:04x})");
    println!("X-Wing secret seed:       {XWING_SECRET_KEY_BYTES} B");
    println!("X-Wing public key:        {XWING_PUBLIC_KEY_BYTES} B (ML-KEM-768 {XWING_MLKEM_PUBLIC_KEY_BYTES} B + X25519 {XWING_X25519_PUBLIC_KEY_BYTES} B)");
    println!("X-Wing ciphertext:        {XWING_CIPHERTEXT_BYTES} B (ML-KEM-768 {XWING_MLKEM_CIPHERTEXT_BYTES} B + X25519 {XWING_X25519_CIPHERTEXT_BYTES} B)");
    println!("Recipient envelope:       {RECIPIENT_ENVELOPE_BYTES} B (16 B hdr + 1,120 B ct + 96 B AEAD)");
    println!("Symmetric change env:     {CHANGE_ENVELOPE_BYTES} B (16 B hdr + 24 B salt + 96 B AEAD)");
    println!("ASC8 v2 transfer carrier: {ASC8_V2_TRANSFER_CARRIER_BYTES} B (208 B hdr + 1,232 B + 136 B)");
    println!("ASC8 v2 withdraw carrier: {ASC8_V2_WITHDRAWAL_CARRIER_BYTES} B (208 B hdr + 136 B)");
    println!("PQ address raw bytes:     {PQ_ADDRESS_RAW_BYTES} B (1 B ver + 32 B owner + 1,216 B pk + 4 B csum)");
    println!("PQ address text chars:    {PQ_ADDRESS_ENCODED_CHARS} chars (aspis1..., QR v29-L / v34-M alphanumeric)");
    println!("PQ address fingerprint:   {PQ_ADDRESS_FINGERPRINT_CHARS} chars (e.g. {})", bob.address().fingerprint_grouped());
    println!("Recipient encrypt:        {recip_enc_us:.2} us/op");
    println!("Recipient scan (miss):    {recip_scan_miss_us:.2} us/op");
    println!("Change scan (miss):       {chg_scan_miss_us:.2} us/op");
}

/// Exact SIMD-0385 v1 settlement transaction wire measurement using the same
/// `solana-message` / `solana-transaction` / `wincode` serializer as `aspis-wallet`.
#[test]
fn measure_heaviest_settlement_transaction_wire_sizes() {
    use solana_address::Address;
    use solana_hash::Hash;
    use solana_instruction::{AccountMeta, Instruction};
    use solana_message::{VersionedMessage, v1};
    use solana_signature::Signature;
    use solana_transaction::versioned::VersionedTransaction;

    // Exact ASQ8 v2 terminal instruction data size = 388 B request + 4 B bump hints = 392 B.
    const ASQ8_TERMINAL_IX_DATA_BYTES: usize = 392;
    const NOOP_PROGRAM_BYTES: [u8; 32] = [
        11, 188, 15, 192, 187, 71, 202, 47, 116, 196, 17, 46, 148, 171, 19, 207, 163, 198, 52, 229,
        220, 23, 234, 203, 3, 205, 26, 35, 205, 126, 120, 124,
    ];

    let measure_tx = |label: &str,
                      withdrawal: bool,
                      rollover: bool,
                      fee: bool,
                      carrier_data: Vec<u8>|
     -> (usize, usize) {
        let mut next_id = 1u8;
        let mut key = || -> Address {
            let mut b = [0u8; 32];
            b[0] = next_id;
            b[31] = next_id.wrapping_mul(7);
            next_id += 1;
            Address::from(b)
        };
        let pool_prog = key();
        let payer = key();
        let noop_prog = Address::from(NOOP_PROGRAM_BYTES);
        let ro = |a: Address| AccountMeta::new_readonly(a, false);
        let rw = |a: Address| AccountMeta::new(a, false);

        // Exact account list of `build_terminal_ix_direct` / `crates/aspis-wallet/src/terminal.rs`:
        // master, checkpoint, lane, current_page, [next_page if rollover],
        // marker, payer (signer+rw), system_prog, registry_pda0, registry_pda1,
        // verifier_prog, used_key,
        // [if withdrawal: mint, vault_ta, dest_ta, vault_auth, token_prog],
        // [if !withdrawal && fee: mint, vault_ta, vault_auth, token_prog],
        // [if fee: fee_payout_ta],
        // verifier_checkpoint, sysvar_instructions.
        let mut accounts = vec![ro(key()), ro(key()), rw(key()), if rollover { ro(key()) } else { rw(key()) }];
        if rollover {
            accounts.push(rw(key()));
        }
        accounts.extend([
            rw(key()),
            AccountMeta::new(payer, true),
            ro(Address::from([0u8; 32])),
            ro(key()),
            ro(key()),
            ro(key()),
            ro(key()),
        ]);
        if withdrawal {
            accounts.extend([ro(key()), rw(key()), rw(key()), ro(key()), ro(key())]);
        } else if fee {
            accounts.extend([ro(key()), rw(key()), ro(key()), ro(key())]);
        }
        if fee {
            accounts.push(rw(key()));
        }
        accounts.push(ro(key())); // verifier_checkpoint
        accounts.push(ro(key())); // sysvar::instructions

        let noop_ix = Instruction {
            program_id: noop_prog,
            accounts: vec![AccountMeta::new_readonly(payer, true)],
            data: carrier_data,
        };
        let term_ix = Instruction {
            program_id: pool_prog,
            accounts,
            data: vec![0x41u8; ASQ8_TERMINAL_IX_DATA_BYTES],
        };

        let config = v1::TransactionConfig::empty()
            .with_priority_fee(0)
            .with_compute_unit_limit(1_400_000)
            .with_loaded_accounts_data_size_limit(8 * 1024 * 1024)
            .with_heap_size(256 * 1024);
        let msg = v1::Message::try_compile_with_config(
            &payer,
            &[noop_ix, term_ix],
            Hash::new_from_array([0x12u8; 32]),
            config,
        )
        .expect("v1 message compile");
        let num_keys = msg.account_keys.len();
        let tx = VersionedTransaction {
            signatures: vec![Signature::from([0x33u8; 64])],
            message: VersionedMessage::V1(msg),
        };
        tx.sanitize().expect("tx sanitize");
        let wire = wincode::serialize(&tx).expect("wincode serialize");
        let headroom = SIMD_0385_TX_WIRE_LIMIT_BYTES as isize - wire.len() as isize;
        println!(
            "WIRE | {:<46} | keys={:2} | wire={:4} B | headroom={:+5} B",
            label,
            num_keys,
            wire.len(),
            headroom
        );
        (wire.len(), num_keys)
    };

    // Build real encrypted PQ envelopes from `aspis-pq-notes`.
    let alice = derive_pq_wallet_keys_from_solflare_signature(&[0x1au8; 64], 0);
    let bob = derive_pq_wallet_keys_from_solflare_signature(&[0x2bu8; 64], 0);
    let recip_note = NoteOpening::new(*bob.owner_key_bytes(), 50_000, 77, canonical_salt(1)).unwrap();
    let recip_ctx = NoteContext::new([0x01; 32], [0x02; 32], 510, recompute_note_commitment(&recip_note).unwrap()).unwrap();
    let recip_env = encrypt_recipient_note(bob.address().xwing_public_key(), &recip_ctx, &recip_note).unwrap();

    let chg_note = NoteOpening::new(*alice.owner_key_bytes(), 49_963, 77, canonical_salt(2)).unwrap();
    let chg_ctx = NoteContext::new([0x01; 32], [0x02; 32], 511, recompute_note_commitment(&chg_note).unwrap()).unwrap();
    let chg_env = encrypt_change_note(alice.change_note_key(), &chg_ctx, &chg_note).unwrap();

    // Assemble exact ASC8 v2 transfer (208 + 1,232 + 136 = 1,576 B) and withdrawal (208 + 136 = 344 B) carriers.
    let mut transfer_carrier = vec![0u8; ASC8_V2_HEADER_BYTES];
    transfer_carrier[..4].copy_from_slice(b"ASC8");
    transfer_carrier[4] = 2; // carrier version 2
    transfer_carrier[5] = 1; // PrivateTransfer
    transfer_carrier[6] = 0x02; // scheme_id: X-Wing + SymChange
    transfer_carrier.extend_from_slice(&recip_env);
    transfer_carrier.extend_from_slice(&chg_env);
    assert_eq!(transfer_carrier.len(), ASC8_V2_TRANSFER_CARRIER_BYTES);

    let mut withdrawal_carrier = vec![0u8; ASC8_V2_HEADER_BYTES];
    withdrawal_carrier[..4].copy_from_slice(b"ASC8");
    withdrawal_carrier[4] = 2;
    withdrawal_carrier[5] = 2; // Withdrawal
    withdrawal_carrier[6] = 0x02;
    withdrawal_carrier.extend_from_slice(&chg_env);
    assert_eq!(withdrawal_carrier.len(), ASC8_V2_WITHDRAWAL_CARRIER_BYTES);

    // Verify baselines match PQ-NOTES-DESIGN.md §2 and STAGE5.md to the exact byte!
    let (v1_t_same, k) = measure_tx("v1 Transfer   (same-page, fee, 496 B)", false, false, true, vec![0; 496]);
    assert_eq!((v1_t_same, k), (1681, 20));
    let (v1_t_roll, k) = measure_tx("v1 Transfer   (rollover,  fee, 496 B)", false, true, true, vec![0; 496]);
    assert_eq!((v1_t_roll, k), (1714, 21));
    let (v1_w_same, k) = measure_tx("v1 Withdrawal (same-page, fee, 496 B)", true, false, true, vec![0; 496]);
    assert_eq!((v1_w_same, k), (1714, 21));
    let (v1_w_roll, k) = measure_tx("v1 Withdrawal (rollover,  fee, 496 B)", true, true, true, vec![0; 496]);
    assert_eq!((v1_w_roll, k), (1747, 22));

    // Measure new PQ v2 settlement transactions with real `aspis-pq-notes` envelopes!
    let (v2_t_same, k) = measure_tx("v2 PQ Transfer   (same-page, fee, 1576 B)", false, false, true, transfer_carrier.clone());
    assert_eq!((v2_t_same, k), (2761, 20));
    let (v2_t_roll, k) = measure_tx("v2 PQ Transfer   (rollover,  fee, 1576 B)", false, true, true, transfer_carrier);
    assert_eq!((v2_t_roll, k), (2794, 21));
    assert!(v2_t_roll < SIMD_0385_TX_WIRE_LIMIT_BYTES);

    let (v2_w_same, k) = measure_tx("v2 PQ Withdrawal (same-page, fee, 344 B)", true, false, true, withdrawal_carrier.clone());
    assert_eq!((v2_w_same, k), (1562, 21));
    let (v2_w_roll, k) = measure_tx("v2 PQ Withdrawal (rollover,  fee, 344 B)", true, true, true, withdrawal_carrier);
    assert_eq!((v2_w_roll, k), (1595, 22));
    assert!(v2_w_roll < SIMD_0385_TX_WIRE_LIMIT_BYTES);
}
