//! Post-quantum wallet note cryptography for Aspis (STEP 1).
//!
//! - [`xwing`]: X-Wing hybrid KEM (`X25519` + `ML-KEM-768`) per
//!   `draft-connolly-cfrg-xwing-kem-11` over `ml-kem = "=0.3.4"` and
//!   `x25519-dalek = "=3.0.0"`.
//! - [`envelope`]: 1,232-byte recipient X-Wing note envelope and 136-byte
//!   symmetric change-note envelope using RFC 8439 `ChaCha20-Poly1305` and
//!   HKDF-SHA256 bound to the exact v1 144-byte `ASNC` public statement context.
//! - [`kdf`]: Domain-separated Solflare-signature key derivation preserving all
//!   legacy v1 keys unchanged.
//! - [`address`]: Direct 2,011-character alphanumeric PQ payment address
//!   (`aspis1...`), QR-Alphanumeric-ready uppercase form, and 8-character human
//!   fingerprint.
#![forbid(unsafe_code)]

pub mod address;
pub mod envelope;
pub mod kdf;
pub mod xwing;

pub use address::{
    AddressError, PQ_ADDRESS_CHECKSUM_BYTES, PQ_ADDRESS_ENCODED_CHARS,
    PQ_ADDRESS_FINGERPRINT_CHARS, PQ_ADDRESS_OWNER_KEY_BYTES, PQ_ADDRESS_PREFIX,
    PQ_ADDRESS_RAW_BYTES, PQ_ADDRESS_VERSION_V2, PqAddress,
};
pub use envelope::{
    ASC8_V2_HEADER_BYTES, ASC8_V2_TRANSFER_CARRIER_BYTES, ASC8_V2_WITHDRAWAL_CARRIER_BYTES,
    CHANGE_ENVELOPE_BYTES, CHANGE_NOTE_SALT_BYTES, ENVELOPE_KIND_CHANGE_SYMMETRIC,
    ENVELOPE_KIND_RECIPIENT_XWING, EnvelopeError, NOTE_AEAD_CIPHERTEXT_BYTES, NOTE_AEAD_TAG_BYTES,
    NOTE_CONTEXT_BYTES, NOTE_ENVELOPE_HEADER_BYTES, NOTE_ENVELOPE_MAGIC, NOTE_ENVELOPE_VERSION_V2,
    NOTE_PLAINTEXT_BYTES, NoteContext, NoteOpening, RECIPIENT_ENVELOPE_BYTES,
    SIMD_0385_TX_WIRE_LIMIT_BYTES, ScanOutcome, ScanResult, encrypt_change_note,
    encrypt_change_note_with_salt, encrypt_recipient_note, encrypt_recipient_note_with_seed,
    note_matches_spending_key, recompute_note_commitment, scan_change_note,
    scan_change_note_with_outcome, scan_recipient_note, scan_recipient_note_with_outcome,
    validate_change_envelope, validate_recipient_envelope,
};
pub use kdf::{
    AccountSeed, ChangeNoteKey, LEGACY_IDENTITY_KEY_LABEL_V1, LEGACY_VIEWING_KEY_LABEL_V1,
    LegacyWalletKeysV1, PQ_ACCOUNT_KDF_SALT_V2, PQ_CHANGE_KEY_INFO_V2, PQ_XWING_KEY_INFO_V2,
    PqWalletKeys, SOLFLARE_SEED_HKDF_SALT_V1, SOLFLARE_SIGN_MESSAGE_V1,
    derive_account_seed_from_solflare_signature, derive_change_key_from_account_seed,
    derive_legacy_keys_v1_from_account_seed, derive_legacy_solana_seed_from_solflare_signature,
    derive_pq_wallet_keys_from_account_seed, derive_pq_wallet_keys_from_solflare_signature,
    derive_xwing_key_from_account_seed,
};
pub use xwing::{
    XWING_CIPHERTEXT_BYTES, XWING_DRAFT_VERSION, XWING_ENCAP_SEED_BYTES, XWING_HPKE_KEM_ID,
    XWING_LABEL, XWING_MLKEM_CIPHERTEXT_BYTES, XWING_MLKEM_PUBLIC_KEY_BYTES,
    XWING_PUBLIC_KEY_BYTES, XWING_SECRET_KEY_BYTES, XWING_SHARED_SECRET_BYTES,
    XWING_X25519_CIPHERTEXT_BYTES, XWING_X25519_PUBLIC_KEY_BYTES, XWingCiphertext,
    XWingDecapsulationKey, XWingError, XWingPublicKey, XWingSharedSecret,
};
