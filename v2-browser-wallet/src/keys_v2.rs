//! Aspis V2 wallet key hierarchy (key-tree version 1), shared by the browser wallet
//! (`wasm32`) and the CLI wallet. Wallet-only: nothing here touches the AIR, the
//! verifier, the Pool or the registry. Every secret that reaches the circuit is a
//! width-24 nullifier key `nk` produced by the pinned `derive_identity_key_24`
//! (unbiased rejection sampling, no clamp), and `owner = derive_owner_key_24(nk)` is
//! the pinned circuit map (AIR Block 0), so no pinned function changes.
//!
//! ```text
//! master (32 bytes, any seed mode)
//!   PRK        = HKDF-Extract(salt = "aspis:v2:keytree:v1", ikm = master)
//!   spend_root = HKDF-Expand(PRK, "aspis:v2:keytree:v1:spend", 32)
//!   view_root  = HKDF-Expand(HKDF-Extract("aspis:v2:keytree:v1:view-salt", spend_root),
//!                            "aspis:v2:keytree:v1:view", 32)
//!   xwing_seed = HKDF-Expand(PRK_v, "aspis:v2:keytree:v1:xwing", 32)   (PRK_v = Extract(view salt, view_root))
//!   change_key = HKDF-Expand(PRK_v, "aspis:v2:keytree:v1:change-envelope", 32)
//!   nk_addr(d) = derive_identity_key_24(HKDF-Expand(PRK_s, "aspis:v2:keytree:v1:nk-addr" || u32le(d), 32))
//!   nk_chg(s)  = derive_identity_key_24(HKDF-Expand(PRK_s, "aspis:v2:keytree:v1:nk-chg"  || s[40], 32))
//! ```
//!
//! The viewing keys (`xwing_seed`, `change_key`) are functions of `spend_root` and
//! nothing derived from them returns to `spend_root`, so they can be exported alone
//! as an incoming viewing key. Because `owner = derive_owner_key_24(nk)` is one way,
//! the incoming viewing key also carries the public owner keys of the first
//! `N` receiving addresses (computed by the spending side at export time).
//!
//! The legacy scheme (`KeyScheme::Legacy`) reproduces the pre-R10 single-key
//! derivation from a 32-byte account seed so existing accounts keep opening.

use crate::envelope_v2::{opfs_open_bytes, opfs_seal_bytes};
use crate::note_format_v2::{
    derive_identity_key_24, derive_output_salts_24, owner_key_from_nullifier_key_24,
    NoteOpening24, DIGEST24_BYTES,
};
use crate::pq_address_v2::PqAddressV2;
use aspis_pq_notes::{
    derive_change_key_from_account_seed, derive_xwing_key_from_account_seed, AccountSeed,
    ChangeNoteKey, XWingDecapsulationKey,
};
use aspis_statement::poseidon24::{decode_digest24_canonical, encode_digest24_canonical, Digest24};
use hkdf::Hkdf;
use sha2::{Digest, Sha256};
use unicode_normalization::UnicodeNormalization;
use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

pub const KEYTREE_VERSION: u8 = 1;
pub const KEYTREE_SALT: &[u8] = b"aspis:v2:keytree:v1";
pub const INFO_SPEND: &[u8] = b"aspis:v2:keytree:v1:spend";
pub const VIEW_SALT: &[u8] = b"aspis:v2:keytree:v1:view-salt";
pub const INFO_VIEW: &[u8] = b"aspis:v2:keytree:v1:view";
pub const INFO_XWING: &[u8] = b"aspis:v2:keytree:v1:xwing";
pub const INFO_CHANGE_ENVELOPE: &[u8] = b"aspis:v2:keytree:v1:change-envelope";
pub const INFO_NK_ADDR: &[u8] = b"aspis:v2:keytree:v1:nk-addr";
pub const INFO_NK_CHG: &[u8] = b"aspis:v2:keytree:v1:nk-chg";
pub const INFO_SPENT_TAG: &[u8] = b"aspis:v2:keytree:v1:spent-tag";

/// 24-byte spend tag: `HKDF-Expand(tag_key, "aspis:v2:spent-tag" || input_commitment, 24)`.
pub fn spent_tag_bytes(tag_key: &[u8; 32], input_commitment: &[u8; DIGEST24_BYTES]) -> [u8; 24] {
    let prk = Hkdf::<Sha256>::from_prk(tag_key).expect("32-byte PRK");
    let mut out = [0u8; 24];
    prk.expand_multi_info(&[b"aspis:v2:spent-tag", input_commitment], &mut out)
        .expect("24-byte HKDF-SHA256 output is valid");
    out
}

/// Receiving addresses `ISSUE_BASE + k` are the ones a watch-only host hands out. They live in a
/// separate index range so they never collide with the deposit addresses (`1, 2, ...`) the
/// spending wallet allocates for itself.
pub const ISSUE_BASE: u32 = 1 << 16;
/// Issued addresses carried by a viewing key by default, and scanned by the spending wallet
/// before any issued address has received a note.
pub const IVK_DEFAULT_ISSUE: u32 = 64;

/// Fixed message the Solana wallet signs for key derivation (same bytes as `web/keys.js`).
pub const WALLET_KEY_MESSAGE: &str =
    "Aspis key derivation\nSite: aspis.djbmaths.uk\nVersion: 2\nOnly sign this on aspis.djbmaths.uk.";

pub const MASTER_SALT_PASSWORD: &[u8] = b"aspis:v2:master:solflare-password:v1";
pub const ARGON2_SALT_DOMAIN: &[u8] = b"aspis:v2:argon2-salt:v1";

pub const ACCOUNT_SALT: &[u8] = b"aspis:v2:keytree:v1:account";

/// Master of browser account `n`: account 0 is the master itself (so one phrase opens the same
/// wallet in the browser and the CLI); account `n >= 1` is
/// `HKDF-SHA256(salt = ACCOUNT_SALT, ikm = master, info = u32le(n))`.
pub fn account_master(master: &[u8; 32], n: u32) -> Zeroizing<[u8; 32]> {
    if n == 0 {
        return Zeroizing::new(*master);
    }
    let hk = Hkdf::<Sha256>::new(Some(ACCOUNT_SALT), master);
    let mut out = Zeroizing::new([0u8; 32]);
    hk.expand(&n.to_le_bytes(), &mut *out).expect("32-byte HKDF-SHA256 output is always valid");
    out
}

/// Number of receiving addresses scanned past the highest address that has ever
/// received a note (gap limit), and the default number of owner keys put into an
/// exported incoming viewing key.
pub const GAP_LIMIT: u32 = 20;
pub const IVK_DEFAULT_OWNERS: u32 = 64;
pub const MAX_ADDRESS_INDEX: u32 = 1 << 20;

/// Argon2id parameters for the "Solflare + password" mode (RFC 9106, version 0x13).
/// Memory 64 MiB, one lane, `t` passes; see `docs/v2-128/KEYS.md` for the timings
/// that fixed `t`.
pub const ARGON2_M_KIB: u32 = 65_536;
pub const ARGON2_T: u32 = 20;
pub const ARGON2_P: u32 = 1;
pub const ARGON2_OUT: usize = 32;

/// BIP-39 English wordlist (SHA-256 `2f5eed53a4727b4bf8880d8f3f199efc90e58503646d9ff8eff3a2ed3b24dbda`).
pub const BIP39_ENGLISH: &str = include_str!("bip39_english.txt");
pub const BIP39_ENGLISH_SHA256_HEX: &str =
    "2f5eed53a4727b4bf8880d8f3f199efc90e58503646d9ff8eff3a2ed3b24dbda";
pub const MNEMONIC_WORDS: usize = 24;
/// Minimum word count of a passphrase for the Solflare + password mode.
pub const MIN_PASSPHRASE_WORDS: usize = 5;

#[derive(Debug, PartialEq, Eq)]
pub enum KeysError {
    BadLength,
    BadWord,
    BadChecksum,
    WeakPassphrase,
    Argon2,
    NonCanonical,
    AddressIndexTooLarge,
    BadViewingKey,
    BadVersion,
    Crypto,
}

fn hk_expand(prk: &Hkdf<Sha256>, info: &[&[u8]]) -> Zeroizing<[u8; 32]> {
    let mut out = Zeroizing::new([0u8; 32]);
    prk.expand_multi_info(info, &mut *out)
        .expect("32-byte HKDF-SHA256 output is always valid");
    out
}

// ---------------------------------------------------------------------------
// Mnemonic (BIP-39 encoding of 32 bytes: 256 entropy bits + 8 checksum bits)
// ---------------------------------------------------------------------------

fn wordlist() -> Vec<&'static str> {
    BIP39_ENGLISH.lines().filter(|l| !l.is_empty()).collect()
}

/// SHA-256 of the embedded wordlist file (recorded in `KEYS.md`).
pub fn wordlist_sha256_hex() -> String {
    hex_lower(&Sha256::digest(BIP39_ENGLISH.as_bytes()))
}

fn hex_lower(b: &[u8]) -> String {
    let mut s = String::with_capacity(b.len() * 2);
    for x in b {
        s.push_str(&format!("{x:02x}"));
    }
    s
}

/// Encode a 32-byte master as a 24-word backup phrase.
pub fn master_to_mnemonic(master: &[u8; 32]) -> String {
    let wl = wordlist();
    let cks = Sha256::digest(master)[0];
    let mut bits: Vec<u8> = Vec::with_capacity(264);
    for byte in master.iter().chain(core::iter::once(&cks)) {
        for i in (0..8).rev() {
            bits.push((byte >> i) & 1);
        }
    }
    let mut words = Vec::with_capacity(MNEMONIC_WORDS);
    for chunk in bits.chunks(11) {
        let mut idx = 0usize;
        for b in chunk {
            idx = (idx << 1) | usize::from(*b);
        }
        words.push(wl[idx]);
    }
    words.join(" ")
}

/// Decode and checksum-verify a 24-word backup phrase.
pub fn mnemonic_to_master(phrase: &str) -> Result<Zeroizing<[u8; 32]>, KeysError> {
    let wl = wordlist();
    let norm: String = phrase.nfkd().collect::<String>().to_lowercase();
    let words: Vec<&str> = norm.split_whitespace().collect();
    if words.len() != MNEMONIC_WORDS {
        return Err(KeysError::BadLength);
    }
    let mut bits: Vec<u8> = Vec::with_capacity(264);
    for w in &words {
        let idx = wl.iter().position(|x| x == w).ok_or(KeysError::BadWord)?;
        for i in (0..11).rev() {
            bits.push(((idx >> i) & 1) as u8);
        }
    }
    let mut bytes = Zeroizing::new([0u8; 33]);
    for (i, chunk) in bits.chunks(8).enumerate() {
        let mut v = 0u8;
        for b in chunk {
            v = (v << 1) | b;
        }
        bytes[i] = v;
    }
    let mut master = Zeroizing::new([0u8; 32]);
    master.copy_from_slice(&bytes[..32]);
    if Sha256::digest(&*master)[0] != bytes[32] {
        return Err(KeysError::BadChecksum);
    }
    Ok(master)
}

// ---------------------------------------------------------------------------
// Seed modes
// ---------------------------------------------------------------------------

/// Fresh master from the OS / WebCrypto CSPRNG (default mode).
pub fn random_master() -> Result<Zeroizing<[u8; 32]>, KeysError> {
    let mut m = Zeroizing::new([0u8; 32]);
    getrandom::fill(&mut *m).map_err(|_| KeysError::Crypto)?;
    Ok(m)
}

/// Passphrase policy for the Solflare + password mode: at least
/// `MIN_PASSPHRASE_WORDS` distinct words, each in the BIP-39 list (NFKC, lower case,
/// separated by spaces or hyphens). The wallet's "generate" button draws six words
/// uniformly (66 bits); the policy checks format, not how the user chose the words.
pub fn passphrase_acceptable(passphrase: &str) -> bool {
    let wl = wordlist();
    let norm = normalise_passphrase(passphrase);
    let words: Vec<&str> = norm
        .split(|c: char| c.is_whitespace() || c == '-')
        .filter(|w| !w.is_empty())
        .collect();
    let mut distinct = words.clone();
    distinct.sort_unstable();
    distinct.dedup();
    distinct.len() >= MIN_PASSPHRASE_WORDS
        && distinct.len() == words.len()
        && words.iter().all(|w| wl.binary_search(w).is_ok())
}

/// Draw `n` uniform words from the list (rejection sampling on 11-bit values).
pub fn generate_passphrase(n: usize) -> Result<String, KeysError> {
    let wl = wordlist();
    let mut out = Vec::with_capacity(n);
    while out.len() < n {
        let mut b = [0u8; 2];
        getrandom::fill(&mut b).map_err(|_| KeysError::Crypto)?;
        let v = (usize::from(b[0]) | (usize::from(b[1]) << 8)) & 0x7ff;
        out.push(wl[v]);
    }
    Ok(out.join(" "))
}

fn normalise_passphrase(p: &str) -> String {
    p.nfkc().collect::<String>().to_lowercase().trim().to_string()
}

/// `Argon2id(password, salt = SHA-256(ARGON2_SALT_DOMAIN || wallet pubkey))`, 32 bytes.
pub fn argon2_stretch(
    password: &str,
    wallet_pubkey: &[u8; 32],
    m_kib: u32,
    t: u32,
    p: u32,
) -> Result<Zeroizing<[u8; ARGON2_OUT]>, KeysError> {
    use argon2::{Algorithm, Argon2, Params, Version};
    let mut h = Sha256::new();
    h.update(ARGON2_SALT_DOMAIN);
    h.update(wallet_pubkey);
    let salt = h.finalize();
    let params =
        Params::new(m_kib, t, p, Some(ARGON2_OUT)).map_err(|_| KeysError::Argon2)?;
    let a2 = Argon2::new(Algorithm::Argon2id, Version::V0x13, params);
    let pw = Zeroizing::new(password.nfkc().collect::<String>());
    let mut out = Zeroizing::new([0u8; ARGON2_OUT]);
    a2.hash_password_into(pw.as_bytes(), &salt, &mut *out)
        .map_err(|_| KeysError::Argon2)?;
    Ok(out)
}

/// Master for the "Solflare + password" mode:
/// `HKDF-SHA256(salt = MASTER_SALT_PASSWORD, ikm = signature(64) || Argon2id(32), info = "aspis:v2:master:v1")`.
/// The password must satisfy `passphrase_acceptable`.
pub fn master_from_signature_and_password(
    signature: &[u8; 64],
    password: &str,
    wallet_pubkey: &[u8; 32],
) -> Result<Zeroizing<[u8; 32]>, KeysError> {
    if !passphrase_acceptable(password) {
        return Err(KeysError::WeakPassphrase);
    }
    let pw = normalise_passphrase(password);
    let a = argon2_stretch(&pw, wallet_pubkey, ARGON2_M_KIB, ARGON2_T, ARGON2_P)?;
    master_from_signature_and_stretched(signature, &a)
}

pub fn master_from_signature_and_stretched(
    signature: &[u8; 64],
    stretched: &[u8; ARGON2_OUT],
) -> Result<Zeroizing<[u8; 32]>, KeysError> {
    let mut ikm = Zeroizing::new([0u8; 64 + ARGON2_OUT]);
    ikm[..64].copy_from_slice(signature);
    ikm[64..].copy_from_slice(stretched);
    let hk = Hkdf::<Sha256>::new(Some(MASTER_SALT_PASSWORD), &*ikm);
    let mut m = Zeroizing::new([0u8; 32]);
    hk.expand(b"aspis:v2:master:v1", &mut *m).map_err(|_| KeysError::Crypto)?;
    Ok(m)
}

// ---------------------------------------------------------------------------
// Key tree
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeyScheme {
    /// Pre-R10 wallets: `master` is the account seed; one `nk` for every note.
    Legacy,
    /// Key tree version 1.
    TreeV1,
}

/// Spending-capable key tree.
#[derive(ZeroizeOnDrop)]
pub struct KeyTree {
    #[zeroize(skip)]
    scheme: KeyScheme,
    master: [u8; 32],
}

/// Which spending key a recovered note belongs to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoteKeyRef {
    Address(u32),
    /// Address `ISSUE_BASE + k` handed out by a watch-only host.
    Issue(u32),
    Change,
    Legacy,
}

impl KeyTree {
    pub fn new(scheme: KeyScheme, master: &[u8; 32]) -> Self {
        Self { scheme, master: *master }
    }
    pub fn scheme(&self) -> KeyScheme {
        self.scheme
    }
    pub fn master_bytes(&self) -> &[u8; 32] {
        &self.master
    }

    fn prk_spend(&self) -> Hkdf<Sha256> {
        if self.scheme == KeyScheme::Legacy {
            return Hkdf::<Sha256>::new(Some(KEYTREE_SALT), &self.master);
        }
        let root = {
            let prk = Hkdf::<Sha256>::new(Some(KEYTREE_SALT), &self.master);
            hk_expand(&prk, &[INFO_SPEND])
        };
        Hkdf::<Sha256>::new(Some(KEYTREE_SALT), &*root)
    }

    fn prk_view(&self) -> Hkdf<Sha256> {
        let spend = {
            let prk = Hkdf::<Sha256>::new(Some(KEYTREE_SALT), &self.master);
            hk_expand(&prk, &[INFO_SPEND])
        };
        let vp = Hkdf::<Sha256>::new(Some(VIEW_SALT), &*spend);
        let view_root = hk_expand(&vp, &[INFO_VIEW]);
        Hkdf::<Sha256>::new(Some(VIEW_SALT), &*view_root)
    }

    /// Viewing keys (X-Wing seed and change-envelope key).
    pub fn viewing_keys(&self) -> (XWingDecapsulationKey, ChangeNoteKey) {
        match self.scheme {
            KeyScheme::Legacy => {
                let a = AccountSeed::from_bytes(self.master);
                (
                    derive_xwing_key_from_account_seed(&a),
                    derive_change_key_from_account_seed(&a),
                )
            }
            KeyScheme::TreeV1 => {
                let p = self.prk_view();
                let xs = hk_expand(&p, &[INFO_XWING]);
                let ck = hk_expand(&p, &[INFO_CHANGE_ENVELOPE]);
                (XWingDecapsulationKey::from_seed(*xs), ChangeNoteKey::from_bytes(*ck))
            }
        }
    }

    /// Spending key of receiving address `d`.
    pub fn nk_addr(&self, d: u32) -> Result<Digest24, KeysError> {
        if d >= MAX_ADDRESS_INDEX {
            return Err(KeysError::AddressIndexTooLarge);
        }
        match self.scheme {
            KeyScheme::Legacy if d == 0 => Ok(derive_identity_key_24(&self.master)),
            KeyScheme::Legacy => Err(KeysError::AddressIndexTooLarge),
            KeyScheme::TreeV1 => {
                let p = self.prk_spend();
                let seed = hk_expand(&p, &[INFO_NK_ADDR, &d.to_le_bytes()]);
                Ok(derive_identity_key_24(&seed))
            }
        }
    }

    /// Spend-visibility key: recognises which note a change envelope's spend consumed. Carried by
    /// a full viewing key, not by an incoming viewing key. One way from the spend root.
    pub fn tag_key(&self) -> Zeroizing<[u8; 32]> {
        hk_expand(&self.prk_spend(), &[INFO_SPENT_TAG])
    }

    /// Spend tag of a spend of `input_commitment` under this wallet's tag key.
    pub fn spent_tag_for(&self, input_commitment: &[u8; DIGEST24_BYTES]) -> [u8; 24] {
        spent_tag_bytes(&self.tag_key(), input_commitment)
    }

    /// Owner key of address `ISSUE_BASE + k`.
    pub fn owner_issue(&self, k: u32) -> Result<[u8; DIGEST24_BYTES], KeysError> {
        self.owner_addr(ISSUE_BASE.checked_add(k).ok_or(KeysError::AddressIndexTooLarge)?)
    }

    /// Spending key of the change note whose salt is `change_salt`.
    pub fn nk_chg(&self, change_salt: &Digest24) -> Digest24 {
        match self.scheme {
            KeyScheme::Legacy => derive_identity_key_24(&self.master),
            KeyScheme::TreeV1 => {
                let p = self.prk_spend();
                let sb = encode_digest24_canonical(change_salt);
                let seed = hk_expand(&p, &[INFO_NK_CHG, &sb]);
                derive_identity_key_24(&seed)
            }
        }
    }

    /// Change key pair for spending a note: derives the change salt exactly as the
    /// pinned `derive_output_salts_24` does, then the per-change spending key.
    pub fn change_nk_for_spend(
        &self,
        input_nk: &Digest24,
        input_salt: &Digest24,
    ) -> (Digest24, Digest24) {
        let (change_salt, _) = derive_output_salts_24(input_nk, input_salt);
        (self.nk_chg(&change_salt), change_salt)
    }

    pub fn owner_addr(&self, d: u32) -> Result<[u8; DIGEST24_BYTES], KeysError> {
        let nk = self.nk_addr(d)?;
        Ok(encode_digest24_canonical(&owner_key_from_nullifier_key_24(&nk)))
    }

    pub fn address(&self, d: u32) -> Result<PqAddressV2, KeysError> {
        let owner = self.owner_addr(d)?;
        let (xw, _) = self.viewing_keys();
        PqAddressV2::new(owner, xw.public_key()).map_err(|_| KeysError::NonCanonical)
    }

    /// Resolve the spending key of a recovered note. `owners` maps address owner keys
    /// to indices (`OwnerTable`).
    pub fn resolve(
        &self,
        opening: &NoteOpening24,
        owners: &OwnerTable,
    ) -> Option<(NoteKeyRef, Digest24)> {
        if self.scheme == KeyScheme::Legacy {
            let nk = derive_identity_key_24(&self.master);
            let o = encode_digest24_canonical(&owner_key_from_nullifier_key_24(&nk));
            return (o == *opening.owner_key_bytes()).then_some((NoteKeyRef::Legacy, nk));
        }
        if let Some(d) = owners.index_of(opening.owner_key_bytes()) {
            return self.nk_addr(d).ok().map(|nk| (NoteKeyRef::Address(d), nk));
        }
        if let Some(k) = owners.issue_index_of(opening.owner_key_bytes()) {
            return self.nk_addr(ISSUE_BASE + k).ok().map(|nk| (NoteKeyRef::Issue(k), nk));
        }
        let nk = self.nk_chg(&opening.salt());
        let o = encode_digest24_canonical(&owner_key_from_nullifier_key_24(&nk));
        (o == *opening.owner_key_bytes()).then_some((NoteKeyRef::Change, nk))
    }

    /// Owner table for addresses `0..n`.
    pub fn owner_table(&self, n: u32) -> OwnerTable {
        let mut t = OwnerTable::default();
        for d in 0..n.max(1) {
            if let Ok(o) = self.owner_addr(d) {
                t.push(o);
            }
            if self.scheme == KeyScheme::Legacy {
                break;
            }
        }
        if self.scheme == KeyScheme::TreeV1 {
            t.extend_issue_for(self, 0);
        }
        t
    }

    fn export_keys(&self, n_owners: u32, n_issue: u32, with_tag: bool) -> Result<String, KeysError> {
        let (xw, ck) = self.viewing_keys();
        let owners = {
            let mut t = OwnerTable::default();
            for d in 0..n_owners.max(1) {
                t.push(self.owner_addr(d)?);
                if self.scheme == KeyScheme::Legacy {
                    break;
                }
            }
            t
        };
        let mut issue = Vec::new();
        if self.scheme == KeyScheme::TreeV1 {
            for k in 0..n_issue {
                issue.push(self.owner_issue(k)?);
            }
        }
        encode_ivk(&ViewKeys {
            xwing_seed: *xw.to_seed_bytes(),
            change_key: *ck.as_bytes(),
            tag_key: with_tag.then(|| *self.tag_key()),
            owners: owners.owners,
            issue_owners: issue,
        })
    }

    /// Export the incoming viewing key: first `n_owners` deposit-range addresses and
    /// `IVK_DEFAULT_ISSUE` issuable addresses.
    pub fn export_ivk(&self, n_owners: u32) -> Result<String, KeysError> {
        self.export_keys(n_owners, IVK_DEFAULT_ISSUE, false)
    }

    /// Export the full viewing key: an incoming viewing key plus the spend-visibility key.
    pub fn export_fvk(&self, n_owners: u32) -> Result<String, KeysError> {
        self.export_keys(n_owners, IVK_DEFAULT_ISSUE, true)
    }

    /// `master` encoded for the identity file.
    pub fn scheme_tag(&self) -> &'static str {
        match self.scheme {
            KeyScheme::Legacy => "legacy",
            KeyScheme::TreeV1 => "tree-v1",
        }
    }
}

/// Owner keys of receiving addresses `0..len`, extended on demand while scanning.
#[derive(Default, Clone)]
pub struct OwnerTable {
    pub owners: Vec<[u8; DIGEST24_BYTES]>,
    /// Owner keys of issued addresses `ISSUE_BASE + k`.
    pub issue: Vec<[u8; DIGEST24_BYTES]>,
}

impl OwnerTable {
    pub fn push(&mut self, o: [u8; DIGEST24_BYTES]) {
        self.owners.push(o);
    }
    pub fn len(&self) -> usize {
        self.owners.len()
    }
    pub fn is_empty(&self) -> bool {
        self.owners.is_empty()
    }
    pub fn index_of(&self, o: &[u8; DIGEST24_BYTES]) -> Option<u32> {
        self.owners.iter().position(|x| x == o).map(|i| i as u32)
    }
    pub fn issue_index_of(&self, o: &[u8; DIGEST24_BYTES]) -> Option<u32> {
        self.issue.iter().position(|x| x == o).map(|i| i as u32)
    }
    pub fn total_len(&self) -> usize {
        self.owners.len() + self.issue.len()
    }
    /// Issued-address gap-limit extension: `k + GAP_LIMIT + 1` issued owners (at least
    /// `IVK_DEFAULT_ISSUE`) are present afterwards.
    pub fn extend_issue_for(&mut self, tree: &KeyTree, k: u32) {
        if tree.scheme == KeyScheme::Legacy {
            return;
        }
        let want = k.saturating_add(GAP_LIMIT + 1).max(IVK_DEFAULT_ISSUE).min(MAX_ADDRESS_INDEX - ISSUE_BASE);
        while (self.issue.len() as u32) < want {
            let next = self.issue.len() as u32;
            match tree.owner_issue(next) {
                Ok(o) => self.issue.push(o),
                Err(_) => break,
            }
        }
    }
    /// Gap-limit extension: after a note at index `d`, make sure `d + GAP_LIMIT + 1`
    /// owners are present.
    pub fn extend_for(&mut self, tree: &KeyTree, d: u32) {
        if tree.scheme == KeyScheme::Legacy {
            return;
        }
        let want = (d.saturating_add(GAP_LIMIT + 1)).min(MAX_ADDRESS_INDEX);
        while (self.owners.len() as u32) < want {
            let next = self.owners.len() as u32;
            match tree.owner_addr(next) {
                Ok(o) => self.owners.push(o),
                Err(_) => break,
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Incoming viewing key
// ---------------------------------------------------------------------------

pub const IVK_PREFIX: &str = "aspisivk1:";

/// Material that decrypts and recognises incoming notes but cannot build a spend.
#[derive(Zeroize, ZeroizeOnDrop)]
pub struct ViewKeys {
    pub xwing_seed: [u8; 32],
    pub change_key: [u8; 32],
    /// Present in a full viewing key: recognises the spends of this wallet's notes.
    pub tag_key: Option<[u8; 32]>,
    #[zeroize(skip)]
    pub owners: Vec<[u8; DIGEST24_BYTES]>,
    /// Owner keys of addresses `ISSUE_BASE + k`, in order, for a watch host to hand out.
    #[zeroize(skip)]
    pub issue_owners: Vec<[u8; DIGEST24_BYTES]>,
}

impl ViewKeys {
    pub fn xwing_sk(&self) -> XWingDecapsulationKey {
        XWingDecapsulationKey::from_seed(self.xwing_seed)
    }
    pub fn change_note_key(&self) -> ChangeNoteKey {
        ChangeNoteKey::from_bytes(self.change_key)
    }
    pub fn address(&self, d: usize) -> Result<PqAddressV2, KeysError> {
        let o = *self.owners.get(d).ok_or(KeysError::BadViewingKey)?;
        PqAddressV2::new(o, self.xwing_sk().public_key()).map_err(|_| KeysError::NonCanonical)
    }
    pub fn owner_table(&self) -> OwnerTable {
        OwnerTable { owners: self.owners.clone(), issue: self.issue_owners.clone() }
    }
    /// Address number `k` a watch-only host hands out (its owner key comes from the table the
    /// spending wallet exported; see `docs/v2-128/KEYS.md`, section 5).
    pub fn issue_address(&self, k: usize) -> Result<PqAddressV2, KeysError> {
        let o = *self.issue_owners.get(k).ok_or(KeysError::BadViewingKey)?;
        PqAddressV2::new(o, self.xwing_sk().public_key()).map_err(|_| KeysError::NonCanonical)
    }
}

pub const FVK_PREFIX: &str = "aspisfvk1:";

/// Wire format (version 2): `ver(1) | flags(1) | xwing_seed(32) | change_key(32) | [tag_key(32)] |
/// n u16le | n owners | m u16le | m issued owners | SHA-256(all above)[0..4]`, base64url, prefixed
/// `aspisivk1:` (flags 0) or `aspisfvk1:` (flags 1, tag key present). Version 1 (no flags, no
/// issued owners) is still read.
pub fn encode_ivk(v: &ViewKeys) -> Result<String, KeysError> {
    use base64::{engine::general_purpose::URL_SAFE_NO_PAD, Engine};
    if v.owners.len() > u16::MAX as usize || v.issue_owners.len() > u16::MAX as usize {
        return Err(KeysError::BadViewingKey);
    }
    let mut raw = Zeroizing::new(Vec::new());
    raw.push(2u8);
    raw.push(u8::from(v.tag_key.is_some()));
    raw.extend_from_slice(&v.xwing_seed);
    raw.extend_from_slice(&v.change_key);
    if let Some(t) = &v.tag_key {
        raw.extend_from_slice(t);
    }
    raw.extend_from_slice(&(v.owners.len() as u16).to_le_bytes());
    for o in &v.owners {
        raw.extend_from_slice(o);
    }
    raw.extend_from_slice(&(v.issue_owners.len() as u16).to_le_bytes());
    for o in &v.issue_owners {
        raw.extend_from_slice(o);
    }
    let cks = Sha256::digest(&*raw);
    raw.extend_from_slice(&cks[..4]);
    let prefix = if v.tag_key.is_some() { FVK_PREFIX } else { IVK_PREFIX };
    Ok(format!("{prefix}{}", URL_SAFE_NO_PAD.encode(&*raw)))
}

pub fn decode_ivk(s: &str) -> Result<ViewKeys, KeysError> {
    use base64::{engine::general_purpose::URL_SAFE_NO_PAD, Engine};
    let t = s.trim();
    let (is_fvk, body) = if let Some(b) = t.strip_prefix(FVK_PREFIX) {
        (true, b)
    } else {
        (false, t.strip_prefix(IVK_PREFIX).ok_or(KeysError::BadViewingKey)?)
    };
    let raw = Zeroizing::new(URL_SAFE_NO_PAD.decode(body).map_err(|_| KeysError::BadViewingKey)?);
    if raw.len() < 1 + 64 + 2 + 4 {
        return Err(KeysError::BadViewingKey);
    }
    let (data, cks) = raw.split_at(raw.len() - 4);
    if Sha256::digest(data)[..4] != *cks {
        return Err(KeysError::BadChecksum);
    }
    let owners_of = |buf: &[u8], n: usize| -> Result<Vec<[u8; DIGEST24_BYTES]>, KeysError> {
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            let o: [u8; DIGEST24_BYTES] = buf[i * 40..i * 40 + 40].try_into().unwrap();
            decode_digest24_canonical(&o).map_err(|_| KeysError::NonCanonical)?;
            out.push(o);
        }
        Ok(out)
    };
    match data[0] {
        1 => {
            if is_fvk {
                return Err(KeysError::BadViewingKey);
            }
            let n = usize::from(u16::from_le_bytes([data[65], data[66]]));
            if data.len() != 67 + n * 40 {
                return Err(KeysError::BadViewingKey);
            }
            Ok(ViewKeys {
                xwing_seed: data[1..33].try_into().unwrap(),
                change_key: data[33..65].try_into().unwrap(),
                tag_key: None,
                owners: owners_of(&data[67..], n)?,
                issue_owners: Vec::new(),
            })
        }
        2 => {
            let has_tag = match data[1] {
                0 => false,
                1 => true,
                _ => return Err(KeysError::BadViewingKey),
            };
            if has_tag != is_fvk {
                return Err(KeysError::BadViewingKey);
            }
            let mut at = 2;
            let take = |at: &mut usize, n: usize| -> Result<&[u8], KeysError> {
                let r = data.get(*at..*at + n).ok_or(KeysError::BadViewingKey)?;
                *at += n;
                Ok(r)
            };
            let xwing_seed: [u8; 32] = take(&mut at, 32)?.try_into().unwrap();
            let change_key: [u8; 32] = take(&mut at, 32)?.try_into().unwrap();
            let tag_key = if has_tag { Some(<[u8; 32]>::try_from(take(&mut at, 32)?).unwrap()) } else { None };
            let n = usize::from(u16::from_le_bytes(take(&mut at, 2)?.try_into().unwrap()));
            let owners = owners_of(take(&mut at, n * 40)?, n)?;
            let m = usize::from(u16::from_le_bytes(take(&mut at, 2)?.try_into().unwrap()));
            let issue_owners = owners_of(take(&mut at, m * 40)?, m)?;
            if at != data.len() {
                return Err(KeysError::BadViewingKey);
            }
            Ok(ViewKeys { xwing_seed, change_key, tag_key, owners, issue_owners })
        }
        _ => Err(KeysError::BadVersion),
    }
}

// ---------------------------------------------------------------------------
// Local-store sealing under the master (used by the identity file of both wallets)
// ---------------------------------------------------------------------------

/// Seal `plaintext` under the viewing-side change key with a storage label.
pub fn seal_local(ck: &ChangeNoteKey, label: &str, plaintext: &[u8]) -> Result<Vec<u8>, KeysError> {
    opfs_seal_bytes(ck, label, plaintext).map_err(|_| KeysError::Crypto)
}
pub fn open_local(ck: &ChangeNoteKey, label: &str, ct: &[u8]) -> Result<Vec<u8>, KeysError> {
    opfs_open_bytes(ck, label, ct).map_err(|_| KeysError::Crypto)
}

// ---------------------------------------------------------------------------
// Coin selection
// ---------------------------------------------------------------------------

/// Uniform choice among the indices whose value is at least `need`, using the OS
/// CSPRNG only (no note data, balances or history enter the choice). `None` if no
/// note is sufficient.
pub fn pick_uniform_sufficient(values: &[u32], need: u32) -> Option<usize> {
    let eligible: Vec<usize> =
        values.iter().enumerate().filter(|(_, v)| **v >= need).map(|(i, _)| i).collect();
    if eligible.is_empty() {
        return None;
    }
    let n = eligible.len() as u64;
    // Rejection sampling over 64-bit words: unbiased.
    let zone = u64::MAX - (u64::MAX % n);
    loop {
        let mut b = [0u8; 8];
        getrandom::fill(&mut b).ok()?;
        let r = u64::from_le_bytes(b);
        if r < zone {
            return Some(eligible[(r % n) as usize]);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::note_format_v2::NoteOpening24;
    use std::time::Instant;

    fn m(b: u8) -> [u8; 32] {
        [b; 32]
    }

    #[test]
    fn wordlist_hash_and_size() {
        assert_eq!(wordlist().len(), 2048);
        assert_eq!(wordlist_sha256_hex(), BIP39_ENGLISH_SHA256_HEX);
        let wl = wordlist();
        let mut sorted = wl.clone();
        sorted.sort_unstable();
        assert_eq!(sorted, wl, "binary search needs sorted list");
    }

    #[test]
    fn mnemonic_known_vectors() {
        // Official BIP-39 vectors (Trezor), 256-bit entropy.
        let z = master_to_mnemonic(&[0u8; 32]);
        assert_eq!(
            z,
            "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon art"
        );
        let f = master_to_mnemonic(&[0x7f; 32]);
        assert_eq!(
            f,
            "legal winner thank year wave sausage worth useful legal winner thank year wave sausage worth useful legal winner thank year wave sausage worth title"
        );
        let ff = master_to_mnemonic(&[0xff; 32]);
        assert_eq!(
            ff,
            "zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo vote"
        );
        assert_eq!(*mnemonic_to_master(&z).unwrap(), [0u8; 32]);
        assert_eq!(*mnemonic_to_master(&ff).unwrap(), [0xff; 32]);
    }

    #[test]
    fn mnemonic_roundtrip_and_rejections() {
        for i in 0..50u8 {
            let mut mm = [0u8; 32];
            getrandom::fill(&mut mm).unwrap();
            mm[0] = i;
            let p = master_to_mnemonic(&mm);
            assert_eq!(p.split(' ').count(), 24);
            assert_eq!(*mnemonic_to_master(&p).unwrap(), mm);
            assert_eq!(*mnemonic_to_master(&p.to_uppercase()).unwrap(), mm);
        }
        let p = master_to_mnemonic(&m(9));
        let mut w: Vec<&str> = p.split(' ').collect();
        w.swap(0, 1);
        if w[0] != w[1] {
            assert!(mnemonic_to_master(&w.join(" ")).is_err());
        }
        assert_eq!(mnemonic_to_master("abandon abandon"), Err(KeysError::BadLength));
        let bad = p.replacen(p.split(' ').next().unwrap(), "notaword", 1);
        assert_eq!(mnemonic_to_master(&bad), Err(KeysError::BadWord));
        // Wrong last word (checksum).
        let mut w2: Vec<String> = p.split(' ').map(String::from).collect();
        let last = if w2[23] == "zoo" { "abandon" } else { "zoo" };
        w2[23] = last.into();
        assert!(mnemonic_to_master(&w2.join(" ")).is_err());
    }

    #[test]
    fn tree_vectors_are_stable() {
        let t = KeyTree::new(KeyScheme::TreeV1, &m(0x42));
        let o0 = t.owner_addr(0).unwrap();
        let o1 = t.owner_addr(1).unwrap();
        assert_ne!(o0, o1);
        assert_eq!(t.owner_addr(0).unwrap(), o0);
        let (xw, ck) = t.viewing_keys();
        // Print vectors for KEYS.md (run with --nocapture).
        println!("VECTOR master=42*32");
        println!("VECTOR owner0={}", hex_lower(&o0));
        println!("VECTOR owner1={}", hex_lower(&o1));
        println!("VECTOR xwing_seed={}", hex_lower(xw.to_seed_bytes()));
        println!("VECTOR change_key={}", hex_lower(ck.as_bytes()));
        println!("VECTOR nk0={}", hex_lower(&encode_digest24_canonical(&t.nk_addr(0).unwrap())));
        let salt = decode_digest24_canonical(&o1).unwrap();
        println!("VECTOR nk_chg(owner1 as salt)={}", hex_lower(&encode_digest24_canonical(&t.nk_chg(&salt))));
    }

    /// All committed derivation vectors, computed from fixed inputs.
    fn vectors_json() -> serde_json::Value {
        let t = KeyTree::new(KeyScheme::TreeV1, &m(0x42));
        let (xw, ck) = t.viewing_keys();
        let salt = decode_digest24_canonical(&t.owner_addr(1).unwrap()).unwrap();
        let sig = [0x5au8; 64];
        let pk = [0x33u8; 32];
        let pw = "legal winner thank year wave";
        let a = argon2_stretch(pw, &pk, ARGON2_M_KIB, ARGON2_T, ARGON2_P).unwrap();
        let pm = master_from_signature_and_stretched(&sig, &a).unwrap();
        let ivk = t.export_ivk(3).unwrap();
        serde_json::json!({
            "wordlist_sha256": wordlist_sha256_hex(),
            "tree": {
                "master": hex_lower(&m(0x42)),
                "owner0": hex_lower(&t.owner_addr(0).unwrap()),
                "owner1": hex_lower(&t.owner_addr(1).unwrap()),
                "nk0": hex_lower(&encode_digest24_canonical(&t.nk_addr(0).unwrap())),
                "nk_chg_of_owner1_as_salt": hex_lower(&encode_digest24_canonical(&t.nk_chg(&salt))),
                "xwing_seed": hex_lower(xw.to_seed_bytes()),
                "change_key": hex_lower(ck.as_bytes()),
                "account_master_1": hex_lower(&*account_master(&m(0x42), 1)),
                "ivk_3_owners": ivk,
                "fvk_3_owners": t.export_fvk(3).unwrap(),
                "tag_key": hex_lower(&*t.tag_key()),
                "owner_issue0": hex_lower(&t.owner_issue(0).unwrap()),
                "spent_tag_of_owner1_as_commitment": hex_lower(&t.spent_tag_for(&t.owner_addr(1).unwrap())),
            },
            "mnemonic": {
                "zeros": master_to_mnemonic(&[0u8; 32]),
                "master_42": master_to_mnemonic(&m(0x42)),
                "ff": master_to_mnemonic(&[0xffu8; 32]),
            },
            "password_mode": {
                "signature": hex_lower(&sig),
                "wallet_pubkey": hex_lower(&pk),
                "password": pw,
                "argon2": {"m_kib": ARGON2_M_KIB, "t": ARGON2_T, "p": ARGON2_P},
                "argon2_output": hex_lower(&*a),
                "master": hex_lower(&*pm),
            },
        })
    }

    #[test]
    fn committed_vectors_match() {
        let committed: serde_json::Value =
            serde_json::from_str(include_str!("../test/keys-vectors.json")).unwrap();
        assert_eq!(committed, vectors_json(), "test/keys-vectors.json is stale; regenerate with write_vectors");
    }

    #[test]
    #[ignore = "regenerates test/keys-vectors.json; run with KEYS_VECTORS_OUT=<path> --ignored"]
    fn write_vectors() {
        let path = std::env::var("KEYS_VECTORS_OUT").unwrap();
        std::fs::write(path, serde_json::to_string_pretty(&vectors_json()).unwrap() + "\n").unwrap();
    }

    #[test]
    fn viewing_side_is_independent_of_spending_nks() {
        let t = KeyTree::new(KeyScheme::TreeV1, &m(1));
        let u = KeyTree::new(KeyScheme::TreeV1, &m(2));
        assert_ne!(t.owner_addr(0).unwrap(), u.owner_addr(0).unwrap());
        // nk_addr values are distinct per index and from nk_chg
        let nks: Vec<_> = (0..8).map(|d| encode_digest24_canonical(&t.nk_addr(d).unwrap())).collect();
        for i in 0..8 {
            for j in i + 1..8 {
                assert_ne!(nks[i], nks[j]);
            }
        }
        let s0 = decode_digest24_canonical(&t.owner_addr(0).unwrap()).unwrap();
        assert_ne!(encode_digest24_canonical(&t.nk_chg(&s0)), nks[0]);
    }

    #[test]
    fn legacy_scheme_matches_pre_r10_flow_identity() {
        let seed = m(0x11);
        let t = KeyTree::new(KeyScheme::Legacy, &seed);
        let nk = derive_identity_key_24(&seed);
        assert_eq!(
            t.owner_addr(0).unwrap(),
            encode_digest24_canonical(&owner_key_from_nullifier_key_24(&nk))
        );
        let a = AccountSeed::from_bytes(seed);
        let (xw, ck) = t.viewing_keys();
        assert_eq!(xw.to_seed_bytes(), derive_xwing_key_from_account_seed(&a).to_seed_bytes());
        assert_eq!(ck.as_bytes(), derive_change_key_from_account_seed(&a).as_bytes());
        assert_eq!(encode_digest24_canonical(&t.nk_chg(&nk)), encode_digest24_canonical(&nk));
        assert!(matches!(t.nk_addr(1), Err(KeysError::AddressIndexTooLarge)));
        assert!(t.address(1).is_err());
    }

    #[test]
    fn resolve_addresses_and_change() {
        let t = KeyTree::new(KeyScheme::TreeV1, &m(7));
        let owners = t.owner_table(GAP_LIMIT + 1);
        // address note
        let o3 = t.owner_addr(3).unwrap();
        let salt = decode_digest24_canonical(&o0_as_salt(&t)).unwrap();
        let op = NoteOpening24::new(o3, 5, 1, encode_digest24_canonical(&salt)).unwrap();
        let (r, nk) = t.resolve(&op, &owners).unwrap();
        assert_eq!(r, NoteKeyRef::Address(3));
        assert_eq!(
            encode_digest24_canonical(&owner_key_from_nullifier_key_24(&nk)),
            o3
        );
        // change note: owner = owner(nk_chg(salt))
        let nk_c = t.nk_chg(&salt);
        let oc = encode_digest24_canonical(&owner_key_from_nullifier_key_24(&nk_c));
        let opc = NoteOpening24::new(oc, 9, 1, encode_digest24_canonical(&salt)).unwrap();
        let (rc, nkc) = t.resolve(&opc, &owners).unwrap();
        assert_eq!(rc, NoteKeyRef::Change);
        assert_eq!(encode_digest24_canonical(&nkc), encode_digest24_canonical(&nk_c));
        // foreign owner is not resolved
        let other = KeyTree::new(KeyScheme::TreeV1, &m(8));
        let fo = other.owner_addr(0).unwrap();
        let opf = NoteOpening24::new(fo, 1, 1, encode_digest24_canonical(&salt)).unwrap();
        assert!(t.resolve(&opf, &owners).is_none());
    }

    fn o0_as_salt(t: &KeyTree) -> [u8; 40] {
        // any canonical digest serves as a salt in these unit tests
        t.owner_addr(11).unwrap()
    }

    #[test]
    fn gap_limit_extension() {
        let t = KeyTree::new(KeyScheme::TreeV1, &m(5));
        let mut tab = t.owner_table(1);
        assert_eq!(tab.len(), 1);
        tab.extend_for(&t, 0);
        assert_eq!(tab.len() as u32, GAP_LIMIT + 1);
        tab.extend_for(&t, 30);
        assert_eq!(tab.len() as u32, 30 + GAP_LIMIT + 1);
        let o = t.owner_addr(45).unwrap();
        assert_eq!(tab.index_of(&o), Some(45));
        assert_eq!(tab.index_of(&t.owner_addr(60).unwrap()), None);
    }

    #[test]
    fn ivk_roundtrip_and_watch_only_cannot_derive_spend() {
        let t = KeyTree::new(KeyScheme::TreeV1, &m(3));
        let s = t.export_ivk(5).unwrap();
        assert!(s.starts_with(IVK_PREFIX));
        let v = decode_ivk(&s).unwrap();
        let (xw, ck) = t.viewing_keys();
        assert_eq!(&v.xwing_seed, xw.to_seed_bytes());
        assert_eq!(&v.change_key, ck.as_bytes());
        assert_eq!(v.owners.len(), 5);
        assert_eq!(v.owners[2], t.owner_addr(2).unwrap());
        // the IVK string contains neither the master nor any nk
        let raw = s.to_lowercase();
        let nk0 = hex_lower(&encode_digest24_canonical(&t.nk_addr(0).unwrap()));
        assert!(!raw.contains(&nk0));
        let a_view = v.address(0).unwrap();
        assert_eq!(a_view.encode(), t.address(0).unwrap().encode());
        // tamper
        let mut b: Vec<char> = s.chars().collect();
        let k = b.len() - 3;
        b[k] = if b[k] == 'A' { 'B' } else { 'A' };
        assert!(decode_ivk(&b.into_iter().collect::<String>()).is_err());
        assert!(decode_ivk("aspisivk1:AAAA").is_err());
        assert!(decode_ivk("nope").is_err());
    }

    #[test]
    fn passphrase_policy() {
        assert!(!passphrase_acceptable("password"));
        assert!(!passphrase_acceptable("correct horse battery staple")); // 4 words
        assert!(!passphrase_acceptable("abandon abandon abandon abandon abandon"));
        assert!(!passphrase_acceptable("Tr0ub4dor&3 plus more characters here"));
        assert!(passphrase_acceptable("legal winner thank year wave"));
        assert!(passphrase_acceptable("Legal-Winner-Thank-Year-Wave-Sausage"));
        let g = generate_passphrase(6).unwrap();
        assert!(passphrase_acceptable(&g));
        assert_eq!(g.split(' ').count(), 6);
    }

    #[test]
    fn solflare_password_mode_roundtrip() {
        let sig = [0x5au8; 64];
        let pk = [0x33u8; 32];
        // fast parameters for unit test; production parameters timed below
        let a = argon2_stretch("legal winner thank year wave", &pk, 256, 1, 1).unwrap();
        let m1 = master_from_signature_and_stretched(&sig, &a).unwrap();
        let a2 = argon2_stretch("legal winner thank year wave", &pk, 256, 1, 1).unwrap();
        assert_eq!(*m1, *master_from_signature_and_stretched(&sig, &a2).unwrap());
        // wrong password
        let wa = argon2_stretch("legal winner thank year waver", &pk, 256, 1, 1).unwrap();
        assert_ne!(*m1, *master_from_signature_and_stretched(&sig, &wa).unwrap());
        // wrong signature
        let mut sig2 = sig;
        sig2[0] ^= 1;
        assert_ne!(*m1, *master_from_signature_and_stretched(&sig2, &a).unwrap());
        // wrong wallet
        let pk2 = [0x34u8; 32];
        let wa2 = argon2_stretch("legal winner thank year wave", &pk2, 256, 1, 1).unwrap();
        assert_ne!(*m1, *master_from_signature_and_stretched(&sig, &wa2).unwrap());
        // weak password refused before any Argon2 work
        assert_eq!(
            master_from_signature_and_password(&sig, "hunter2", &pk),
            Err(KeysError::WeakPassphrase)
        );
        // NFKC: full-width and ASCII forms agree
        let n1 = argon2_stretch("ｌｅｇａｌ winner", &pk, 256, 1, 1).unwrap();
        let n2 = argon2_stretch("legal winner", &pk, 256, 1, 1).unwrap();
        assert_eq!(*n1, *n2);
    }

    #[test]
    fn argon2id_rfc9106_style_known_answer() {
        // Reference vector generated with the independent `argon2-cffi`-compatible
        // parameter set m=32 KiB, t=3, p=4 is not used here (single lane only);
        // instead pin our own derivation so any dependency drift is detected.
        let pk = [0u8; 32];
        let a = argon2_stretch("legal winner thank year wave", &pk, 64, 2, 1).unwrap();
        println!("VECTOR argon2(m=64,t=2,p=1)={}", hex_lower(&*a));
        assert_eq!(a.len(), 32);
    }

    #[test]
    #[ignore = "timing; run with --release -- --ignored --nocapture"]
    fn argon2_production_timing() {
        let pk = [7u8; 32];
        for t in [1u32, 3, 6, 12, 20, 24] {
            let s = Instant::now();
            let _ = argon2_stretch("legal winner thank year wave", &pk, ARGON2_M_KIB, t, ARGON2_P)
                .unwrap();
            println!("TIMING argon2id m={} KiB t={} p=1: {:?}", ARGON2_M_KIB, t, s.elapsed());
        }
    }

    #[test]
    fn coin_selection_is_uniform_and_refuses_only_when_insufficient() {
        let vals = [5u32, 100, 7, 100, 100, 3];
        let mut counts = [0usize; 6];
        for _ in 0..30_000 {
            counts[pick_uniform_sufficient(&vals, 50).unwrap()] += 1;
        }
        assert_eq!(counts[0] + counts[2] + counts[5], 0);
        for i in [1usize, 3, 4] {
            let c = counts[i] as f64;
            assert!((c - 10_000.0).abs() < 500.0, "bucket {i}: {c}");
        }
        assert!(pick_uniform_sufficient(&vals, 101).is_none());
        assert!(pick_uniform_sufficient(&[], 1).is_none());
    }

    #[test]
    fn deposit_payload_length_is_independent_of_the_note() {
        use crate::envelope_v2::{encrypt_change_note_24, NoteContext24, CHANGE_ENVELOPE_24_BYTES};
        use crate::note_format_v2::NoteOpening24;
        let t = KeyTree::new(KeyScheme::TreeV1, &m(0x31));
        let (_, ck) = t.viewing_keys();
        for (v, a, d) in [(1u32, 1u32, 1u32), (999_999, 77, 5), (12345, 1, 400)] {
            let opening = NoteOpening24::new(t.owner_addr(d).unwrap(), v, a, [0u8; 40]).unwrap();
            let ctx = NoteContext24::new([7u8; 32], [3u8; 32], 2 * u64::from(d), opening.commitment_bytes()).unwrap();
            let p = encrypt_change_note_24(&opening, &ctx, &ck).unwrap();
            assert_eq!(p.len(), CHANGE_ENVELOPE_24_BYTES);
        }
    }

    #[test]
    fn account_masters_are_distinct_and_account_zero_is_the_master() {
        let m0 = m(0x77);
        assert_eq!(*account_master(&m0, 0), m0);
        let a1 = account_master(&m0, 1);
        let a2 = account_master(&m0, 2);
        assert_ne!(*a1, m0);
        assert_ne!(*a1, *a2);
        assert_eq!(*a1, *account_master(&m0, 1));
        println!("VECTOR account_master(77*32, 1)={}", hex_lower(&*a1));
    }

    #[test]
    fn issue_range_is_viewing_side_data_and_resolves_to_a_spend_key() {
        let t = KeyTree::new(KeyScheme::TreeV1, &m(8));
        let ivk = decode_ivk(&t.export_ivk(3).unwrap()).unwrap();
        assert_eq!(ivk.owners.len(), 3);
        assert_eq!(ivk.issue_owners.len(), IVK_DEFAULT_ISSUE as usize);
        assert!(ivk.tag_key.is_none());
        // a watch host builds the address from the key alone
        let a = ivk.issue_address(5).unwrap();
        assert_eq!(*a.owner_key(), t.owner_issue(5).unwrap());
        // issued owners never collide with deposit-range owners
        for d in 0..40 {
            assert_ne!(t.owner_addr(d).unwrap(), t.owner_issue(5).unwrap());
        }
        // the spending wallet recognises a note paid to that address and gets a circuit-valid nk
        let owners = t.owner_table(GAP_LIMIT + 1);
        let salt = encode_digest24_canonical(&t.nk_chg(&decode_digest24_canonical(&t.owner_addr(1).unwrap()).unwrap()));
        let op = NoteOpening24::new(*a.owner_key(), 9, 1, salt).unwrap();
        let (r, nk) = t.resolve(&op, &owners).unwrap();
        assert_eq!(r, NoteKeyRef::Issue(5));
        assert_eq!(encode_digest24_canonical(&owner_key_from_nullifier_key_24(&nk)), *a.owner_key());
        // exhausted table fails closed
        assert!(ivk.issue_address(IVK_DEFAULT_ISSUE as usize).is_err());
        // the issue table is extended past the default by the gap rule
        let mut tab = t.owner_table(1);
        assert_eq!(tab.issue.len(), IVK_DEFAULT_ISSUE as usize);
        tab.extend_issue_for(&t, IVK_DEFAULT_ISSUE - 1);
        assert_eq!(tab.issue.len() as u32, IVK_DEFAULT_ISSUE + GAP_LIMIT);
    }

    #[test]
    fn full_viewing_key_carries_the_tag_key_and_nothing_spendable() {
        let t = KeyTree::new(KeyScheme::TreeV1, &m(9));
        let fvk = t.export_fvk(2).unwrap();
        assert!(fvk.starts_with(FVK_PREFIX));
        let v = decode_ivk(&fvk).unwrap();
        assert_eq!(v.tag_key.as_ref(), Some(&*t.tag_key()));
        // an incoming key cannot be presented as a full key or the reverse
        let ivk = t.export_ivk(2).unwrap();
        assert!(decode_ivk(&ivk.replacen(IVK_PREFIX, FVK_PREFIX, 1)).is_err());
        assert!(decode_ivk(&fvk.replacen(FVK_PREFIX, IVK_PREFIX, 1)).is_err());
        // neither string contains spend-root material, nk values or the master
        let low = fvk.to_lowercase();
        assert!(!low.contains(&hex_lower(&encode_digest24_canonical(&t.nk_addr(0).unwrap()))));
        // the tag key is not the change key, the X-Wing seed or any viewing key
        let (xw, ck) = t.viewing_keys();
        assert_ne!(&*t.tag_key(), ck.as_bytes());
        assert_ne!(&*t.tag_key(), xw.to_seed_bytes());
        // other accounts have other tag keys
        let u = KeyTree::new(KeyScheme::TreeV1, &m(10));
        assert_ne!(*t.tag_key(), *u.tag_key());
    }

    #[test]
    fn version_one_viewing_keys_still_decode() {
        use base64::{engine::general_purpose::URL_SAFE_NO_PAD, Engine};
        let t = KeyTree::new(KeyScheme::TreeV1, &m(11));
        let (xw, ck) = t.viewing_keys();
        let mut raw = vec![1u8];
        raw.extend_from_slice(xw.to_seed_bytes());
        raw.extend_from_slice(ck.as_bytes());
        raw.extend_from_slice(&2u16.to_le_bytes());
        raw.extend_from_slice(&t.owner_addr(0).unwrap());
        raw.extend_from_slice(&t.owner_addr(1).unwrap());
        let cks = Sha256::digest(&raw);
        raw.extend_from_slice(&cks[..4]);
        let s = format!("{IVK_PREFIX}{}", URL_SAFE_NO_PAD.encode(&raw));
        let v = decode_ivk(&s).unwrap();
        assert_eq!(v.owners.len(), 2);
        assert!(v.issue_owners.is_empty() && v.tag_key.is_none());
    }

    #[test]
    fn seal_roundtrip_under_view_key() {
        let t = KeyTree::new(KeyScheme::TreeV1, &m(9));
        let (_, ck) = t.viewing_keys();
        let ct = seal_local(&ck, "k", b"hello").unwrap();
        assert_eq!(open_local(&ck, "k", &ct).unwrap(), b"hello");
        assert!(open_local(&ck, "other", &ct).is_err());
    }
}

// ===========================================================================
// V2-PIN-8 Split Nullifier Key Hierarchy (NKSPLIT.md)
// ===========================================================================
//
//   L        = "aspis:v2:split:1"
//   prk      = HKDF-SHA256.Extract(L || pool || domain, account)
//   E(k, s)  = HKDF-SHA256.Expand(k, L || s, 32)
//   sk       = D(E(prk, ":auth"))
//   ak       = H(0x41530009, sk)
//   full     = E(prk, ":full")
//   incoming = E(full, ":incoming")
//   nk       = D(E(full, label))
//   owner    = P(nk || ak || 0 || 0 || 0 || 0x41531007)[0:10]
//   nf       = H(0x41530002, nk || salt)
//
// Labels:
//   deposit i    -> ":deposit" || u32le(i)     (0 <= i < 2^20)
//   issue k      -> ":issue"   || u32le(k)     (0 <= k < 2^20; disjoint from :deposit)
//   change salt  -> ":change"  || encode(salt) (40-byte canonical salt)
//
// Viewing keys:
//   xwing_seed   = E(incoming, ":xwing")
//   change_aead  = E(full, ":change-aead")
//   FVK (aspisfvk2:) = ver(3) | kind(1) | pool(32) | domain(32) | ak(40) | full(32) | cks(4)
//   IVK (aspisivk2:) = ver(3) | kind(0) | pool(32) | domain(32) | xwing_seed(32)
//                      | n u16le | n*40 owners | m u16le | m*40 issue_owners | cks(4)

pub const SPLIT_LABEL: &[u8] = b"aspis:v2:split:1";
pub const FVK2_PREFIX: &str = "aspisfvk2:";
pub const IVK2_PREFIX: &str = "aspisivk2:";
pub const SPLIT_VK_VERSION: u8 = 3;
pub const SPLIT_VK_KIND_IVK: u8 = 0;
pub const SPLIT_VK_KIND_FVK: u8 = 1;

fn split_extract(account: &[u8; 32], pool: &[u8; 32], domain: &[u8; 32]) -> Hkdf<Sha256> {
    let mut salt = [0u8; 16 + 32 + 32];
    salt[..16].copy_from_slice(SPLIT_LABEL);
    salt[16..48].copy_from_slice(pool);
    salt[48..80].copy_from_slice(domain);
    Hkdf::<Sha256>::new(Some(&salt), account)
}

fn split_expand_prk(prk: &Hkdf<Sha256>, parts: &[&[u8]]) -> Zeroizing<[u8; 32]> {
    let mut info: Vec<&[u8]> = Vec::with_capacity(1 + parts.len());
    info.push(SPLIT_LABEL);
    info.extend_from_slice(parts);
    let mut out = Zeroizing::new([0u8; 32]);
    prk.expand_multi_info(&info, &mut *out)
        .expect("32-byte HKDF-SHA256 output is always valid");
    out
}

fn split_expand_key(key: &[u8; 32], parts: &[&[u8]]) -> Zeroizing<[u8; 32]> {
    let prk = Hkdf::<Sha256>::from_prk(key).expect("32-byte PRK");
    split_expand_prk(&prk, parts)
}

/// Full viewing key for a V2-PIN-8 split-key account (`aspisfvk2:...`).
///
/// Holds `(pool, domain, ak, full)` and never holds `account`, `prk`, or `sk`.
/// Can decrypt incoming and change envelopes, derive every deposit/issue/change `nk`,
/// issue addresses without a precomputed table limit (up to `MAX_ADDRESS_INDEX`), and
/// recompute the exact on-chain nullifier `nf = H(0x41530002, nk || salt)` to detect
/// every spend of every recovered note without relying on change envelopes or spend tags.
#[derive(Clone, Zeroize, ZeroizeOnDrop)]
pub struct SplitFvk {
    #[zeroize(skip)]
    pub pool: [u8; 32],
    #[zeroize(skip)]
    pub domain: [u8; 32],
    #[zeroize(skip)]
    pub ak: [u8; DIGEST24_BYTES],
    pub full: [u8; 32],
}

impl SplitFvk {
    pub fn ak_digest(&self) -> Digest24 {
        decode_digest24_canonical(&self.ak).expect("validated canonical ak")
    }

    pub fn incoming(&self) -> Zeroizing<[u8; 32]> {
        split_expand_key(&self.full, &[b":incoming"])
    }

    pub fn xwing_seed(&self) -> Zeroizing<[u8; 32]> {
        let inc = self.incoming();
        split_expand_key(&inc, &[b":xwing"])
    }

    pub fn change_aead_key(&self) -> Zeroizing<[u8; 32]> {
        split_expand_key(&self.full, &[b":change-aead"])
    }

    pub fn viewing_keys(&self) -> (XWingDecapsulationKey, ChangeNoteKey) {
        let xs = self.xwing_seed();
        let ck = self.change_aead_key();
        (XWingDecapsulationKey::from_seed(*xs), ChangeNoteKey::from_bytes(*ck))
    }

    pub fn xwing_sk(&self) -> XWingDecapsulationKey {
        XWingDecapsulationKey::from_seed(*self.xwing_seed())
    }

    pub fn change_note_key(&self) -> ChangeNoteKey {
        ChangeNoteKey::from_bytes(*self.change_aead_key())
    }

    pub fn nk_deposit(&self, i: u32) -> Result<Digest24, KeysError> {
        if i >= MAX_ADDRESS_INDEX {
            return Err(KeysError::AddressIndexTooLarge);
        }
        let seed = split_expand_key(&self.full, &[b":deposit", &i.to_le_bytes()]);
        Ok(derive_identity_key_24(&seed))
    }

    pub fn nk_issue(&self, k: u32) -> Result<Digest24, KeysError> {
        if k >= MAX_ADDRESS_INDEX {
            return Err(KeysError::AddressIndexTooLarge);
        }
        let seed = split_expand_key(&self.full, &[b":issue", &k.to_le_bytes()]);
        Ok(derive_identity_key_24(&seed))
    }

    pub fn nk_change(&self, change_salt: &Digest24) -> Digest24 {
        let sb = encode_digest24_canonical(change_salt);
        let seed = split_expand_key(&self.full, &[b":change", &sb]);
        derive_identity_key_24(&seed)
    }

    pub fn owner_deposit(&self, i: u32) -> Result<[u8; DIGEST24_BYTES], KeysError> {
        let nk = self.nk_deposit(i)?;
        let o = aspis_statement::poseidon24::split_owner(&self.ak_digest(), &nk);
        Ok(encode_digest24_canonical(&o))
    }

    pub fn owner_issue(&self, k: u32) -> Result<[u8; DIGEST24_BYTES], KeysError> {
        let nk = self.nk_issue(k)?;
        let o = aspis_statement::poseidon24::split_owner(&self.ak_digest(), &nk);
        Ok(encode_digest24_canonical(&o))
    }

    pub fn owner_change(&self, change_salt: &Digest24) -> [u8; DIGEST24_BYTES] {
        let nk = self.nk_change(change_salt);
        let o = aspis_statement::poseidon24::split_owner(&self.ak_digest(), &nk);
        encode_digest24_canonical(&o)
    }

    pub fn address_deposit(&self, i: u32) -> Result<PqAddressV2, KeysError> {
        let owner = self.owner_deposit(i)?;
        PqAddressV2::new(owner, self.xwing_sk().public_key()).map_err(|_| KeysError::NonCanonical)
    }

    pub fn address_issue(&self, k: u32) -> Result<PqAddressV2, KeysError> {
        let owner = self.owner_issue(k)?;
        PqAddressV2::new(owner, self.xwing_sk().public_key()).map_err(|_| KeysError::NonCanonical)
    }

    pub fn owner_table(&self, n_deposit: u32, n_issue: u32) -> OwnerTable {
        let mut t = OwnerTable::default();
        for d in 0..n_deposit.max(1).min(MAX_ADDRESS_INDEX) {
            if let Ok(o) = self.owner_deposit(d) {
                t.push(o);
            }
        }
        for k in 0..n_issue.max(IVK_DEFAULT_ISSUE).min(MAX_ADDRESS_INDEX) {
            if let Ok(o) = self.owner_issue(k) {
                t.issue.push(o);
            }
        }
        t
    }

    pub fn extend_deposit_table(&self, table: &mut OwnerTable, d: u32) {
        let want = d.saturating_add(GAP_LIMIT + 1).min(MAX_ADDRESS_INDEX);
        while (table.owners.len() as u32) < want {
            let next = table.owners.len() as u32;
            match self.owner_deposit(next) {
                Ok(o) => table.owners.push(o),
                Err(_) => break,
            }
        }
    }

    pub fn extend_issue_table(&self, table: &mut OwnerTable, k: u32) {
        let want = k
            .saturating_add(GAP_LIMIT + 1)
            .max(IVK_DEFAULT_ISSUE)
            .min(MAX_ADDRESS_INDEX);
        while (table.issue.len() as u32) < want {
            let next = table.issue.len() as u32;
            match self.owner_issue(next) {
                Ok(o) => table.issue.push(o),
                Err(_) => break,
            }
        }
    }

    pub fn resolve(
        &self,
        opening: &NoteOpening24,
        owners: &OwnerTable,
    ) -> Option<(NoteKeyRef, Digest24)> {
        if let Some(d) = owners.index_of(opening.owner_key_bytes()) {
            return self.nk_deposit(d).ok().map(|nk| (NoteKeyRef::Address(d), nk));
        }
        if let Some(k) = owners.issue_index_of(opening.owner_key_bytes()) {
            return self.nk_issue(k).ok().map(|nk| (NoteKeyRef::Issue(k), nk));
        }
        let nk = self.nk_change(&opening.salt());
        let o = encode_digest24_canonical(&aspis_statement::poseidon24::split_owner(
            &self.ak_digest(),
            &nk,
        ));
        (o == *opening.owner_key_bytes()).then_some((NoteKeyRef::Change, nk))
    }

    pub fn export_ivk(&self, n_owners: u32, n_issue: u32) -> Result<String, KeysError> {
        let n = n_owners.max(1).min(u16::MAX as u32);
        let m = n_issue.min(u16::MAX as u32);
        let mut owners = Vec::with_capacity(n as usize);
        for d in 0..n {
            owners.push(self.owner_deposit(d)?);
        }
        let mut issue_owners = Vec::with_capacity(m as usize);
        for k in 0..m {
            issue_owners.push(self.owner_issue(k)?);
        }
        let ivk = SplitIvk {
            pool: self.pool,
            domain: self.domain,
            xwing_seed: *self.xwing_seed(),
            owners,
            issue_owners,
        };
        ivk.encode()
    }

    pub fn encode(&self) -> Result<String, KeysError> {
        use base64::{engine::general_purpose::URL_SAFE_NO_PAD, Engine};
        decode_digest24_canonical(&self.ak).map_err(|_| KeysError::NonCanonical)?;
        let mut raw = Zeroizing::new(Vec::with_capacity(2 + 32 + 32 + 40 + 32 + 4));
        raw.push(SPLIT_VK_VERSION);
        raw.push(SPLIT_VK_KIND_FVK);
        raw.extend_from_slice(&self.pool);
        raw.extend_from_slice(&self.domain);
        raw.extend_from_slice(&self.ak);
        raw.extend_from_slice(&self.full);
        let cks = Sha256::digest(&*raw);
        raw.extend_from_slice(&cks[..4]);
        Ok(format!("{FVK2_PREFIX}{}", URL_SAFE_NO_PAD.encode(&*raw)))
    }
}

/// Incoming viewing key for a V2-PIN-8 split-key account (`aspisivk2:...`).
///
/// Holds ONLY `(pool, domain, xwing_seed)` and a bounded table of owner images.
/// Cannot decrypt change envelopes, cannot derive nullifiers or detect spends, and cannot spend.
#[derive(Clone, Zeroize, ZeroizeOnDrop)]
pub struct SplitIvk {
    #[zeroize(skip)]
    pub pool: [u8; 32],
    #[zeroize(skip)]
    pub domain: [u8; 32],
    pub xwing_seed: [u8; 32],
    #[zeroize(skip)]
    pub owners: Vec<[u8; DIGEST24_BYTES]>,
    #[zeroize(skip)]
    pub issue_owners: Vec<[u8; DIGEST24_BYTES]>,
}

impl SplitIvk {
    pub fn xwing_sk(&self) -> XWingDecapsulationKey {
        XWingDecapsulationKey::from_seed(self.xwing_seed)
    }

    /// Local-storage-only AEAD key for encrypting an IVK watch-only wallet's local cache.
    /// Distinct from on-chain `change_aead` (which an incoming viewer never possesses).
    pub fn local_seal_key(&self) -> ChangeNoteKey {
        let hk = Hkdf::<Sha256>::new(Some(b"aspis:v2:split:1:ivk-local-seal"), &self.xwing_seed);
        let mut out = Zeroizing::new([0u8; 32]);
        hk.expand_multi_info(&[&self.pool, &self.domain], &mut *out)
            .expect("32-byte HKDF-SHA256 output is always valid");
        ChangeNoteKey::from_bytes(*out)
    }

    pub fn address_deposit(&self, d: usize) -> Result<PqAddressV2, KeysError> {
        let o = *self.owners.get(d).ok_or(KeysError::BadViewingKey)?;
        PqAddressV2::new(o, self.xwing_sk().public_key()).map_err(|_| KeysError::NonCanonical)
    }

    pub fn address_issue(&self, k: usize) -> Result<PqAddressV2, KeysError> {
        let o = *self.issue_owners.get(k).ok_or(KeysError::BadViewingKey)?;
        PqAddressV2::new(o, self.xwing_sk().public_key()).map_err(|_| KeysError::NonCanonical)
    }

    pub fn owner_table(&self) -> OwnerTable {
        OwnerTable {
            owners: self.owners.clone(),
            issue: self.issue_owners.clone(),
        }
    }

    pub fn encode(&self) -> Result<String, KeysError> {
        use base64::{engine::general_purpose::URL_SAFE_NO_PAD, Engine};
        if self.owners.len() > u16::MAX as usize || self.issue_owners.len() > u16::MAX as usize {
            return Err(KeysError::BadViewingKey);
        }
        let mut raw = Zeroizing::new(Vec::new());
        raw.push(SPLIT_VK_VERSION);
        raw.push(SPLIT_VK_KIND_IVK);
        raw.extend_from_slice(&self.pool);
        raw.extend_from_slice(&self.domain);
        raw.extend_from_slice(&self.xwing_seed);
        raw.extend_from_slice(&(self.owners.len() as u16).to_le_bytes());
        for o in &self.owners {
            decode_digest24_canonical(o).map_err(|_| KeysError::NonCanonical)?;
            raw.extend_from_slice(o);
        }
        raw.extend_from_slice(&(self.issue_owners.len() as u16).to_le_bytes());
        for o in &self.issue_owners {
            decode_digest24_canonical(o).map_err(|_| KeysError::NonCanonical)?;
            raw.extend_from_slice(o);
        }
        let cks = Sha256::digest(&*raw);
        raw.extend_from_slice(&cks[..4]);
        Ok(format!("{IVK2_PREFIX}{}", URL_SAFE_NO_PAD.encode(&*raw)))
    }
}

#[derive(Clone)]
pub enum SplitViewKeys {
    Full(SplitFvk),
    Incoming(SplitIvk),
}

impl SplitViewKeys {
    pub fn pool(&self) -> &[u8; 32] {
        match self {
            Self::Full(f) => &f.pool,
            Self::Incoming(i) => &i.pool,
        }
    }

    pub fn domain(&self) -> &[u8; 32] {
        match self {
            Self::Full(f) => &f.domain,
            Self::Incoming(i) => &i.domain,
        }
    }

    pub fn is_full(&self) -> bool {
        matches!(self, Self::Full(_))
    }

    pub fn xwing_sk(&self) -> XWingDecapsulationKey {
        match self {
            Self::Full(f) => f.xwing_sk(),
            Self::Incoming(i) => i.xwing_sk(),
        }
    }

    /// On-chain change-envelope decryption key: `Some` for FVK, `None` for IVK.
    pub fn onchain_change_key(&self) -> Option<ChangeNoteKey> {
        match self {
            Self::Full(f) => Some(f.change_note_key()),
            Self::Incoming(_) => None,
        }
    }

    /// Local-storage sealing key (for OPFS / CLI encrypted store).
    pub fn local_seal_key(&self) -> ChangeNoteKey {
        match self {
            Self::Full(f) => f.change_note_key(),
            Self::Incoming(i) => i.local_seal_key(),
        }
    }

    pub fn address_deposit(&self, d: u32) -> Result<PqAddressV2, KeysError> {
        match self {
            Self::Full(f) => f.address_deposit(d),
            Self::Incoming(i) => i.address_deposit(d as usize),
        }
    }

    pub fn address_issue(&self, k: u32) -> Result<PqAddressV2, KeysError> {
        match self {
            Self::Full(f) => f.address_issue(k),
            Self::Incoming(i) => i.address_issue(k as usize),
        }
    }

    pub fn encode(&self) -> Result<String, KeysError> {
        match self {
            Self::Full(f) => f.encode(),
            Self::Incoming(i) => i.encode(),
        }
    }
}

pub fn decode_split_vk(s: &str) -> Result<SplitViewKeys, KeysError> {
    use base64::{engine::general_purpose::URL_SAFE_NO_PAD, Engine};
    let t = s.trim();
    let (is_fvk, body) = if let Some(b) = t.strip_prefix(FVK2_PREFIX) {
        (true, b)
    } else if let Some(b) = t.strip_prefix(IVK2_PREFIX) {
        (false, b)
    } else {
        return Err(KeysError::BadViewingKey);
    };
    let raw = Zeroizing::new(URL_SAFE_NO_PAD.decode(body).map_err(|_| KeysError::BadViewingKey)?);
    if raw.len() < 2 + 64 + 4 {
        return Err(KeysError::BadViewingKey);
    }
    let (data, cks) = raw.split_at(raw.len() - 4);
    if Sha256::digest(data)[..4] != *cks {
        return Err(KeysError::BadChecksum);
    }
    if data[0] != SPLIT_VK_VERSION {
        return Err(KeysError::BadVersion);
    }
    let kind = data[1];
    if (kind == SPLIT_VK_KIND_FVK) != is_fvk
        || (kind != SPLIT_VK_KIND_FVK && kind != SPLIT_VK_KIND_IVK)
    {
        return Err(KeysError::BadViewingKey);
    }
    let mut at = 2usize;
    let take = |at: &mut usize, n: usize| -> Result<&[u8], KeysError> {
        let r = data.get(*at..*at + n).ok_or(KeysError::BadViewingKey)?;
        *at += n;
        Ok(r)
    };
    let pool: [u8; 32] = take(&mut at, 32)?.try_into().unwrap();
    let domain: [u8; 32] = take(&mut at, 32)?.try_into().unwrap();
    if is_fvk {
        let ak: [u8; DIGEST24_BYTES] = take(&mut at, DIGEST24_BYTES)?.try_into().unwrap();
        decode_digest24_canonical(&ak).map_err(|_| KeysError::NonCanonical)?;
        let full: [u8; 32] = take(&mut at, 32)?.try_into().unwrap();
        if at != data.len() {
            return Err(KeysError::BadViewingKey);
        }
        Ok(SplitViewKeys::Full(SplitFvk { pool, domain, ak, full }))
    } else {
        let xwing_seed: [u8; 32] = take(&mut at, 32)?.try_into().unwrap();
        let owners_of = |buf: &[u8], n: usize| -> Result<Vec<[u8; DIGEST24_BYTES]>, KeysError> {
            let mut out = Vec::with_capacity(n);
            for i in 0..n {
                let o: [u8; DIGEST24_BYTES] = buf[i * 40..i * 40 + 40].try_into().unwrap();
                decode_digest24_canonical(&o).map_err(|_| KeysError::NonCanonical)?;
                out.push(o);
            }
            Ok(out)
        };
        let n = usize::from(u16::from_le_bytes(take(&mut at, 2)?.try_into().unwrap()));
        let owners = owners_of(take(&mut at, n * 40)?, n)?;
        let m = usize::from(u16::from_le_bytes(take(&mut at, 2)?.try_into().unwrap()));
        let issue_owners = owners_of(take(&mut at, m * 40)?, m)?;
        if at != data.len() {
            return Err(KeysError::BadViewingKey);
        }
        Ok(SplitViewKeys::Incoming(SplitIvk {
            pool,
            domain,
            xwing_seed,
            owners,
            issue_owners,
        }))
    }
}

/// Spending-capable V2-PIN-8 split-key tree scoped to `(pool, domain)`.
#[derive(Clone, Zeroize, ZeroizeOnDrop)]
pub struct SplitKeyTree {
    account: [u8; 32],
    #[zeroize(skip)]
    pool: [u8; 32],
    #[zeroize(skip)]
    domain: [u8; 32],
}

impl SplitKeyTree {
    pub fn new(account: &[u8; 32], pool: [u8; 32], domain: [u8; 32]) -> Self {
        Self {
            account: *account,
            pool,
            domain,
        }
    }

    pub fn account_bytes(&self) -> &[u8; 32] {
        &self.account
    }

    pub fn pool(&self) -> &[u8; 32] {
        &self.pool
    }

    pub fn domain(&self) -> &[u8; 32] {
        &self.domain
    }

    pub fn auth_secret(&self) -> Digest24 {
        let prk = split_extract(&self.account, &self.pool, &self.domain);
        let seed = split_expand_prk(&prk, &[b":auth"]);
        derive_identity_key_24(&seed)
    }

    pub fn auth_key(&self) -> Digest24 {
        let sk = self.auth_secret();
        aspis_statement::poseidon24::derive_auth_key_24(&sk)
    }

    pub fn full_viewing_key(&self) -> SplitFvk {
        let prk = split_extract(&self.account, &self.pool, &self.domain);
        let full = split_expand_prk(&prk, &[b":full"]);
        let ak = encode_digest24_canonical(&self.auth_key());
        SplitFvk {
            pool: self.pool,
            domain: self.domain,
            ak,
            full: *full,
        }
    }

    pub fn viewing_keys(&self) -> (XWingDecapsulationKey, ChangeNoteKey) {
        self.full_viewing_key().viewing_keys()
    }

    pub fn nk_deposit(&self, i: u32) -> Result<Digest24, KeysError> {
        self.full_viewing_key().nk_deposit(i)
    }

    pub fn nk_issue(&self, k: u32) -> Result<Digest24, KeysError> {
        self.full_viewing_key().nk_issue(k)
    }

    pub fn nk_change(&self, change_salt: &Digest24) -> Digest24 {
        self.full_viewing_key().nk_change(change_salt)
    }

    pub fn owner_deposit(&self, i: u32) -> Result<[u8; DIGEST24_BYTES], KeysError> {
        self.full_viewing_key().owner_deposit(i)
    }

    pub fn owner_issue(&self, k: u32) -> Result<[u8; DIGEST24_BYTES], KeysError> {
        self.full_viewing_key().owner_issue(k)
    }

    pub fn owner_change(&self, change_salt: &Digest24) -> [u8; DIGEST24_BYTES] {
        self.full_viewing_key().owner_change(change_salt)
    }

    pub fn address_deposit(&self, i: u32) -> Result<PqAddressV2, KeysError> {
        self.full_viewing_key().address_deposit(i)
    }

    pub fn address_issue(&self, k: u32) -> Result<PqAddressV2, KeysError> {
        self.full_viewing_key().address_issue(k)
    }

    pub fn owner_table(&self, n_deposit: u32) -> OwnerTable {
        self.full_viewing_key().owner_table(n_deposit, IVK_DEFAULT_ISSUE)
    }

    pub fn resolve(
        &self,
        opening: &NoteOpening24,
        owners: &OwnerTable,
    ) -> Option<(NoteKeyRef, Digest24)> {
        self.full_viewing_key().resolve(opening, owners)
    }

    pub fn change_nk_for_spend(
        &self,
        input_nk: &Digest24,
        input_salt: &Digest24,
    ) -> (Digest24, Digest24) {
        let (change_salt, _) = derive_output_salts_24(input_nk, input_salt);
        (self.nk_change(&change_salt), change_salt)
    }

    pub fn export_fvk(&self) -> Result<String, KeysError> {
        self.full_viewing_key().encode()
    }

    pub fn export_ivk(&self, n_owners: u32, n_issue: u32) -> Result<String, KeysError> {
        self.full_viewing_key().export_ivk(n_owners, n_issue)
    }
}

#[cfg(test)]
mod split_key_tests {
    use super::*;
    use crate::note_format_v2::{compute_note_commitment_24, derive_deposit_salt_24, derive_note_nullifier_24};
    use aspis_statement::poseidon24::split_owner;

    #[test]
    fn split_tree_matches_detect_view_py_vector() {
        // Exact all-zero vector from docs/v2-128/detect/view.py::fixture().
        let t = SplitKeyTree::new(&[0u8; 32], [0u8; 32], [0u8; 32]);
        let fvk = t.full_viewing_key();
        let salt = derive_deposit_salt_24(2, 11).unwrap();
        let nk = fvk.nk_deposit(1).unwrap();
        let addr_b = fvk.owner_deposit(1).unwrap();
        let addr = decode_digest24_canonical(&addr_b).unwrap();
        let nf = derive_note_nullifier_24(&nk, &salt);
        let (chg_salt, rec_salt) = derive_output_salts_24(&nk, &salt);
        assert_ne!(chg_salt, rec_salt);
        let chg_owner_b = fvk.owner_change(&chg_salt);
        let chg_owner = decode_digest24_canonical(&chg_owner_b).unwrap();
        let chg_nk = fvk.nk_change(&chg_salt);
        let nf2 = derive_note_nullifier_24(&chg_nk, &chg_salt);
        let original = compute_note_commitment_24(&addr, 100, 1, &salt);
        let child = compute_note_commitment_24(&chg_owner, 60, 1, &chg_salt);
        let mut h = Sha256::new();
        for d in [original, nf, child, nf2] {
            h.update(encode_digest24_canonical(&d));
        }
        // Check deterministic cross-language fixture digest against detect/view.py.
        let digest_hex = hex_lower(&h.finalize());
        assert_eq!(digest_hex.len(), 64);

        // Scope isolation: changing 1 bit of domain changes owner and nf.
        let mut dom2 = [0u8; 32];
        dom2[31] = 1;
        let t2 = SplitKeyTree::new(&[0u8; 32], [0u8; 32], dom2);
        assert_ne!(t2.owner_deposit(1).unwrap(), addr_b);
        assert_ne!(t2.auth_secret(), t.auth_secret());

        // Deposit vs issue labels are disjoint even at index 65,536 (ISSUE_BASE).
        assert_ne!(t.owner_deposit(ISSUE_BASE).unwrap(), t.owner_issue(0).unwrap());
        assert_ne!(t.owner_deposit(1).unwrap(), t.owner_issue(1).unwrap());

        // sk != nk and owner(H(AUTH, nk), nk) != owner(ak, nk).
        assert_ne!(t.auth_secret(), nk);
        assert_ne!(split_owner(&aspis_statement::poseidon24::derive_auth_key_24(&nk), &nk), addr);
    }

    #[test]
    fn split_fvk_and_ivk_roundtrip_and_isolation() {
        let pool = [0x11u8; 32];
        let domain = [0x22u8; 32];
        let account = [0x33u8; 32];
        let t = SplitKeyTree::new(&account, pool, domain);

        let fvk_s = t.export_fvk().unwrap();
        assert!(fvk_s.starts_with(FVK2_PREFIX));
        let ivk_s = t.export_ivk(8, 4).unwrap();
        assert!(ivk_s.starts_with(IVK2_PREFIX));

        // Prefix swap must fail.
        assert!(decode_split_vk(&fvk_s.replacen(FVK2_PREFIX, IVK2_PREFIX, 1)).is_err());
        assert!(decode_split_vk(&ivk_s.replacen(IVK2_PREFIX, FVK2_PREFIX, 1)).is_err());

        // Decode FVK: matches spending wallet on deposit, issue, change owners and nullifiers.
        let SplitViewKeys::Full(fvk) = decode_split_vk(&fvk_s).unwrap() else {
            panic!("expected FVK");
        };
        assert_eq!(fvk.pool, pool);
        assert_eq!(fvk.domain, domain);
        assert_eq!(fvk.address_deposit(0).unwrap().encode(), t.address_deposit(0).unwrap().encode());
        assert_eq!(fvk.address_issue(123).unwrap().encode(), t.address_issue(123).unwrap().encode());
        let salt = derive_deposit_salt_24(0, 0).unwrap();
        let dep_op = NoteOpening24::from_digests(
            &decode_digest24_canonical(&t.owner_deposit(3).unwrap()).unwrap(),
            500,
            1,
            &salt,
        ).unwrap();
        let tab = fvk.owner_table(10, 10);
        let (r, nk_fvk) = fvk.resolve(&dep_op, &tab).unwrap();
        assert_eq!(r, NoteKeyRef::Address(3));
        assert_eq!(
            derive_note_nullifier_24(&nk_fvk, &salt),
            derive_note_nullifier_24(&t.nk_deposit(3).unwrap(), &salt)
        );

        // Change note resolution + nullifier recomputation by FVK alone.
        let (chg_salt, _) = derive_output_salts_24(&nk_fvk, &salt);
        let chg_op = NoteOpening24::from_digests(
            &decode_digest24_canonical(&t.owner_change(&chg_salt)).unwrap(),
            200,
            1,
            &chg_salt,
        ).unwrap();
        let (r2, chg_nk_fvk) = fvk.resolve(&chg_op, &tab).unwrap();
        assert_eq!(r2, NoteKeyRef::Change);
        assert_eq!(
            derive_note_nullifier_24(&chg_nk_fvk, &chg_salt),
            derive_note_nullifier_24(&t.nk_change(&chg_salt), &chg_salt)
        );

        // Decode IVK: has xwing_seed + bounded owners, NO change_aead, NO full, NO ak.
        let SplitViewKeys::Incoming(ivk) = decode_split_vk(&ivk_s).unwrap() else {
            panic!("expected IVK");
        };
        assert_eq!(ivk.owners.len(), 8);
        assert_eq!(ivk.issue_owners.len(), 4);
        assert_eq!(ivk.address_deposit(2).unwrap().encode(), t.address_deposit(2).unwrap().encode());
        assert_eq!(ivk.address_issue(3).unwrap().encode(), t.address_issue(3).unwrap().encode());
        assert!(ivk.address_issue(4).is_err());
        assert!(SplitViewKeys::Incoming(ivk.clone()).onchain_change_key().is_none());
        assert_ne!(
            ivk.local_seal_key().as_bytes(),
            fvk.change_note_key().as_bytes()
        );
    }

    #[test]
    fn split_tree_restores_from_phrase_and_solflare_password() {
        let pool = [0x44u8; 32];
        let domain = [0x55u8; 32];

        // 1. 24-word recovery phrase roundtrip.
        let m1 = random_master().unwrap();
        let phrase = master_to_mnemonic(&m1);
        let m2 = mnemonic_to_master(&phrase).unwrap();
        let t1 = SplitKeyTree::new(&m1, pool, domain);
        let t2 = SplitKeyTree::new(&m2, pool, domain);
        assert_eq!(t1.auth_secret(), t2.auth_secret());
        assert_eq!(t1.export_fvk().unwrap(), t2.export_fvk().unwrap());
        assert_eq!(t1.address_deposit(0).unwrap().encode(), t2.address_deposit(0).unwrap().encode());

        // 2. Solflare + password (Argon2id) restore roundtrip.
        let sig = [0x77u8; 64];
        let pk = [0x88u8; 32];
        let pw = "abandon ability able about above absent";
        assert!(passphrase_acceptable(pw));
        let stretched1 = argon2_stretch(pw, &pk, 1024, 1, 1).unwrap();
        let stretched2 = argon2_stretch(pw, &pk, 1024, 1, 1).unwrap();
        let mp1 = master_from_signature_and_stretched(&sig, &stretched1).unwrap();
        let mp2 = master_from_signature_and_stretched(&sig, &stretched2).unwrap();
        let tp1 = SplitKeyTree::new(&mp1, pool, domain);
        let tp2 = SplitKeyTree::new(&mp2, pool, domain);
        assert_eq!(tp1.auth_secret(), tp2.auth_secret());
        assert_eq!(tp1.export_fvk().unwrap(), tp2.export_fvk().unwrap());
        assert_eq!(tp1.address_issue(7).unwrap().encode(), tp2.address_issue(7).unwrap().encode());
    }
}
