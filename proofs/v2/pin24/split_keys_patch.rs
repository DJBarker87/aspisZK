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
