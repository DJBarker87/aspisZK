//! The wallet engine: identity, scanning, deposits, payments, split payments, relayer and Kora
//! submission, self-submission, history and disclosure. This is the implementation formerly in
//! `cli-wallet/src/main.rs`; `cli_wallet_v2` and the public API in this crate both call it.

#![allow(clippy::too_many_arguments)]
// `#[derive(ZeroizeOnDrop)]` on `WalletIdentity` expands to assignments rustc reports as unread.
#![allow(unused_assignments)]

macro_rules! err {
    ($($t:tt)*) => { $crate::error::Error::Protocol(format!($($t)*)) };
}
macro_rules! note {
    ($cx:expr, $($t:tt)*) => { $cx.note(format!($($t)*)) };
}


use aspis_core::digest::LegacyHashFn;
use aspis_pool::pair_forest_w24::{
    decode_pair_forest_deposit_w24_instruction,
    encode_pair_forest_deposit_w24_instruction_with_payload,
    pool_v1_pair_forest_nullifier_marker_24_address, NULLIFIER_MARKER_24_BYTES,
    NULLIFIER_MARKER_24_MAGIC, POOL_V24_DEPOSIT_HEADER_BYTES, POOL_V24_DEPOSIT_MAGIC,
    W24_BUMP_HINTS_BYTES,
};
use aspis_pool::{
    pool_v1_pair_forest_lane_address, pool_v1_root_page_address, LEGACY_SPL_TOKEN_PROGRAM_ID,
    NATIVE_SOL_ASSET_MINT, NATIVE_SOL_TOKEN_PROGRAM_ID,
};
use aspis_pq_notes::{ChangeNoteKey, XWingDecapsulationKey};
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::f5w24_format::PROOF_BYTES;
use aspis_r1_cost_probe::f5w24_one_tx;
use aspis_r1_cost_probe::f5w24_prover::prove_f5w24_with_nonce_store;
use aspis_r1_cost_probe::transport::Variant;
use aspis_statement::pool_v1::f5w24_types::{
    pair_forest_output_lane_24, PairForestLaneState24, PairForestTerminalRequest24,
    PaymentPublic24, LANE_ACCOUNT_24_BYTES, MAGIC_REQUEST_24, PAIR_CAPACITY_24,
    ROOT_PAGE_24_CAPACITY, TERMINAL_REQUEST_24_BYTES,
};
use aspis_statement::poseidon24::{decode_digest24_canonical, encode_digest24_canonical, Digest24};
use base64::{engine::general_purpose::STANDARD, Engine};
use serde_json::{json, Value};
use solana_program::{
    hash::Hash,
    instruction::{AccountMeta, Instruction},
    message::{v0, VersionedMessage},
    pubkey::Pubkey,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    str::FromStr,
    sync::{Arc, Mutex},
    thread,
    time::{Duration, Instant},
};
use crate::ctx::{req, Ctx, Opts};
use crate::error::{Error, Result};
use crate::signer::{checked_sign, Signer as TxSigner};
use crate::store::{NonceLog, Unlock as UnlockSecret, DEFAULT_PBKDF2_ROUNDS, IDENTITY_FILE, WITNESS_FILE};
use v2_browser_wallet::{
    balance_summary_v2::summarize_balance_24_with_skipped,
    envelope_v2::{
        decode_carrier_24, encrypt_change_note_24, CHANGE_ENVELOPE_24_BYTES, opfs_open_bytes, opfs_seal_bytes,
        scan_note_24_resilient, NoteContext24, ScanPayloadOutcome24,
    },
    keys_v2::{
        decode_ivk, decode_split_vk, encode_ivk,
        master_from_signature_and_password, master_to_mnemonic, mnemonic_to_master, pick_uniform_sufficient, random_master, KeyScheme, KeyTree,
        NoteKeyRef, OwnerTable, SplitKeyTree, SplitViewKeys, ViewKeys, FVK2_PREFIX, GAP_LIMIT,
        IVK2_PREFIX, IVK_DEFAULT_OWNERS, IVK_DEFAULT_ISSUE,
    },
    history_v2::{
        disclosure_package, outgoing_history, spent_inputs, verify_disclosure, Candidate, SpendEvent,
    },
    local_payment_v2::{
        dg24, forest24, hex, prepare_24, read_all_8_lanes_24, root_and_path_24, unhex, unhex_fixed,
        destination_amount_from_facts_24, verify_settlement_24, Deployment24, ReadRpc24, DEFAULT_DOMAIN,
    },
    note_format_v2::{
        compute_note_commitment_24,
        construct_transfer_outputs_split_24,
        construct_withdrawal_change_split_24, derive_deposit_salt_24, derive_note_nullifier_24, owner_key_from_nullifier_key_24, NoteOpening24,
        DIGEST24_BYTES,
    },
    pq_address_v2::PqAddressV2,
    received_v2::{ReceivedNoteBook24, ReceivedNoteEntry24},
};
use zeroize::{ZeroizeOnDrop, Zeroizing};

const V2_RELAY_MAGIC: &[u8; 8] = b"AS2REL01";
const COMPUTE_BUDGET: &str = "ComputeBudget111111111111111111111111111111";
const NOOP_PROGRAM: &str = "noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV";
const STRICT_CU_LIMIT: u32 = 1_299_999;

// ============================================================================
// Wallet identity (zeroised on drop, encrypted on disk as ASID v1)
// ============================================================================

/// How this wallet holds its keys.
enum Keys {
    /// Key tree (`tree-v1`) or the pre-R10 single-seed scheme (`legacy`), both rebuilt from a master.
    Tree(KeyTree),
    /// Version-2 identity files (before the key tree): derived keys only, no master.
    LegacyFixed { nk: Digest24 },
    /// Incoming viewing key: decrypts and shows received notes, cannot spend.
    Watch(ViewKeys),
    /// V2-PIN-8 split-key spending tree scoped to `(pool_account, domain)`.
    SplitTree(SplitKeyTree),
    /// V2-PIN-8 split-key watch-only wallet (`aspisfvk2:` detects every spend by nullifier; `aspisivk2:` incoming only).
    SplitWatch(SplitViewKeys),
}

// The derive expands to field assignments that rustc reports as unread.
#[derive(ZeroizeOnDrop)]
pub(crate) struct WalletIdentity {
    #[zeroize(skip)]
    keys: Keys,
    #[zeroize(skip)]
    mode: String,
    change_key_hex: String,
    xwing_seed_hex: String,
    #[zeroize(skip)]
    owner_hex: String,
    #[zeroize(skip)]
    view_public_hex: String,
    #[zeroize(skip)]
    xwing_public_hex: String,
    #[zeroize(skip)]
    address: String,
    #[zeroize(skip)]
    fingerprint: String,
    #[zeroize(skip)]
    pool: String,
    #[zeroize(skip)]
    mint: String,
}

impl WalletIdentity {
    fn from_keys(keys: Keys, mode: &str, pool: &str, mint: &str) -> Result<Self> {
        let (xw_sk, ck, owner_bytes) = match &keys {
            Keys::Tree(t) => {
                let (x, c) = t.viewing_keys();
                (x, c, t.owner_addr(0).map_err(|e| err!("{e:?}"))?)
            }
            Keys::LegacyFixed { .. } => {
                return Err("legacy fixed identities are loaded, not created".into());
            }
            Keys::Watch(v) => (
                v.xwing_sk(),
                v.change_note_key(),
                *v.owners.first().ok_or("viewing key carries no owners")?,
            ),
            Keys::SplitTree(t) => {
                let (x, c) = t.viewing_keys();
                (x, c, t.owner_deposit(0).map_err(|e| err!("{e:?}"))?)
            }
            Keys::SplitWatch(v) => {
                let a0 = v.address_deposit(0).map_err(|e| err!("{e:?}"))?;
                (v.xwing_sk(), v.local_seal_key(), *a0.owner_key())
            }
        };
        let xw_pk = xw_sk.public_key();
        let pq_addr = PqAddressV2::new(owner_bytes, xw_pk).map_err(|e| err!("{e:?}"))?;
        Ok(Self {
            keys,
            mode: mode.to_string(),
            change_key_hex: hex(ck.as_bytes()),
            xwing_seed_hex: hex(xw_sk.to_seed_bytes()),
            owner_hex: hex(&owner_bytes),
            view_public_hex: hex(xw_pk.as_bytes()),
            xwing_public_hex: hex(xw_pk.as_bytes()),
            address: pq_addr.encode(),
            fingerprint: pq_addr.fingerprint_grouped(),
            pool: pool.to_string(),
            mint: mint.to_string(),
        })
    }

    fn from_master(
        scheme: KeyScheme,
        master: &[u8; 32],
        mode: &str,
        pool: &str,
        mint: &str,
    ) -> Result<Self> {
        Self::from_keys(Keys::Tree(KeyTree::new(scheme, master)), mode, pool, mint)
    }

    fn from_split_master(
        master_seed: &[u8; 32],
        pool_account: [u8; 32],
        domain: [u8; 32],
        mode: &str,
        pool: &str,
        mint: &str,
    ) -> Result<Self> {
        Self::from_keys(
            Keys::SplitTree(SplitKeyTree::new(master_seed, pool_account, domain)),
            mode,
            pool,
            mint,
        )
    }

    fn is_watch_only(&self) -> bool {
        matches!(self.keys, Keys::Watch(_) | Keys::SplitWatch(_))
    }

    fn is_split_fvk_watch(&self) -> bool {
        matches!(self.keys, Keys::SplitWatch(SplitViewKeys::Full(_)))
    }

    fn is_split_ivk_watch(&self) -> bool {
        matches!(self.keys, Keys::SplitWatch(SplitViewKeys::Incoming(_)))
    }

    fn onchain_change_key(&self) -> Result<Option<ChangeNoteKey>> {
        match &self.keys {
            Keys::SplitWatch(v) => Ok(v.onchain_change_key()),
            _ => Ok(Some(self.change_key()?)),
        }
    }

    fn auth_secret(&self) -> Result<Digest24> {
        match &self.keys {
            Keys::SplitTree(t) => Ok(t.auth_secret()),
            _ => Err("wallet does not hold a V2-PIN-8 split authentication secret".into()),
        }
    }

    fn auth_key(&self) -> Result<Digest24> {
        match &self.keys {
            Keys::SplitTree(t) => Ok(t.auth_key()),
            Keys::SplitWatch(SplitViewKeys::Full(f)) => Ok(f.ak_digest()),
            _ => Err("wallet does not hold a V2-PIN-8 authentication key".into()),
        }
    }

    fn require_spending(&self) -> Result<()> {
        if self.is_watch_only() {
            Err(Error::WatchOnly)
        } else {
            Ok(())
        }
    }

    fn scheme_tag(&self) -> &'static str {
        match &self.keys {
            Keys::Tree(t) => t.scheme_tag(),
            Keys::LegacyFixed { .. } => "legacy-keys",
            Keys::Watch(_) => "watch",
            Keys::SplitTree(_) => "split-v1",
            Keys::SplitWatch(SplitViewKeys::Full(_)) => "split-watch-fvk",
            Keys::SplitWatch(SplitViewKeys::Incoming(_)) => "split-watch-ivk",
        }
    }

    fn to_json_bytes(&self) -> Result<Zeroizing<Vec<u8>>> {
        let mut doc = json!({
            "version": 4,
            "note_format": "v2-pin8",
            "scheme": self.scheme_tag(),
            "mode": self.mode,
            "pool": self.pool,
            "mint": self.mint,
        });
        match &self.keys {
            Keys::Tree(t) => doc["master"] = json!(hex(t.master_bytes())),
            Keys::Watch(v) => {
                doc["ivk"] = json!(encode_ivk(v).map_err(|e| err!("{e:?}"))?);
            }
            Keys::SplitTree(t) => {
                doc["master"] = json!(hex(t.account_bytes()));
                doc["pool_account"] = json!(hex(t.pool()));
                doc["domain"] = json!(hex(t.domain()));
            }
            Keys::SplitWatch(v) => {
                doc["vk"] = json!(v.encode().map_err(|e| err!("{e:?}"))?);
            }
            Keys::LegacyFixed { .. } => return Err("legacy fixed identity is read-only".into()),
        }
        let vec = serde_json::to_vec(&doc).map_err(|e| Error::Protocol(e.to_string()))?;
        Ok(Zeroizing::new(vec))
    }

    fn save_encrypted(&self, cx: &Ctx, secret: &UnlockSecret, rounds: u32) -> Result<()> {
        let raw = self.to_json_bytes()?;
        let sealed = crate::store::seal_identity_bytes(&raw, secret, rounds)?;
        cx.store.replace(IDENTITY_FILE, &sealed)
    }

    fn load_encrypted(cx: &Ctx, secret: &UnlockSecret) -> Result<Self> {
        let sealed = cx
            .store
            .read(IDENTITY_FILE)?
            .ok_or_else(|| Error::Store("no wallet in this store (identity.enc missing)".into()))?;
        let raw = crate::store::open_identity_bytes(&sealed, secret)?;
        let v: Value =
            serde_json::from_slice(&raw).map_err(|_| "corrupt decrypted identity".to_string())?;
        let s = |k: &str| -> Result<String> {
            v.get(k)
                .and_then(Value::as_str)
                .map(|x| x.to_string())
                .ok_or_else(|| err!("missing {k}"))
        };
        let pool = s("pool")?;
        let mint = s("mint")?;
        match v.get("version").and_then(Value::as_u64) {
            Some(4) => {
                let mode = s("mode")?;
                match s("scheme")?.as_str() {
                    "split-v1" => {
                        let master: [u8; 32] = unhex_fixed(&s("master")?)?;
                        let pool_acct: [u8; 32] = unhex_fixed(&s("pool_account")?)?;
                        let domain: [u8; 32] = unhex_fixed(&s("domain")?)?;
                        Self::from_split_master(&master, pool_acct, domain, &mode, &pool, &mint)
                    }
                    "split-watch-fvk" | "split-watch-ivk" => {
                        let vk = decode_split_vk(&s("vk")?).map_err(|e| err!("{e:?}"))?;
                        Self::from_keys(Keys::SplitWatch(vk), &mode, &pool, &mint)
                    }
                    other => Err(err!("unsupported v4 identity scheme {other}")),
                }
            }
            Some(3) => {
                let mode = s("mode")?;
                match s("scheme")?.as_str() {
                    "tree-v1" | "legacy" => {
                        let scheme = if s("scheme")? == "legacy" {
                            KeyScheme::Legacy
                        } else {
                            KeyScheme::TreeV1
                        };
                        let master: [u8; 32] = unhex_fixed(&s("master")?)?;
                        Self::from_master(scheme, &master, &mode, &pool, &mint)
                    }
                    "watch" => {
                        let ivk = decode_ivk(&s("ivk")?).map_err(|e| err!("{e:?}"))?;
                        Self::from_keys(Keys::Watch(ivk), &mode, &pool, &mint)
                    }
                    other => Err(err!("unsupported identity scheme {other}")),
                }
            }
            Some(2) => {
                // Identity files written before the key tree: one spending key, derived keys only.
                let nk_bytes: [u8; DIGEST24_BYTES] = unhex_fixed(&s("nullifier_key")?)?;
                let nk = decode_digest24_canonical(&nk_bytes).map_err(|_| "bad stored nk")?;
                Ok(Self {
                    keys: Keys::LegacyFixed { nk },
                    mode: "legacy-v2-file".into(),
                    pool,
                    mint,
                    owner_hex: s("owner")?,
                    change_key_hex: s("change_key")?,
                    view_public_hex: s("view_public")?,
                    xwing_seed_hex: s("xwing_seed")?,
                    xwing_public_hex: s("xwing_public")?,
                    address: s("address")?,
                    fingerprint: s("fingerprint")?,
                })
            }
            _ => Err("unsupported identity payload version".into()),
        }
    }

    fn public_json(&self) -> Value {
        json!({
            "note_format": "v2-pin8",
            "scheme": self.scheme_tag(),
            "mode": self.mode,
            "watch_only": self.is_watch_only(),
            "pool": self.pool,
            "mint": self.mint,
            "owner": self.owner_hex,
            "view_public": self.view_public_hex,
            "xwing_public": self.xwing_public_hex,
            "address": self.address,
            "fingerprint": self.fingerprint,
        })
    }

    fn change_key(&self) -> Result<ChangeNoteKey> {
        let b: [u8; 32] = unhex_fixed(&self.change_key_hex)?;
        Ok(ChangeNoteKey::from_bytes(b))
    }

    fn xwing_sk(&self) -> Result<XWingDecapsulationKey> {
        let b: [u8; 32] = unhex_fixed(&self.xwing_seed_hex)?;
        Ok(XWingDecapsulationKey::from_seed(b))
    }

    /// Receiving address `d` (`aspis1...`).
    fn address_at(&self, d: u32) -> Result<PqAddressV2> {
        match &self.keys {
            Keys::Tree(t) => t.address(d).map_err(|e| err!("{e:?}")),
            Keys::Watch(v) => v.address(d as usize).map_err(|e| err!("{e:?}")),
            Keys::SplitTree(t) => t.address_deposit(d).map_err(|e| err!("{e:?}")),
            Keys::SplitWatch(v) => v.address_deposit(d).map_err(|e| err!("{e:?}")),
            Keys::LegacyFixed { .. } => {
                if d == 0 {
                    PqAddressV2::decode(&self.address).map_err(|e| err!("{e:?}"))
                } else {
                    Err("this wallet has a single address (migrate to a new-mode account)".into())
                }
            }
        }
    }

    fn owner_at(&self, d: u32) -> Result<[u8; DIGEST24_BYTES]> {
        Ok(*self.address_at(d)?.owner_key())
    }

    fn can_derive_more_addresses(&self) -> bool {
        matches!(&self.keys, Keys::SplitTree(_)) || matches!(&self.keys, Keys::Tree(t) if t.scheme() == KeyScheme::TreeV1)
    }

    fn owner_table(&self) -> OwnerTable {
        match &self.keys {
            Keys::Tree(t) => t.owner_table(GAP_LIMIT + 1),
            Keys::Watch(v) => v.owner_table(),
            Keys::SplitTree(t) => t.owner_table(GAP_LIMIT + 1),
            Keys::SplitWatch(SplitViewKeys::Full(f)) => f.owner_table(GAP_LIMIT + 1, IVK_DEFAULT_ISSUE),
            Keys::SplitWatch(SplitViewKeys::Incoming(i)) => i.owner_table(),
            Keys::LegacyFixed { .. } => {
                let mut t = OwnerTable::default();
                if let Ok(o) = unhex_fixed::<DIGEST24_BYTES>(&self.owner_hex) {
                    t.push(o);
                }
                t
            }
        }
    }

    /// Resolve the spending key (and its address index when it belongs to a receiving address)
    /// of a recovered note. `None` for watch-only wallets and for foreign notes.
    fn resolve_nk(
        &self,
        opening: &NoteOpening24,
        table: &OwnerTable,
    ) -> Option<(String, Digest24)> {
        match &self.keys {
            Keys::Tree(t) => t.resolve(opening, table).map(|(r, nk)| {
                (
                    match r {
                        NoteKeyRef::Address(d) => format!("addr:{d}"),
                        NoteKeyRef::Issue(k) => format!("issue:{k}"),
                        NoteKeyRef::Change => "chg".to_string(),
                        NoteKeyRef::Legacy => "legacy".to_string(),
                    },
                    nk,
                )
            }),
            Keys::LegacyFixed { nk } => {
                let o = encode_digest24_canonical(&owner_key_from_nullifier_key_24(nk));
                (o == *opening.owner_key_bytes()).then(|| ("legacy".to_string(), *nk))
            }
            Keys::SplitTree(t) => t.resolve(opening, table).map(|(r, nk)| (
                match r {
                    NoteKeyRef::Address(d) => format!("addr:{d}"),
                    NoteKeyRef::Issue(k) => format!("issue:{k}"),
                    NoteKeyRef::Change => "chg".to_string(),
                    NoteKeyRef::Legacy => "legacy".to_string(),
                },
                nk,
            )),
            Keys::SplitWatch(SplitViewKeys::Full(f)) => f.resolve(opening, table).map(|(r, nk)| (
                match r {
                    NoteKeyRef::Address(d) => format!("addr:{d}"),
                    NoteKeyRef::Issue(k) => format!("issue:{k}"),
                    NoteKeyRef::Change => "chg".to_string(),
                    NoteKeyRef::Legacy => "legacy".to_string(),
                },
                nk,
            )),
            Keys::Watch(_) | Keys::SplitWatch(SplitViewKeys::Incoming(_)) => None,
        }
    }

    /// Spending key of a stored note (re-resolved from its opening, never stored on disk).
    fn nk_for_note(&self, note: &Value, table: &OwnerTable) -> Result<Digest24> {
        let owner: [u8; DIGEST24_BYTES] = unhex_fixed(note["owner"].as_str().ok_or("note owner")?)?;
        let salt: [u8; DIGEST24_BYTES] = unhex_fixed(note["salt"].as_str().ok_or("note salt")?)?;
        let value = note["value"].as_u64().ok_or("note value")? as u32;
        let asset = note["asset"].as_u64().ok_or("note asset")? as u32;
        let opening = NoteOpening24::new(owner, value, asset, salt).map_err(|e| err!("{e:?}"))?;
        self.resolve_nk(&opening, table)
            .map(|(_, nk)| nk)
            .ok_or_else(|| Error::from("no spending key for this note"))
    }

    /// Change spending key for a spend of `(input_nk, input_salt)`; legacy keys reuse `input_nk`.
    fn change_nk(&self, input_nk: &Digest24, input_salt: &Digest24) -> Result<Digest24> {
        match &self.keys {
            Keys::Tree(t) => Ok(t.change_nk_for_spend(input_nk, input_salt).0),
            Keys::LegacyFixed { nk } => Ok(*nk),
            Keys::SplitTree(t) => Ok(t.change_nk_for_spend(input_nk, input_salt).0),
            Keys::Watch(_) | Keys::SplitWatch(_) => Err(Error::WatchOnly),
        }
    }

    fn export_ivk(&self, n_owners: u32) -> Result<String> {
        match &self.keys {
            Keys::SplitTree(t) => t.export_ivk(n_owners, IVK_DEFAULT_ISSUE).map_err(|e| err!("{e:?}")),
            Keys::SplitWatch(SplitViewKeys::Full(f)) => f.export_ivk(n_owners, IVK_DEFAULT_ISSUE).map_err(|e| err!("{e:?}")),
            Keys::SplitWatch(SplitViewKeys::Incoming(i)) => i.encode().map_err(|e| err!("{e:?}")),
            Keys::Tree(t) => t.export_ivk(n_owners).map_err(|e| err!("{e:?}")),
            Keys::Watch(v) => {
                let n = (n_owners as usize).min(v.owners.len());
                encode_ivk(&ViewKeys {
                    xwing_seed: v.xwing_seed,
                    change_key: v.change_key,
                    tag_key: None,
                    owners: v.owners[..n].to_vec(),
                    issue_owners: v.issue_owners.clone(),
                })
                .map_err(|e| err!("{e:?}"))
            }
            Keys::LegacyFixed { .. } => {
                let xs: [u8; 32] = unhex_fixed(&self.xwing_seed_hex)?;
                let ck: [u8; 32] = unhex_fixed(&self.change_key_hex)?;
                let o: [u8; DIGEST24_BYTES] = unhex_fixed(&self.owner_hex)?;
                encode_ivk(&ViewKeys {
                    xwing_seed: xs,
                    change_key: ck,
                    tag_key: None,
                    owners: vec![o],
                    issue_owners: Vec::new(),
                })
                .map_err(|e| err!("{e:?}"))
            }
        }
    }

    /// Full viewing key: the incoming viewing key plus the spend-visibility key. Key-tree
    /// wallets only (a pre-tree wallet writes untagged change envelopes).
    fn export_fvk(&self, n_owners: u32) -> Result<String> {
        match &self.keys {
            Keys::SplitTree(t) => t.export_fvk().map_err(|e| err!("{e:?}")),
            Keys::SplitWatch(SplitViewKeys::Full(f)) => f.encode().map_err(|e| err!("{e:?}")),
            Keys::Tree(t) if t.scheme() == KeyScheme::TreeV1 => {
                t.export_fvk(n_owners).map_err(|e| err!("{e:?}"))
            }
            Keys::Watch(v) if v.tag_key.is_some() => {
                let n = (n_owners as usize).min(v.owners.len());
                encode_ivk(&ViewKeys {
                    xwing_seed: v.xwing_seed,
                    change_key: v.change_key,
                    tag_key: v.tag_key,
                    owners: v.owners[..n].to_vec(),
                    issue_owners: v.issue_owners.clone(),
                })
                .map_err(|e| err!("{e:?}"))
            }
            _ => Err("this wallet cannot produce a full viewing key (needs a key-tree account)".into()),
        }
    }

    /// Spend-visibility key, when this wallet holds one.
    fn tag_key(&self) -> Option<[u8; 32]> {
        match &self.keys {
            Keys::Tree(t) if t.scheme() == KeyScheme::TreeV1 => Some(*t.tag_key()),
            Keys::Watch(v) => v.tag_key,
            _ => None,
        }
    }
}

fn save_store(cx: &Ctx, id: &WalletIdentity, doc: &Value) -> Result<()> {
    let ck = id.change_key()?;
    let raw = crate::store::seal_witness_store(doc, &ck, &id.owner_hex, &id.pool, &id.mint)?;
    cx.store.replace(WITNESS_FILE, &raw)
}

fn load_store(cx: &Ctx, id: &WalletIdentity) -> Result<Value> {
    let ck = id.change_key()?;
    let raw = cx
        .store
        .read(WITNESS_FILE)?
        .ok_or_else(|| Error::Store("witness store missing".into()))?;
    crate::store::open_witness_store(&raw, &ck, &id.owner_hex, &id.pool, &id.mint)
}

fn deployment_from_store(store: &Value) -> Result<Value> {
    Ok(json!({
        "deployment": {
            "pool": store["pool"],
            "mint": store["mint"],
            "token_program": store["token_program"],
            "registry_program": store["registry"],
            "verifier": store["verifier"],
            "upload": store["upload"],
            "pool_account": store["pool_account"],
            "asset_id": store["asset_id"],
            "unit": store["unit"],
            "domain": store["domain"],
        }
    }))
}

// ============================================================================
// HTTP / JSON-RPC helpers (never print URLs)
// ============================================================================

fn curl_json(
    cx: &Ctx,
    url: &str,
    method: &str,
    content_type: Option<&str>,
    body: Option<&[u8]>,
    timeout_secs: u64,
) -> Result<(u16, Vec<u8>)> {
    cx.http(url, method, content_type, body, timeout_secs)
}

pub(crate) struct CliRpc {
    cx: Ctx,
    endpoint: String,
    genesis_verified: bool,
    confirmed_reads: bool,
    cached_accounts: BTreeMap<(Pubkey, Pubkey), Vec<u8>>,
}

impl CliRpc {
    fn new(cx: &Ctx, endpoint: String) -> Self {
        Self {
            cx: cx.clone(),
            endpoint,
            genesis_verified: false,
            confirmed_reads: false,
            cached_accounts: BTreeMap::new(),
        }
    }

    fn clone_client(&self) -> Self {
        Self::new(&self.cx, self.endpoint.clone())
    }

    fn commitment(&self) -> &'static str {
        if self.confirmed_reads {
            "confirmed"
        } else {
            "finalized"
        }
    }

    fn call(&self, method: &str, params: Value) -> Result<Value> {
        let body = json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params})
            .to_string()
            .into_bytes();
        let (status, resp) =
            curl_json(&self.cx, &self.endpoint, "POST", Some("application/json"), Some(&body), 60)?;
        let rpc_err = |detail: String| Error::Rpc { method: method.to_string(), detail };
        if status != 200 {
            return Err(rpc_err(format!("HTTP {status}")));
        }
        let v: Value = serde_json::from_slice(&resp).map_err(|_| rpc_err("bad JSON".into()))?;
        if !v["error"].is_null() {
            return Err(rpc_err(format!("error: {}", v["error"])));
        }
        Ok(v["result"].clone())
    }
}

impl ReadRpc24 for CliRpc {
    fn read_owned(&mut self, address: Pubkey, owner: Pubkey) -> std::result::Result<Vec<u8>, String> {
        if !self.confirmed_reads {
            if let Some(hit) = self.cached_accounts.remove(&(address, owner)) {
                return Ok(hit);
            }
        }
        let commit = self.commitment();
        let v = self.call(
            "getAccountInfo",
            json!([address.to_string(), {"encoding": "base64", "commitment": commit}]),
        )?;
        let val = &v["value"];
        if val.is_null() {
            return Err(format!("account {address} missing"));
        }
        if val["owner"].as_str() != Some(&owner.to_string()) {
            return Err(format!("account {address} owner mismatch"));
        }
        let b64 = val["data"][0].as_str().ok_or("account data missing")?;
        STANDARD.decode(b64).map_err(|e| e.to_string())
    }

    fn read_owned_many(
        &mut self,
        addresses: &[Pubkey],
        owner: Pubkey,
    ) -> Vec<std::result::Result<Vec<u8>, String>> {
        if !self.confirmed_reads
            && !addresses.is_empty()
            && addresses
                .iter()
                .all(|a| self.cached_accounts.contains_key(&(*a, owner)))
        {
            return addresses
                .iter()
                .map(|a| Ok(self.cached_accounts.remove(&(*a, owner)).unwrap()))
                .collect();
        }
        let commit = self.commitment();
        let keys: Vec<String> = addresses.iter().map(|a| a.to_string()).collect();
        let Ok(v) = self.call(
            "getMultipleAccounts",
            json!([keys, {"encoding": "base64", "commitment": commit}]),
        ) else {
            return addresses
                .iter()
                .map(|_| Err("getMultipleAccounts failed".into()))
                .collect();
        };
        let Some(arr) = v["value"].as_array() else {
            return addresses
                .iter()
                .map(|_| Err("bad getMultipleAccounts response".into()))
                .collect();
        };
        if arr.len() != addresses.len() {
            return addresses
                .iter()
                .map(|_| Err("mismatched getMultipleAccounts length".into()))
                .collect();
        }
        let owner_s = owner.to_string();
        arr.iter()
            .zip(addresses.iter())
            .map(|(val, addr)| {
                if val.is_null() {
                    return Err(format!("account {addr} missing"));
                }
                if val["owner"].as_str() != Some(&owner_s) {
                    return Err(format!("account {addr} owner mismatch"));
                }
                let b64 = val["data"][0].as_str().ok_or("account data missing")?;
                STANDARD.decode(b64).map_err(|e| e.to_string())
            })
            .collect()
    }

    fn read_program_accounts(
        &mut self,
        program: Pubkey,
        data_size: u64,
        memcmp_offset: usize,
        memcmp_b58: &str,
    ) -> std::result::Result<Vec<(Pubkey, Vec<u8>)>, String> {
        let commit = self.commitment();
        let v = self.call(
            "getProgramAccounts",
            json!([
                program.to_string(),
                {
                    "encoding": "base64",
                    "commitment": commit,
                    "filters": [
                        {"dataSize": data_size},
                        {"memcmp": {"offset": memcmp_offset, "bytes": memcmp_b58}}
                    ]
                }
            ]),
        )?;
        let arr = v.as_array().ok_or("bad getProgramAccounts response")?;
        let mut out = Vec::with_capacity(arr.len());
        for row in arr {
            let pk = Pubkey::from_str(row["pubkey"].as_str().ok_or("pubkey")?)
                .map_err(|e| e.to_string())?;
            if row["account"]["owner"].as_str() != Some(&program.to_string()) {
                continue;
            }
            let b64 = row["account"]["data"][0].as_str().ok_or("data")?;
            let bytes = STANDARD.decode(b64).map_err(|e| e.to_string())?;
            out.push((pk, bytes));
        }
        Ok(out)
    }

    fn balance(&mut self, address: Pubkey) -> std::result::Result<u64, String> {
        let commit = self.commitment();
        let v = self.call(
            "getBalance",
            json!([address.to_string(), {"commitment": commit}]),
        )?;
        v["value"].as_u64().ok_or_else(|| "missing balance".into())
    }
}

fn un58(s: &str) -> Result<Vec<u8>> {
    let alphabet = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let mut digits = vec![0u32];
    for b in s.bytes() {
        let mut carry = alphabet
            .iter()
            .position(|x| *x == b)
            .ok_or("invalid base58 char")? as u32;
        for d in &mut digits {
            carry += *d * 58;
            *d = carry % 256;
            carry /= 256;
        }
        while carry > 0 {
            digits.push(carry % 256);
            carry /= 256;
        }
    }
    while digits.last() == Some(&0) {
        digits.pop();
    }
    let mut out = vec![0u8; s.bytes().take_while(|b| *b == b'1').count()];
    out.extend(digits.into_iter().rev().map(|x| x as u8));
    Ok(out)
}

fn b58(input: &[u8]) -> String {
    const ALPHABET: &[u8; 58] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let zeros = input.iter().take_while(|&&b| b == 0).count();
    let mut digits = Vec::<u8>::new();
    for &byte in input {
        let mut carry = u32::from(byte);
        for d in digits.iter_mut() {
            carry += u32::from(*d) << 8;
            *d = (carry % 58) as u8;
            carry /= 58;
        }
        while carry > 0 {
            digits.push((carry % 58) as u8);
            carry /= 58;
        }
    }
    let mut out = String::with_capacity(zeros + digits.len());
    for _ in 0..zeros {
        out.push('1');
    }
    for &d in digits.iter().rev() {
        out.push(ALPHABET[d as usize] as char);
    }
    out
}


fn cu_limit_ix(limit: u32) -> Instruction {
    let mut data = vec![2u8];
    data.extend_from_slice(&limit.to_le_bytes());
    Instruction {
        program_id: Pubkey::from_str(COMPUTE_BUDGET).unwrap(),
        accounts: vec![],
        data,
    }
}

fn frame_relay_body(
    req: &PairForestTerminalRequest24,
    afterstate_bytes: &[u8],
    proof: &[u8],
    bump_hints: &[u8; 4],
    carrier: &[u8],
) -> Result<Vec<u8>> {
    let req_bytes = req.encode().map_err(|e| err!("{e:?}"))?;
    let carrier_len = u16::try_from(carrier.len()).map_err(|_| "carrier too large")?;
    let mut body = Vec::with_capacity(
        8 + req_bytes.len() + afterstate_bytes.len() + proof.len() + 4 + 2 + carrier.len(),
    );
    body.extend_from_slice(V2_RELAY_MAGIC);
    body.extend_from_slice(&req_bytes);
    body.extend_from_slice(afterstate_bytes);
    body.extend_from_slice(proof);
    body.extend_from_slice(bump_hints);
    body.extend_from_slice(&carrier_len.to_le_bytes());
    body.extend_from_slice(carrier);
    Ok(body)
}

fn verify_genesis(rpc: &mut CliRpc, store: &Value) -> Result<()> {
    if rpc.genesis_verified {
        return Ok(());
    }
    if let Some(expected) = store.get("expected_genesis").and_then(Value::as_str) {
        if !expected.is_empty() {
            let actual = rpc.call("getGenesisHash", json!([]))?;
            if actual.as_str() != Some(expected) {
                return Err("genesis hash mismatch".into());
            }
        }
    }
    rpc.genesis_verified = true;
    Ok(())
}

// ============================================================================
// Per-entry pending-change sealing (in addition to full ASW3 encryption)
// ============================================================================

fn save_pending_change(
    store: &mut Value,
    id: &WalletIdentity,
    input_cm: &str,
    value: u32,
    salt_hex: &str,
    asset_id: u32,
) -> Result<()> {
    let pt = Zeroizing::new(json!({"value": value, "salt": salt_hex, "asset": asset_id}).to_string());
    let ck = id.change_key()?;
    let ct = opfs_seal_bytes(&ck, &format!("chg:{input_cm}"), pt.as_bytes())
        .map_err(|e| err!("{e:?}"))?;
    if !store.get("pending_changes").map(Value::is_object).unwrap_or(false) {
        store["pending_changes"] = json!({});
    }
    store["pending_changes"][input_cm] = json!(hex(&ct));
    Ok(())
}

fn load_pending_change(
    store: &Value,
    id: &WalletIdentity,
    input_cm: &str,
) -> Result<Option<(u32, String, u32)>> {
    let Some(ct_hex) = store
        .get("pending_changes")
        .and_then(|m| m.get(input_cm))
        .and_then(Value::as_str)
    else {
        return Ok(None);
    };
    let ck = id.change_key()?;
    let ct = unhex(ct_hex)?;
    let pt = Zeroizing::new(
        opfs_open_bytes(&ck, &format!("chg:{input_cm}"), &ct).map_err(|e| err!("{e:?}"))?,
    );
    let v: Value =
        serde_json::from_slice(&pt).map_err(|_| "corrupt pending change".to_string())?;
    Ok(Some((
        v["value"].as_u64().ok_or("pending value")? as u32,
        v["salt"].as_str().ok_or("pending salt")?.to_string(),
        v["asset"].as_u64().ok_or("pending asset")? as u32,
    )))
}

fn clear_pending_change(store: &mut Value, input_cm: &str) {
    if let Some(m) = store.get_mut("pending_changes").and_then(Value::as_object_mut) {
        m.remove(input_cm);
    }
}

// ============================================================================
// Unknown-outcome guard: a pending record is written before every relayer submission
// ============================================================================

fn pending_spend_lane(nf_hex: &str) -> Result<usize> {
    let nb: [u8; DIGEST24_BYTES] = unhex_fixed(nf_hex)?;
    let nf = decode_digest24_canonical(&nb).map_err(|_| "bad nullifier")?;
    Ok(usize::from(pair_forest_output_lane_24(&nf).map_err(|e| err!("{e:?}"))?))
}

fn record_pending_spend(
    cx: &Ctx,
    id: &WalletIdentity,
    store: &mut Value,
    nf_hex: &str,
    input_cm: &str,
) -> Result<()> {
    let lane = pending_spend_lane(nf_hex)?;
    let count = store["lane_sequences"][lane].as_u64().unwrap_or(0);
    if !store["pending_spends"].is_array() {
        store["pending_spends"] = json!([]);
    }
    let arr = store["pending_spends"].as_array_mut().unwrap();
    arr.retain(|r| r["nullifier"].as_str() != Some(nf_hex));
    arr.push(json!({"nullifier": nf_hex, "commitment": input_cm, "lane": lane, "lane_count": count}));
    save_store(cx, id, store)
}

fn clear_pending_spend(cx: &Ctx, id: &WalletIdentity, store: &mut Value, nf_hex: &str) -> Result<()> {
    if let Some(arr) = store["pending_spends"].as_array_mut() {
        arr.retain(|r| r["nullifier"].as_str() != Some(nf_hex));
    }
    save_store(cx, id, store)
}

/// Drop pending records the latest scan resolves (nullifier spent, or the output lane moved
/// past the submission so the staged statement can no longer settle); refuse while any remains.
fn resolve_pending_spends(cx: &Ctx, id: &WalletIdentity, store: &mut Value) -> Result<()> {
    let spent: BTreeSet<String> = store["spent_nullifiers"]
        .as_array()
        .cloned()
        .unwrap_or_default()
        .into_iter()
        .filter_map(|x| x.as_str().map(String::from))
        .collect();
    let recs = store["pending_spends"].as_array().cloned().unwrap_or_default();
    let mut keep: Vec<Value> = Vec::new();
    for r in recs {
        let nf = r["nullifier"].as_str().unwrap_or("");
        let lane = r["lane"].as_u64().unwrap_or(0) as usize;
        let was = r["lane_count"].as_u64().unwrap_or(0);
        let now = store["lane_sequences"][lane].as_u64().unwrap_or(0);
        if spent.contains(nf) || now > was {
            continue;
        }
        keep.push(r);
    }
    let changed = store["pending_spends"].as_array().map(|a| a.len()).unwrap_or(0) != keep.len();
    if changed {
        store["pending_spends"] = json!(keep.clone());
        save_store(cx, id, store)?;
    }
    if !keep.is_empty() {
        return Err(err!(
            "outcome unknown: a previous payment ({} pending) is neither spent on chain nor superseded by a lane advance; new payments are blocked. Wait for the relayer, run `scan`, and retry",
            keep.len()
        ));
    }
    Ok(())
}

// ============================================================================
// Core scan logic (incremental finalized cursor + bulk 8-lane + bulk markers)
// ============================================================================

pub(crate) fn cmd_scan_inner(
    cx: &Ctx,
    id: &WalletIdentity,
    store: &mut Value,
    rpc: &mut CliRpc,
) -> Result<Value> {
    verify_genesis(rpc, store)?;
    sweep_recorded_session_keys(cx, id, rpc);
    let pool = Pubkey::from_str(store["pool"].as_str().ok_or("pool")?).map_err(|e| Error::Protocol(e.to_string()))?;
    let mint = Pubkey::from_str(store["mint"].as_str().ok_or("mint")?).map_err(|e| Error::Protocol(e.to_string()))?;
    let token_program =
        Pubkey::from_str(store["token_program"].as_str().ok_or("token_program")?)
            .map_err(|e| Error::Protocol(e.to_string()))?;
    let asset_id = store["asset_id"].as_u64().ok_or("asset_id")? as u32;
    let unit = store["unit"].as_u64().ok_or("unit")?;
    let domain: [u8; 32] = unhex_fixed(store["domain"].as_str().ok_or("domain")?)?;
    let d = Deployment24 {
        pool,
        mint,
        token_program,
        registry_program: Pubkey::from_str(store["registry"].as_str().ok_or("registry")?)
            .map_err(|e| Error::Protocol(e.to_string()))?,
        verifier: Pubkey::from_str(store["verifier"].as_str().ok_or("verifier")?)
            .map_err(|e| Error::Protocol(e.to_string()))?,
        upload: Pubkey::from_str(store["upload"].as_str().ok_or("upload")?)
            .map_err(|e| Error::Protocol(e.to_string()))?,
        domain,
        asset_id,
        unit,
        profile: v2_browser_wallet::local_payment_v2::DEFAULT_PROFILE,
        release: v2_browser_wallet::local_payment_v2::DEFAULT_RELEASE,
    };
    let master = d.master();

    // 1. Bulk fetch all 8 lanes + finalized context slot.
    let lanes_res = rpc.call(
        "getProgramAccounts",
        json!([
            d.pool.to_string(),
            {
                "encoding": "base64",
                "commitment": "finalized",
                "withContext": true,
                "filters": [
                    {"dataSize": LANE_ACCOUNT_24_BYTES},
                    {"memcmp": {"offset": 40, "bytes": master.to_string()}}
                ]
            }
        ]),
    )?;
    let through_slot = lanes_res["context"]["slot"].as_u64().ok_or("lanes slot")?;
    let mut live_lanes: BTreeMap<usize, PairForestLaneState24> = BTreeMap::new();
    for row in lanes_res["value"].as_array().ok_or("lanes value")? {
        if row["account"]["owner"].as_str() != Some(&d.pool.to_string()) {
            return Err("lane owner mismatch".into());
        }
        let raw = STANDARD
            .decode(row["account"]["data"][0].as_str().ok_or("lane data")?)
            .map_err(|e| Error::Protocol(e.to_string()))?;
        let lane = PairForestLaneState24::decode(&raw).map_err(|e| err!("{e:?}"))?;
        let expected = pool_v1_pair_forest_lane_address(&d.pool, &master, lane.lane_id)
            .map_err(|_| "lane PDA")?
            .0;
        if row["pubkey"].as_str() != Some(&expected.to_string()) {
            return Err("lane PDA mismatch".into());
        }
        live_lanes.insert(usize::from(lane.lane_id), lane);
    }
    if live_lanes.len() != 8 {
        return Err(err!("expected 8 lanes, got {}", live_lanes.len()));
    }

    // 2. Bulk fetch all B1 nullifier markers (never single-account probes).
    let marker_b58 = b58(NULLIFIER_MARKER_24_MAGIC);
    let markers_res = rpc.call(
        "getProgramAccounts",
        json!([
            d.pool.to_string(),
            {
                "encoding": "base64",
                "commitment": "finalized",
                "withContext": true,
                "minContextSlot": through_slot,
                "filters": [
                    {"dataSize": NULLIFIER_MARKER_24_BYTES},
                    {"memcmp": {"offset": 0, "bytes": marker_b58}}
                ]
            }
        ]),
    )?;
    let mut spent: BTreeSet<[u8; DIGEST24_BYTES]> = BTreeSet::new();
    for row in markers_res["value"].as_array().ok_or("markers value")? {
        if row["account"]["owner"].as_str() != Some(&d.pool.to_string()) {
            continue;
        }
        let raw = STANDARD
            .decode(row["account"]["data"][0].as_str().ok_or("marker data")?)
            .map_err(|e| Error::Protocol(e.to_string()))?;
        if raw.len() == NULLIFIER_MARKER_24_BYTES && &raw[0..8] == NULLIFIER_MARKER_24_MAGIC {
            let nf: [u8; DIGEST24_BYTES] = raw[8..48].try_into().unwrap();
            if decode_digest24_canonical(&nf).is_err() {
                continue;
            }
            if let Ok((expected, _)) =
                pool_v1_pair_forest_nullifier_marker_24_address(&d.pool, &master, &nf)
            {
                if row["pubkey"].as_str() == Some(&expected.to_string()) {
                    spent.insert(nf);
                }
            }
        }
    }

    // 3. Incremental transaction history fetch since last_signature (ascending replay order).
    let last_sig = store
        .get("last_signature")
        .and_then(Value::as_str)
        .map(|s| s.to_string());
    let creation_slot = store
        .get("creation_slot")
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let mut new_sigs: Vec<String> = Vec::new();
    let mut before: Option<String> = None;
    loop {
        let mut opts = json!({"commitment": "finalized", "limit": 1000});
        if let Some(ref u) = last_sig {
            opts["until"] = json!(u);
        }
        if let Some(ref b) = before {
            opts["before"] = json!(b);
        }
        let page = rpc.call("getSignaturesForAddress", json!([master.to_string(), opts]))?;
        let arr = page.as_array().ok_or("bad getSignaturesForAddress")?;
        if arr.is_empty() {
            break;
        }
        for row in arr {
            let slot = row["slot"].as_u64().unwrap_or(0);
            if slot > through_slot || slot < creation_slot {
                continue;
            }
            if !row["err"].is_null() {
                continue;
            }
            if let Some(sig) = row["signature"].as_str() {
                new_sigs.push(sig.to_string());
            }
        }
        before = arr
            .last()
            .and_then(|r| r["signature"].as_str())
            .map(|s| s.to_string());
        if arr.len() < 1000 {
            break;
        }
    }
    let newest_sig = new_sigs.first().cloned().or_else(|| last_sig.clone());
    new_sigs.reverse();

    let mut events: Vec<String> = store["events"]
        .as_array()
        .cloned()
        .unwrap_or_default()
        .into_iter()
        .filter_map(|x| x.as_str().map(|s| s.to_string()))
        .collect();
    let mut counts = [0u64; 8];
    if let Some(arr) = store["lane_sequences"].as_array() {
        for (i, v) in arr.iter().take(8).enumerate() {
            counts[i] = v.as_u64().unwrap_or(0);
        }
    }
    let mut seen_sigs: BTreeSet<String> = store["seen_signatures"]
        .as_array()
        .cloned()
        .unwrap_or_default()
        .into_iter()
        .filter_map(|x| x.as_str().map(|s| s.to_string()))
        .collect();
    let watch_only = id.is_watch_only();
    let mut table = id.owner_table();
    let mut stored_notes: Vec<Value> = store["recovered_notes"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    let mut skipped_payloads: Vec<Value> = store["skipped_payloads"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    let mut total_carriers = store["carriers"].as_u64().unwrap_or(0) as usize;
    let mut total_txs = store["transactions"].as_u64().unwrap_or(0) as usize;

    let xw_sk = id.xwing_sk()?;
    let change_key = id.onchain_change_key()?;
    let mut new_events_count = 0usize;
    let mut spend_events: Vec<SpendEvent> = store["spend_events"]
        .as_array()
        .map(|a| a.iter().filter_map(|v| SpendEvent::from_json(v).ok()).collect())
        .unwrap_or_default();

    // Decrypted candidate notes of this scan (owner resolution happens after the history
    // walk so that a note at a higher receiving-address index cannot be missed because it
    // appears before the note that extends the gap window).
    struct Decoded {
        event_id: u64,
        cm: [u8; DIGEST24_BYTES],
        lane: usize,
        slot: u64,
        opening: NoteOpening24,
        from_payload: bool,
        change_kind: bool,
    }
    let mut decoded: Vec<Decoded> = Vec::new();
    for (i, u) in store["unresolved"].as_array().cloned().unwrap_or_default().iter().enumerate() {
        let owner: [u8; DIGEST24_BYTES] = unhex_fixed(u["owner"].as_str().ok_or("unres owner")?)?;
        let salt: [u8; DIGEST24_BYTES] = unhex_fixed(u["salt"].as_str().ok_or("unres salt")?)?;
        let opening = NoteOpening24::new(
            owner,
            u["value"].as_u64().ok_or("unres value")? as u32,
            u["asset"].as_u64().ok_or("unres asset")? as u32,
            salt,
        )
        .map_err(|e| err!("{e:?}"))?;
        decoded.push(Decoded {
            event_id: (1u64 << 40) + i as u64,
            cm: unhex_fixed(u["commitment"].as_str().ok_or("unres cm")?)?,
            lane: u["lane"].as_u64().unwrap_or(0) as usize,
            slot: u["slot"].as_u64().unwrap_or(0),
            opening,
            from_payload: true,
            change_kind: u["change_kind"].as_bool().unwrap_or(false),
        });
    }
    let mut event_id: u64 = 0;

    for (n_sig, sig) in new_sigs.iter().enumerate() {
        if n_sig % 25 == 0 || n_sig + 1 == new_sigs.len() {
            cx.emit(crate::events::Event::Sync { processed: n_sig as u64 + 1, total: new_sigs.len() as u64 });
        }
        if !seen_sigs.insert(sig.clone()) {
            continue;
        }
        let tx = rpc.call(
            "getTransaction",
            json!([sig, {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 1}]),
        )?;
        if tx.is_null() || tx["meta"].is_null() || !tx["meta"]["err"].is_null() {
            continue;
        }
        total_txs += 1;
        let slot = tx["slot"].as_u64().unwrap_or(0);
        let msg = &tx["transaction"]["message"];
        let mut keys = msg["accountKeys"].as_array().ok_or("accountKeys")?.clone();
        for grp in ["writable", "readonly"] {
            if let Some(extra) = tx["meta"]["loadedAddresses"][grp].as_array() {
                keys.extend(extra.clone());
            }
        }
        let ixs = msg["instructions"].as_array().ok_or("instructions")?;
        for (pos, ix) in ixs.iter().enumerate() {
            let prog_idx = ix["programIdIndex"].as_u64().ok_or("progIdx")? as usize;
            if keys.get(prog_idx).and_then(Value::as_str) != Some(&d.pool.to_string()) {
                continue;
            }
            let data = un58(ix["data"].as_str().ok_or("ix data")?)?;
            let acct0_idx = ix["accounts"][0].as_u64().ok_or("acct0")? as usize;
            if keys.get(acct0_idx).and_then(Value::as_str) != Some(&master.to_string()) {
                continue;
            }
            let mut payloads: Vec<([u8; DIGEST24_BYTES], u64, Vec<u8>)> = Vec::new();
            let mut public_dep: Option<([u8; DIGEST24_BYTES], NoteOpening24)> = None;
            let lane: usize;

            if data.starts_with(&POOL_V24_DEPOSIT_MAGIC) {
                let dep = decode_pair_forest_deposit_w24_instruction(&data)
                    .map_err(|e| err!("{e:?}"))?;
                lane = usize::from(dep.lane_id);
                let leaf_idx = counts[lane];
                if dep.expected_leaf_index != leaf_idx {
                    return Err("deposit expected_leaf_index mismatch during scan".into());
                }
                let dep_salt =
                    derive_deposit_salt_24(dep.lane_id, leaf_idx).map_err(|e| err!("{e:?}"))?;
                let cm = compute_note_commitment_24(&dep.owner_key, dep.amount, d.asset_id, &dep_salt);
                let cm_bytes = encode_digest24_canonical(&cm);
                let enc = &data[POOL_V24_DEPOSIT_HEADER_BYTES
                    ..POOL_V24_DEPOSIT_HEADER_BYTES + usize::from(dep.encrypted_note_payload_len)];
                if !enc.is_empty() {
                    payloads.push((cm_bytes, leaf_idx * 2, enc.to_vec()));
                }
                if let Ok(op) =
                    NoteOpening24::from_digests(&dep.owner_key, dep.amount, d.asset_id, &dep_salt)
                {
                    public_dep = Some((cm_bytes, op));
                }
            } else if data.len() == TERMINAL_REQUEST_24_BYTES + W24_BUMP_HINTS_BYTES
                && data.starts_with(MAGIC_REQUEST_24)
            {
                let req = PairForestTerminalRequest24::decode(&data[..TERMINAL_REQUEST_24_BYTES])
                    .map_err(|e| err!("{e:?}"))?;
                if req.pool != d.pool.to_bytes() {
                    return Err("terminal pool mismatch".into());
                }
                lane = usize::from(
                    pair_forest_output_lane_24(&req.payment.nullifier())
                        .map_err(|e| err!("{e:?}"))?,
                );
                let (pmaster, domain_b, is_wd, deliv, rcm, ccm) = match req.payment {
                    PaymentPublic24::PrivateTransfer(p) => (
                        p.pool,
                        p.deployment_domain,
                        false,
                        p.delivery_digest,
                        Some(p.recipient_commitment),
                        p.change_commitment,
                    ),
                    PaymentPublic24::Withdrawal(p) => (
                        p.pool,
                        p.deployment_domain,
                        true,
                        p.delivery_digest,
                        None,
                        p.change_commitment,
                    ),
                };
                if pmaster != master.to_bytes() || domain_b != d.domain {
                    return Err("terminal master/domain mismatch".into());
                }
                let mut chg_env: Option<Vec<u8>> = None;
                if let Some(prev) = pos.checked_sub(1).and_then(|p| ixs.get(p)) {
                    let cp = prev["programIdIndex"].as_u64().ok_or("carrier prog")? as usize;
                    let raw = un58(prev["data"].as_str().ok_or("carrier data")?)?;
                    if raw.starts_with(b"ASC8")
                        && keys.get(cp).and_then(Value::as_str) == Some(NOOP_PROGRAM)
                    {
                        match decode_carrier_24(&raw, is_wd, &deliv) {
                            Ok((rec_ct, chg_ct)) => {
                                chg_env = Some(chg_ct.to_vec());
                                if let (Some(rcm_d), Some(rct)) = (rcm, rec_ct) {
                                    payloads.push((
                                        encode_digest24_canonical(&rcm_d),
                                        counts[lane] * 2,
                                        rct.to_vec(),
                                    ));
                                }
                                payloads.push((
                                    encode_digest24_canonical(&ccm),
                                    counts[lane] * 2 + u64::from(rcm.is_some()),
                                    chg_ct.to_vec(),
                                ));
                            }
                            Err(e) => {
                                skipped_payloads.push(json!({
                                    "signature": sig,
                                    "lane": lane,
                                    "reason": format!("Carrier:{e:?}")
                                }));
                            }
                        }
                    }
                }
                spend_events.push(SpendEvent::from_request(sig, slot, &req, chg_env.as_deref()));
            } else {
                continue;
            }

            events.push(hex(&data));
            counts[lane] += 1;
            new_events_count += 1;
            event_id += 1;

            for (cm_bytes, note_index, payload) in payloads {
                total_carriers += 1;
                let ctx = NoteContext24::new(master.to_bytes(), d.domain, note_index, cm_bytes)
                    .map_err(|e| err!("{e:?}"))?;
                match scan_note_24_resilient(Some(&xw_sk), change_key.as_ref(), &ctx, &payload) {
                    ScanPayloadOutcome24::Recovered(opening) => {
                        decoded.push(Decoded {
                            event_id,
                            cm: cm_bytes,
                            lane,
                            slot,
                            opening,
                            from_payload: true,
                            change_kind: payload.len() == CHANGE_ENVELOPE_24_BYTES,
                        });
                    }
                    ScanPayloadOutcome24::NotForKeys => {}
                    ScanPayloadOutcome24::SkippedMalformed(reason) => {
                        skipped_payloads.push(json!({
                            "signature": sig,
                            "lane": lane,
                            "reason": format!("{reason:?}")
                        }));
                    }
                }
            }
            if let Some((cm_bytes, opening)) = public_dep {
                decoded.push(Decoded {
                    event_id,
                    cm: cm_bytes,
                    lane,
                    slot,
                    opening,
                    from_payload: false,
                    change_kind: false,
                });
            }
        }
    }


    // Owner resolution to a fixpoint over the receiving-address window (gap limit
    // `GAP_LIMIT` past the highest matched address), then classification inputs.
    let mut high_water = store["address_high_water"].as_u64().unwrap_or(0) as u32;
    match &id.keys {
        Keys::Tree(t) => table.extend_for(t, high_water),
        Keys::SplitTree(t) => t.full_viewing_key().extend_deposit_table(&mut table, high_water),
        Keys::SplitWatch(SplitViewKeys::Full(f)) => f.extend_deposit_table(&mut table, high_water),
        _ => {}
    }
    let mut resolved_notes: Vec<Value> = Vec::new();
    let mut unresolved_out: Vec<Value> = Vec::new();
    loop {
        resolved_notes.clear();
        unresolved_out.clear();
        let table_len_before = table.total_len();
        let mut found_events: BTreeSet<u64> = BTreeSet::new();
        for c in &decoded {
            if !c.from_payload && found_events.contains(&c.event_id) {
                continue;
            }
            let (key_ref, nf_bytes): (String, [u8; DIGEST24_BYTES]) = if watch_only && !id.is_split_fvk_watch() {
                let ours = (!id.is_split_ivk_watch() && c.change_kind)
                    || table.index_of(c.opening.owner_key_bytes()).is_some()
                    || table.issue_index_of(c.opening.owner_key_bytes()).is_some();
                if !ours {
                    continue;
                }
                if let Some(i) = table.index_of(c.opening.owner_key_bytes()) {
                    high_water = high_water.max(i);
                }
                ("watch".to_string(), c.cm)
            } else if let Some((kr, nk)) = id.resolve_nk(&c.opening, &table) {
                if let Some(rest) = kr.strip_prefix("addr:") {
                    let dd: u32 = rest.parse().unwrap_or(0);
                    high_water = high_water.max(dd);
                    match &id.keys {
                        Keys::Tree(t) => table.extend_for(t, dd),
                        Keys::SplitTree(t) => t.full_viewing_key().extend_deposit_table(&mut table, dd),
                        Keys::SplitWatch(SplitViewKeys::Full(f)) => f.extend_deposit_table(&mut table, dd),
                        _ => {}
                    }
                }
                if let Some(rest) = kr.strip_prefix("issue:") {
                    let kk: u32 = rest.parse().unwrap_or(0);
                    match &id.keys {
                        Keys::Tree(t) => table.extend_issue_for(t, kk),
                        Keys::SplitTree(t) => t.full_viewing_key().extend_issue_table(&mut table, kk),
                        Keys::SplitWatch(SplitViewKeys::Full(f)) => f.extend_issue_table(&mut table, kk),
                        _ => {}
                    }
                }
                let nf = derive_note_nullifier_24(&nk, &c.opening.salt());
                (kr, encode_digest24_canonical(&nf))
            } else {
                if c.from_payload {
                    unresolved_out.push(json!({
                        "owner": hex(c.opening.owner_key_bytes()),
                        "salt": hex(c.opening.salt_bytes()),
                        "value": c.opening.value(),
                        "asset": c.opening.asset_id(),
                        "commitment": hex(&c.cm),
                        "lane": c.lane,
                        "slot": c.slot,
                        "change_kind": c.change_kind,
                    }));
                }
                continue;
            };
            if c.from_payload {
                found_events.insert(c.event_id);
            }
            resolved_notes.push(json!({
                "owner": hex(c.opening.owner_key_bytes()),
                "salt": hex(c.opening.salt_bytes()),
                "value": c.opening.value(),
                "asset": c.opening.asset_id(),
                "commitment": hex(&c.cm),
                "nullifier": hex(&nf_bytes),
                "key_ref": key_ref,
                "lane": c.lane,
                "slot": c.slot,
                "received_at": c.slot,
            }));
        }
        if table.total_len() == table_len_before {
            break;
        }
    }
    stored_notes.extend(resolved_notes);
    store["unresolved"] = json!(unresolved_out);
    store["address_high_water"] = json!(high_water);
    if let Some(cur) = store["next_address"].as_u64() {
        if (cur as u32) <= high_water && !table.is_empty() {
            store["next_address"] = json!(high_water + 1);
        }
    }

    // 4. Reconstruct full width-24 forest and verify ALL 8 lane leaf counts and roots match snapshot.
    let ev_vals: Vec<Value> = events.iter().map(|s| json!(s)).collect();
    let forest = forest24(&ev_vals, asset_id)?;
    for lidx in 0..8usize {
        let live = &live_lanes[&lidx];
        let (recomputed_root, _) = root_and_path_24(&forest[lidx], 0);
        if counts[lidx] != live.tree.next_leaf_index {
            return Err(err!(
                "lane {lidx} count mismatch: scanned {} != live {}",
                counts[lidx], live.tree.next_leaf_index
            ));
        }
        if recomputed_root != live.tree.root {
            return Err(err!(
                "lane {lidx} root mismatch against finalized snapshot"
            ));
        }
    }

    // A full viewing key cannot compute nullifiers, but recognises the spent input of each
    // tagged spend; the commitment stands in for the nullifier of a watch-only note.
    if watch_only {
        if let Some(tk) = id.tag_key() {
            for cm in spent_inputs(&spend_events, &stored_notes, &tk).keys() {
                spent.insert(*cm);
            }
        }
    }

    // 5. Deduplicate & classify notes (Q6 A rule).
    let mut dedup_seen = BTreeSet::new();
    let mut entries = Vec::new();
    for n in &stored_notes {
        let cm_s = n["commitment"].as_str().unwrap_or("");
        let slot = n["slot"].as_u64().unwrap_or(0);
        if !dedup_seen.insert((cm_s.to_string(), slot)) {
            continue;
        }
        let cm_b: [u8; DIGEST24_BYTES] = unhex_fixed(cm_s)?;
        let nf_b: [u8; DIGEST24_BYTES] = unhex_fixed(n["nullifier"].as_str().ok_or("nf")?)?;
        entries.push(ReceivedNoteEntry24 {
            commitment: cm_b,
            nullifier: nf_b,
            value: n["value"].as_u64().ok_or("val")? as u32,
            asset_id: n["asset"].as_u64().ok_or("asset")? as u32,
            meta: n.clone(),
        });
    }
    let summary = summarize_balance_24_with_skipped(
        entries,
        spent.clone(),
        total_carriers,
        total_txs,
        skipped_payloads.clone(),
    )
    .map_err(|e| err!("{e}"))?;

    // 6. Atomically seal and persist encrypted ASW3 witness store.
    store["last_signature"] = json!(newest_sig);
    store["through_slot"] = json!(through_slot);
    store["lane_sequences"] = json!(counts.to_vec());
    store["events"] = json!(events);
    store["seen_signatures"] = json!(seen_sigs.into_iter().collect::<Vec<_>>());
    store["recovered_notes"] = json!(stored_notes);
    store["spend_events"] = json!(spend_events.iter().map(SpendEvent::to_json).collect::<Vec<_>>());
    store["spent_nullifiers"] = json!(spent.iter().map(|nf| hex(nf)).collect::<Vec<_>>());
    store["skipped_payloads"] = json!(skipped_payloads);
    store["carriers"] = json!(total_carriers);
    store["transactions"] = json!(total_txs);
    store["last_display"] = summary["display"].clone();
    save_store(cx, id, store)?;

    let mut out = summary["display"].clone();
    if watch_only {
        out["spent_status"] = json!(if id.is_split_fvk_watch() {
            "tracked by nullifier (full viewing key)"
        } else if id.tag_key().is_some() {
            "tracked through spend tags (full viewing key)"
        } else {
            "unknown (incoming viewing key)"
        });
    }
    out["through_slot"] = json!(through_slot);
    out["lane_sequences"] = json!(counts.to_vec());
    out["events_count"] = json!(store["events"].as_array().map(|a| a.len()).unwrap_or(0));
    out["new_events"] = json!(new_events_count);
    Ok(out)
}

fn pick_spendable_note(
    store: &Value,
    id: &WalletIdentity,
    min_value: u32,
    want_cm: Option<&str>,
) -> Result<Value> {
    let spent: BTreeSet<[u8; DIGEST24_BYTES]> = store["spent_nullifiers"]
        .as_array()
        .cloned()
        .unwrap_or_default()
        .into_iter()
        .filter_map(|x| x.as_str().and_then(|s| unhex_fixed(s).ok()))
        .collect();
    let mut entries = Vec::new();
    for n in store["recovered_notes"].as_array().cloned().unwrap_or_default() {
        let cm_b: [u8; DIGEST24_BYTES] = unhex_fixed(n["commitment"].as_str().ok_or("cm")?)?;
        let nf_b: [u8; DIGEST24_BYTES] = unhex_fixed(n["nullifier"].as_str().ok_or("nf")?)?;
        entries.push(ReceivedNoteEntry24 {
            commitment: cm_b,
            nullifier: nf_b,
            value: n["value"].as_u64().ok_or("val")? as u32,
            asset_id: n["asset"].as_u64().ok_or("asset")? as u32,
            meta: n,
        });
    }
    let book = ReceivedNoteBook24::from_history(entries, spent);
    id.require_spending()?;
    let mut spendable: Vec<Value> = Vec::new();
    for c in book.into_classified_notes() {
        if c.spendable() && want_cm.map_or(true, |w| c.entry.meta["commitment"].as_str() == Some(w)) {
            spendable.push(c.entry.meta);
        }
    }
    let values: Vec<u32> = spendable.iter().map(|m| m["value"].as_u64().unwrap_or(0) as u32).collect();
    // Uniform random choice among all sufficient notes; the choice uses only the OS CSPRNG.
    let idx = pick_uniform_sufficient(&values, min_value)
        .ok_or_else(|| err!("no unspent note with value >= {min_value}"))?;
    let mut m = spendable.swap_remove(idx);
    let table = spend_table(id, store);
    let nk = id.nk_for_note(&m, &table)?;
    m["key"] = json!(hex(&encode_digest24_canonical(&nk)));
    Ok(m)
}

/// Receiving-address owner table covering the recorded gap window.
fn spend_table(id: &WalletIdentity, store: &Value) -> OwnerTable {
    let mut t = id.owner_table();
    let hw = store["address_high_water"].as_u64().unwrap_or(0) as u32;
    match &id.keys {
        Keys::Tree(tree) => {
            t.extend_for(tree, hw);
            for n in store["recovered_notes"].as_array().into_iter().flatten() {
                if let Some(k) = n["key_ref"].as_str().and_then(|k| k.strip_prefix("issue:")) {
                    t.extend_issue_for(tree, k.parse().unwrap_or(0));
                }
            }
        }
        Keys::SplitTree(tree) => {
            let fvk = tree.full_viewing_key();
            fvk.extend_deposit_table(&mut t, hw);
            for n in store["recovered_notes"].as_array().into_iter().flatten() {
                if let Some(k) = n["key_ref"].as_str().and_then(|k| k.strip_prefix("issue:")) {
                    fvk.extend_issue_table(&mut t, k.parse().unwrap_or(0));
                }
            }
        }
        Keys::SplitWatch(SplitViewKeys::Full(fvk)) => {
            fvk.extend_deposit_table(&mut t, hw);
            for n in store["recovered_notes"].as_array().into_iter().flatten() {
                if let Some(k) = n["key_ref"].as_str().and_then(|k| k.strip_prefix("issue:")) {
                    fvk.extend_issue_table(&mut t, k.parse().unwrap_or(0));
                }
            }
        }
        _ => {}
    }
    t
}

fn relayer_prepare(cx: &Ctx, relayer_url: &str) -> Option<String> {
    let base = relayer_url.trim_end_matches('/');
    let (status, resp) = curl_json(cx, 
        &format!("{base}/prepare"),
        "POST",
        Some("application/json"),
        Some(b"{}"),
        5,
    )
    .ok()?;
    if status != 200 {
        return None;
    }
    let v: Value = serde_json::from_slice(&resp).ok()?;
    v["session_id"].as_str().map(str::to_string)
}

fn relayer_submit_and_poll(cx: &Ctx, 
    relayer_url: &str,
    body: &[u8],
    session_id: Option<&str>,
) -> Result<(Option<u64>, Value)> {
    let base = relayer_url.trim_end_matches('/');
    let submit_url = match session_id {
        Some(sid) if !sid.is_empty() => format!("{base}/submit/async?session={sid}"),
        _ => format!("{base}/submit/async"),
    };
    let (status, resp) = curl_json(cx, 
        &submit_url,
        "POST",
        Some("application/octet-stream"),
        Some(body),
        120,
    )?;
    if status == 409 {
        return Err("relayer conflict (409); retry".into());
    }
    if status == 429 {
        return Err("relayer rate limited (429)".into());
    }
    if status != 200 && status != 202 {
        return Err(err!("relayer HTTP {status}"));
    }
    let sub: Value =
        serde_json::from_slice(&resp).map_err(|_| "bad relayer submit JSON".to_string())?;
    let job_id = sub["id"].as_str().ok_or("missing relayer job id")?;
    let deadline = Instant::now() + Duration::from_secs(180);
    let mut seen_txs: usize = 0;
    while Instant::now() < deadline {
        let poll_url = format!("{base}/status/{job_id}?wait_ms=10000&after_txs={seen_txs}");
        let t_call = Instant::now();
        let (st, sresp) = curl_json(cx, &poll_url, "GET", None, None, 30)?;
        if st == 200 {
            let sv: Value =
                serde_json::from_slice(&sresp).map_err(|_| "bad status JSON".to_string())?;
            let state = sv["outcome"].as_str().or_else(|| sv["state"].as_str()).unwrap_or("");
            if state == "settled" {
                let verify_cu = sv["txs"]
                    .as_array()
                    .and_then(|arr| arr.iter().find(|t| t["stage"].as_str() == Some("verify")))
                    .and_then(|t| t["cu"].as_u64())
                    .or_else(|| sv["verify_cu"].as_u64());
                return Ok((verify_cu, sv));
            }
            if state == "reprove" || state == "already_spent" || state == "failed" {
                return Err(err!("relayer outcome: {state}"));
            }
            if let Some(n) = sv["txs"].as_array().map(|a| a.len()) {
                seen_txs = n;
            }
        }
        // If the server ignored wait_ms and returned immediately without advancing, avoid tight spinning.
        if t_call.elapsed() < Duration::from_millis(40) {
            thread::sleep(Duration::from_millis(50));
        }
    }
    Err("relayer status poll timed out".into())
}

// ============================================================================
// Withdrawal-destination reads go to the relayer, not the RPC provider (RELAYDEST.md)
// ============================================================================

const ALLOW_RPC_DESTINATION_FLAG: &str = "--allow-rpc-destination-reads";

fn facts_valid(f: &Value) -> bool {
    f["commitment"].as_str() == Some("finalized")
        && f["exists"].is_boolean()
        && f["lamports"].is_u64()
        && f["data_len"].is_u64()
        && f["rent_exempt_min_0"].is_u64()
        && f["executable"].is_boolean()
        && (f["owner"].is_null() || f["owner"].is_string())
        && (f["token"].is_null() || (f["token"]["mint"].is_string() && f["token"]["amount"].is_u64()))
}

/// `POST <relayer>/account-facts` with the address in the body.
fn facts_via_relayer(cx: &Ctx, relayer_url: &str, dest: &Pubkey) -> Result<Value> {
    let base = relayer_url.trim_end_matches('/');
    let body = json!({"address": dest.to_string()}).to_string().into_bytes();
    let (status, resp) = curl_json(cx, 
        &format!("{base}/account-facts"),
        "POST",
        Some("application/json"),
        Some(&body),
        60,
    )?;
    if status != 200 {
        return Err(err!("relayer account-facts HTTP {status}"));
    }
    let f: Value = serde_json::from_slice(&resp).map_err(|_| "bad account-facts JSON".to_string())?;
    if !facts_valid(&f) {
        return Err("relayer account-facts malformed".into());
    }
    Ok(f)
}

/// The same facts object, built from the user's own RPC. Used only with the opt-in flag.
fn facts_via_rpc(rpc: &CliRpc, dest: &Pubkey) -> Result<Value> {
    let info = rpc.call(
        "getAccountInfo",
        json!([dest.to_string(), {"encoding": "base64", "commitment": "finalized"}]),
    )?;
    let rent = rpc
        .call("getMinimumBalanceForRentExemption", json!([0]))?
        .as_u64()
        .ok_or("rent minimum")?;
    let mut out = json!({
        "commitment": "finalized", "slot": info["context"]["slot"].as_u64().unwrap_or(0),
        "exists": false, "lamports": 0u64, "owner": Value::Null, "executable": false,
        "data_len": 0u64, "token": Value::Null, "rent_exempt_min_0": rent,
    });
    let v = &info["value"];
    if v.is_null() {
        return Ok(out);
    }
    let raw = STANDARD
        .decode(v["data"][0].as_str().ok_or("dest data")?)
        .map_err(|e| Error::Protocol(e.to_string()))?;
    out["exists"] = json!(true);
    out["lamports"] = json!(v["lamports"].as_u64().ok_or("lamports")?);
    out["owner"] = v["owner"].clone();
    out["executable"] = json!(v["executable"].as_bool().unwrap_or(false));
    out["data_len"] = json!(raw.len().min(166) as u64);
    if v["owner"].as_str() == Some(&LEGACY_SPL_TOKEN_PROGRAM_ID.to_string()) && raw.len() == 165 {
        out["token"] = json!({
            "mint": Pubkey::new_from_array(raw[0..32].try_into().unwrap()).to_string(),
            "amount": u64::from_le_bytes(raw[64..72].try_into().unwrap()),
            "state": raw[108],
            "is_native_flag": u32::from_le_bytes(raw[109..113].try_into().unwrap()),
        });
    }
    Ok(out)
}

fn destination_facts(
    relayer_url: &str,
    rpc: &CliRpc,
    dest: &Pubkey,
    allow_rpc: bool,
) -> Result<Value> {
    match facts_via_relayer(&rpc.cx, relayer_url, dest) {
        Ok(f) => Ok(f),
        Err(e) if allow_rpc => {
            let _ = e;
            facts_via_rpc(rpc, dest)
        }
        Err(e) => Err(err!(
            "{e}; the destination is not sent to your RPC provider unless you pass {ALLOW_RPC_DESTINATION_FLAG}"
        )),
    }
}

/// `ReadRpc24` over `CliRpc` that reads the withdrawal destination through the relayer.
struct DestinationViaRelayer<'a> {
    inner: &'a mut CliRpc,
    relayer_url: String,
    allow_rpc: bool,
}

impl ReadRpc24 for DestinationViaRelayer<'_> {
    fn read_owned(&mut self, address: Pubkey, owner: Pubkey) -> std::result::Result<Vec<u8>, String> {
        self.inner.read_owned(address, owner)
    }
    fn read_owned_many(
        &mut self,
        addresses: &[Pubkey],
        owner: Pubkey,
    ) -> Vec<std::result::Result<Vec<u8>, String>> {
        self.inner.read_owned_many(addresses, owner)
    }
    fn read_program_accounts(
        &mut self,
        program: Pubkey,
        data_size: u64,
        memcmp_offset: usize,
        memcmp_b58: &str,
    ) -> std::result::Result<Vec<(Pubkey, Vec<u8>)>, String> {
        self.inner
            .read_program_accounts(program, data_size, memcmp_offset, memcmp_b58)
    }
    fn balance(&mut self, address: Pubkey) -> std::result::Result<u64, String> {
        self.inner.balance(address)
    }
    fn destination_native_balance(&mut self, dest: Pubkey) -> std::result::Result<u64, String> {
        let f = destination_facts(&self.relayer_url, self.inner, &dest, self.allow_rpc)?;
        destination_amount_from_facts_24(&f, true, Pubkey::default(), Pubkey::default())
    }
    fn destination_token_amount(
        &mut self,
        dest: Pubkey,
        token_program: Pubkey,
        mint: Pubkey,
    ) -> std::result::Result<u64, String> {
        let f = destination_facts(&self.relayer_url, self.inner, &dest, self.allow_rpc)?;
        destination_amount_from_facts_24(&f, false, token_program, mint)
    }
}


/// Snapshot of the pool master and lanes: `(next_seq, has_cp, last_seqs, live_seqs, slot)`.
fn checkpoint_snapshot(store: &Value, rpc: &mut CliRpc) -> Result<(u64, bool, [u64; 8], [u64; 8], u64)> {
    let pool = Pubkey::from_str(store["pool"].as_str().ok_or("pool")?).map_err(|e| Error::Protocol(e.to_string()))?;
    let mint = Pubkey::from_str(store["mint"].as_str().ok_or("mint")?).map_err(|e| Error::Protocol(e.to_string()))?;
    let master = aspis_pool::pool_v1_pair_forest_master_address(&pool, &mint).0;
    let mut keys = vec![master.to_string()];
    let mut lane_pks = Vec::with_capacity(8);
    for i in 0..8u8 {
        let lpk = pool_v1_pair_forest_lane_address(&pool, &master, i)
            .map_err(|_| "lane")?
            .0;
        lane_pks.push(lpk);
        keys.push(lpk.to_string());
    }
    let v = rpc.call(
        "getMultipleAccounts",
        json!([keys, {"encoding": "base64", "commitment": "confirmed"}]),
    )?;
    let ctx_slot = v["context"]["slot"].as_u64().unwrap_or(0);
    let arr = v["value"].as_array().ok_or("master+lanes")?;
    let mraw = STANDARD
        .decode(arr[0]["data"][0].as_str().ok_or("master data")?)
        .map_err(|e| Error::Protocol(e.to_string()))?;
    if mraw.len() != 384 || &mraw[0..4] != b"ASM8" || mraw[4] != 5 {
        return Err("invalid ASM8 v5 master".into());
    }
    let next_seq = u64::from_le_bytes(mraw[40..48].try_into().unwrap());
    let has_cp = mraw[49] == 1;
    let mut last_seqs = [0u64; 8];
    let mut live_seqs = [0u64; 8];
    rpc.cached_accounts.clear();
    for i in 0..8 {
        last_seqs[i] = u64::from_le_bytes(mraw[320 + i * 8..328 + i * 8].try_into().unwrap());
        let lraw = STANDARD
            .decode(arr[1 + i]["data"][0].as_str().ok_or("lane data")?)
            .map_err(|e| Error::Protocol(e.to_string()))?;
        live_seqs[i] = u64::from_le_bytes(lraw[80..88].try_into().unwrap());
        if arr[1 + i]["owner"].as_str() == Some(&pool.to_string()) {
            rpc.cached_accounts.insert((lane_pks[i], pool), lraw);
        }
    }
    Ok((next_seq, has_cp, last_seqs, live_seqs, ctx_slot))
}

/// What a caller needs the latest pool checkpoint to cover.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Coverage {
    /// Every lane (an explicit `checkpoint` call).
    AllLanes,
    /// One note: pair leaf `pair` of lane `lane` (a payment spending that note).
    Note { lane: usize, pair: u64 },
}

impl Coverage {
    fn met(&self, has_cp: bool, last: &[u64; 8], live: &[u64; 8]) -> bool {
        has_cp
            && match *self {
                Coverage::AllLanes => last == live,
                Coverage::Note { lane, pair } => lane < 8 && pair < last[lane],
            }
    }
}

/// Lane of a stored Pool event (deposit `AS2D` or terminal request `ASQ2`); each event appends
/// one pair leaf to that lane.
fn event_lane_24(data: &[u8]) -> Result<usize> {
    if data.starts_with(&POOL_V24_DEPOSIT_MAGIC) {
        let dep = decode_pair_forest_deposit_w24_instruction(data).map_err(|e| err!("decode AS2D: {e:?}"))?;
        Ok(usize::from(dep.lane_id))
    } else if data.len() >= TERMINAL_REQUEST_24_BYTES && data.starts_with(MAGIC_REQUEST_24) {
        let req = PairForestTerminalRequest24::decode(&data[..TERMINAL_REQUEST_24_BYTES]).map_err(|_| "decode ASQ2")?;
        Ok(usize::from(pair_forest_output_lane_24(&req.payment.nullifier()).map_err(|_| "output lane")?))
    } else {
        Err("unexpected Pool instruction in event list".into())
    }
}

/// The pool's events as of a checkpoint: the first `ckpt_lane_seqs[lane]` events of every lane,
/// in their original order. The anchor forest built from these has the checkpoint's root.
pub(crate) fn anchor_events_at(events: &Value, ckpt_lane_seqs: &[u64; 8]) -> Result<Vec<Value>> {
    let mut counts = [0u64; 8];
    let mut out = Vec::new();
    for ev in events.as_array().ok_or("events")? {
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

/// Lane and pair index of the leaf holding commitment `cm` in the stored event forest.
pub(crate) fn note_position(events: &Value, asset_id: u32, cm: &Value) -> Result<(usize, u64)> {
    let want = dg24(cm)?;
    let ev: Vec<Value> = events.as_array().ok_or("events")?.clone();
    let forest = forest24(&ev, asset_id)?;
    for (lane, leaves) in forest.iter().enumerate() {
        if let Some(i) = leaves.iter().position(|l| l.first_commitment == want || l.second_commitment == want) {
            return Ok((lane, i as u64));
        }
    }
    Err("input note is not in the wallet's event forest; sync and retry".into())
}

/// Make sure the latest pool checkpoint covers what the caller needs (`need`) and return
/// `(checkpoint_sequence, slot, checkpoint_lane_sequences)`.
///
/// A payment needs only its own input note covered: the proof opens the note against the
/// checkpoint's root, built from each lane's first `lane_sequences[lane]` leaves
/// ([`anchor_events_at`]), and the Pool checks only that the checkpoint sequence and root match
/// the request (`check_inputs_identity_w24`). Newer notes of other users do not block it.
///
/// Checkpointing (`AS2C`) is permissionless: any fee payer may send it. In order, this
/// function returns at once when `need` is already covered; runs the external keeper when one
/// is configured (the CLI's `--keeper`); sends `AS2C` itself when a checkpoint payer is
/// configured (a checkpoint landed first by someone else counts as success); then polls with
/// backoff for up to `checkpoint_wait_secs` (library default 60, CLI default 0), reporting
/// progress, and only then fails with [`Error::CheckpointPending`].
fn maybe_checkpoint(cx: &Ctx, store: &Value, rpc: &mut CliRpc, o: &Opts, need: Coverage) -> Result<(u64, u64, [u64; 8])> {
    let (next_seq, has_cp, last_seqs, live_seqs, ctx_slot) = checkpoint_snapshot(store, rpc)?;
    if need.met(has_cp, &last_seqs, &live_seqs) {
        note_newer_uncheckpointed(cx, next_seq - 1, &last_seqs, &live_seqs);
        return Ok((next_seq - 1, ctx_slot, last_seqs));
    }
    cx.emit(crate::events::Event::CheckpointNeeded);
    let pool = Pubkey::from_str(store["pool"].as_str().ok_or("pool")?).map_err(|e| Error::Protocol(e.to_string()))?;
    let mint = Pubkey::from_str(store["mint"].as_str().ok_or("mint")?).map_err(|e| Error::Protocol(e.to_string()))?;
    let master = aspis_pool::pool_v1_pair_forest_master_address(&pool, &mint).0;
    if let Some(keeper) = &o.keeper {
        let parsed: Value = keeper()?;
        let seq = match parsed["outcome"].as_str() {
            Some("finalized") => parsed["sequence"].as_u64().ok_or("keeper seq")?,
            Some("no_progress") => {
                let nxt = parsed["next_sequence"].as_u64().unwrap_or(0);
                if nxt == 0 {
                    return Err("keeper no_progress at 0".into());
                }
                nxt - 1
            }
            Some("superseded") => {
                // Another keeper or load-balanced RPC tick already advanced master past our sequence.
                let mv = rpc.call(
                    "getAccountInfo",
                    json!([master.to_string(), {"encoding": "base64", "commitment": "confirmed"}]),
                )?;
                let raw = STANDARD
                    .decode(mv["value"]["data"][0].as_str().ok_or("master data")?)
                    .map_err(|e| Error::Protocol(e.to_string()))?;
                if raw.len() != 384 || &raw[0..4] != b"ASM8" || raw[4] != 5 {
                    return Err("invalid ASM8 v5 master".into());
                }
                let nxt = u64::from_le_bytes(raw[40..48].try_into().unwrap());
                if nxt == 0 {
                    return Err("keeper superseded at 0".into());
                }
                nxt - 1
            }
            _ => return Err("keeper returned non-final outcome".into()),
        };
        note!(cx, "keeper checkpoint sequence {seq}");
        rpc.confirmed_reads = false;
    }
    if let Some(payer) = &o.checkpoint_payer {
        let mut lanes = Vec::with_capacity(8);
        for i in 0..8u8 {
            lanes.push(pool_v1_pair_forest_lane_address(&pool, &master, i).map_err(|_| "lane")?.0);
        }
        let ckpt = aspis_pool::pool_v1_pair_forest_checkpoint_address(&pool, &master, next_seq).0;
        let ix = build_as2c_ix(pool, master, &lanes, ckpt, payer.pubkey());
        match send_and_finalize(rpc, &[cu_limit_ix(STRICT_CU_LIMIT), ix], &[payer.as_ref()]) {
            Ok((sig, _cu)) => cx.emit(crate::events::Event::CheckpointSent { signature: sig }),
            Err(e) => {
                // Someone else may have checkpointed this sequence first; re-read below.
                note!(cx, "note: checkpoint transaction not applied ({e}); re-reading the pool");
            }
        }
        rpc.confirmed_reads = false;
    }
    let wait = o.checkpoint_wait_secs.unwrap_or(0);
    let started = Instant::now();
    loop {
        let (next_seq, has_cp, last_seqs, live_seqs, ctx_slot) = checkpoint_snapshot(store, rpc)?;
        if need.met(has_cp, &last_seqs, &live_seqs) {
            note_newer_uncheckpointed(cx, next_seq - 1, &last_seqs, &live_seqs);
            cx.emit(crate::events::Event::CheckpointReady { sequence: next_seq - 1 });
            return Ok((next_seq - 1, ctx_slot, last_seqs));
        }
        let waited = started.elapsed().as_secs();
        if waited >= wait {
            return Err(Error::CheckpointPending { waited_secs: waited });
        }
        cx.emit(crate::events::Event::CheckpointWaiting { waited_secs: waited });
        // Poll every 500 ms for the first 3 s, then 1 s up to 10 s, then 2 s.
        let step_ms: u64 = match waited {
            0..=2 => 500,
            3..=9 => 1_000,
            _ => 2_000,
        };
        let rem_ms = wait.saturating_sub(waited).max(1).saturating_mul(1_000);
        thread::sleep(Duration::from_millis(step_ms.min(rem_ms)));
    }
}

fn note_newer_uncheckpointed(cx: &Ctx, seq: u64, last: &[u64; 8], live: &[u64; 8]) {
    let newer: u64 = (0..8).map(|i| live[i].saturating_sub(last[i])).sum();
    if newer > 0 {
        note!(cx, "note: checkpoint {seq} covers the input note; {newer} newer pool notes are not checkpointed yet and do not block this payment");
    }
}

/// `AS2C` checkpoint instruction (permissionless; `payer` funds the checkpoint account).
fn build_as2c_ix(pool: Pubkey, master: Pubkey, lanes: &[Pubkey], checkpoint: Pubkey, payer: Pubkey) -> Instruction {
    let mut accounts = Vec::with_capacity(12);
    accounts.push(AccountMeta::new(master, false));
    for lane in lanes {
        accounts.push(AccountMeta::new_readonly(*lane, false));
    }
    accounts.push(AccountMeta::new(checkpoint, false));
    accounts.push(AccountMeta::new(payer, true));
    accounts.push(AccountMeta::new_readonly(Pubkey::default(), false));
    Instruction {
        program_id: pool,
        accounts,
        data: aspis_pool::pair_forest_w24::encode_pair_forest_checkpoint_w24_instruction().to_vec(),
    }
}

fn send_and_finalize(
    rpc: &CliRpc,
    ixs: &[Instruction],
    signers: &[&dyn TxSigner],
) -> Result<(String, u64)> {
    let payer_pk = signers[0].pubkey();
    let bh_s = rpc
        .call("getLatestBlockhash", json!([{"commitment": "confirmed"}]))?["value"]["blockhash"]
        .as_str()
        .ok_or("blockhash")?
        .to_string();
    let bh = Hash::from_str(&bh_s).map_err(|e| Error::Protocol(e.to_string()))?;
    let msg = VersionedMessage::V0(
        v0::Message::try_compile(&payer_pk, ixs, &[], bh).map_err(|e| err!("{e:?}"))?,
    );
    let raw_msg = msg.serialize();
    let mut wire = Vec::with_capacity(1 + signers.len() * 64 + raw_msg.len());
    wire.push(signers.len() as u8);
    for s in signers {
        wire.extend_from_slice(&checked_sign(*s, &raw_msg)?);
    }
    wire.extend_from_slice(&raw_msg);
    let sig = rpc
        .call(
            "sendTransaction",
            json!([STANDARD.encode(&wire), {"encoding": "base64", "preflightCommitment": "confirmed", "maxRetries": 5}]),
        )?
        .as_str()
        .ok_or("sig")?
        .to_string();
    wait_tx_finalized(rpc, &sig)
}

fn wait_tx_finalized(rpc: &CliRpc, sig: &str) -> Result<(String, u64)> {
    let deadline = Instant::now() + Duration::from_secs(120);
    while Instant::now() < deadline {
        let st = rpc.call(
            "getSignatureStatuses",
            json!([[sig], {"searchTransactionHistory": true}]),
        )?;
        let row = &st["value"][0];
        if !row.is_null() {
            if !row["err"].is_null() {
                return Err(err!("tx failed on chain: {}", row["err"]));
            }
            if row["confirmationStatus"].as_str() == Some("finalized") {
                let tx = rpc.call(
                    "getTransaction",
                    json!([sig, {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 1}]),
                )?;
                let cu = tx["meta"]["computeUnitsConsumed"].as_u64().unwrap_or(0);
                return Ok((sig.to_string(), cu));
            }
        }
        thread::sleep(Duration::from_millis(100));
    }
    Err("transaction confirmation timed out".into())
}

// ============================================================================
// Commands
// ============================================================================


/// Create the wallet identity for `init`/`restore` from the selected seed mode.
///
/// - default / `--mode random`: fresh CSPRNG master, backup phrase shown and confirmed;
/// - `--phrase-file F`: restore the master from a 24-word phrase;
/// - `--mode solflare-password --key-file K --wallet-password-file P`: master from the wallet
///   signature on the fixed message and Argon2id(password);
/// - `--mode signature-only --key-file K` (also the default with `--key-file`): the key file
///   seed is the account seed of the pre-key-tree scheme (single address; migrate to leave it);
/// - `--ivk-file F`: watch-only wallet from an exported incoming viewing key.
fn build_identity(
    o: &Opts,
    pool: &str,
    mint: &str,
    pool_account: [u8; 32],
    domain: [u8; 32],
) -> Result<(WalletIdentity, Option<Zeroizing<String>>)> {
    if let Some(s) = o.viewing_key.as_ref() {
        let s = Zeroizing::new(s.trim().to_string());
        if s.starts_with(FVK2_PREFIX) || s.starts_with(IVK2_PREFIX) {
            let v = decode_split_vk(&s).map_err(|e| err!("bad split viewing key: {e:?}"))?;
            if *v.pool() != pool_account || *v.domain() != domain {
                return Err("viewing key pool/domain scope mismatch".into());
            }
            return Ok((WalletIdentity::from_keys(Keys::SplitWatch(v), "watch-only", pool, mint)?, None));
        }
        let v = decode_ivk(&s).map_err(|e| err!("bad viewing key: {e:?}"))?;
        return Ok((WalletIdentity::from_keys(Keys::Watch(v), "watch-only", pool, mint)?, None));
    }
    let key_signer = o.key_signer.as_ref();
    let phrase_in = o.phrase.as_ref();
    let mode = o.mode.as_deref().unwrap_or(if phrase_in.is_some() {
        "random"
    } else if key_signer.is_some() {
        "signature-only"
    } else {
        "random"
    });
    match mode {
        "random" => {
            if let Some(phrase) = phrase_in {
                let phrase = Zeroizing::new(phrase.trim().to_string());
                let m = mnemonic_to_master(&phrase).map_err(|e| err!("bad backup phrase: {e:?}"))?;
                Ok((WalletIdentity::from_split_master(&m, pool_account, domain, "random", pool, mint)?, None))
            } else {
                let m = random_master().map_err(|e| err!("{e:?}"))?;
                let phrase = Zeroizing::new(master_to_mnemonic(&m));
                if let Some(confirm) = &o.confirm_phrase {
                    confirm(&phrase)?;
                }
                let id = WalletIdentity::from_split_master(&m, pool_account, domain, "random", pool, mint)?;
                Ok((id, Some(phrase)))
            }
        }
        "solflare-password" => {
            let signer = key_signer.ok_or("solflare-password mode needs --key-file (the Solana key)")?;
            let pw = o
                .wallet_password
                .as_ref()
                .ok_or_else(|| Error::InvalidInput("missing --wallet-password-file".into()))?;
            let pw = Zeroizing::new(pw.trim().to_string());
            let sig = checked_sign(signer.as_ref(), v2_browser_wallet::keys_v2::WALLET_KEY_MESSAGE.as_bytes())?;
            let m = master_from_signature_and_password(&sig, &pw, &signer.pubkey().to_bytes())
                .map_err(|e| err!("password mode: {e:?}"))?;
            Ok((WalletIdentity::from_split_master(&m, pool_account, domain, "solflare-password", pool, mint)?, None))
        }
        "signature-only" => {
            let signer = key_signer.ok_or("signature-only mode needs --key-file")?;
            let seed = signer.secret_seed().ok_or_else(|| {
                Error::Unsupported("signature-only mode needs a key held in memory (Keypair), not an external signer".into())
            })?;
            let id = WalletIdentity::from_split_master(&seed, pool_account, domain, "signature-only", pool, mint)?;
            Ok((id, None))
        }
        other => Err(Error::InvalidInput(format!("unknown --mode {other}"))),
    }
}


pub(crate) fn cmd_init(cx: &Ctx, o: &Opts) -> Result<(Value, Option<Zeroizing<String>>)> {
    let pool = Pubkey::from_str(req(o.pool.as_deref(), "--pool")?).map_err(|e| Error::Protocol(e.to_string()))?;
    let mint = Pubkey::from_str(req(o.mint.as_deref(), "--mint")?).map_err(|e| Error::Protocol(e.to_string()))?;
    let registry = Pubkey::from_str(req(o.registry.as_deref(), "--registry")?).map_err(|e| Error::Protocol(e.to_string()))?;
    let verifier = Pubkey::from_str(req(o.verifier.as_deref(), "--verifier")?).map_err(|e| Error::Protocol(e.to_string()))?;
    let upload = Pubkey::from_str(req(o.upload.as_deref(), "--upload")?).map_err(|e| Error::Protocol(e.to_string()))?;
    let secret = o.unlock()?;
    let kdf_rounds: u32 = o.kdf_rounds.as_deref()
        .map(|s| s.parse().map_err(|_| "bad --kdf-rounds"))
        .transpose()?
        .unwrap_or(DEFAULT_PBKDF2_ROUNDS);
    let is_native = mint == NATIVE_SOL_ASSET_MINT;
    let token_program = match o.token_program.as_deref() {
        Some(s) => Pubkey::from_str(s).map_err(|e| Error::Protocol(e.to_string()))?,
        None => {
            if is_native {
                NATIVE_SOL_TOKEN_PROGRAM_ID
            } else {
                LEGACY_SPL_TOKEN_PROGRAM_ID
            }
        }
    };
    let asset_id: u32 = o.asset_id.as_deref()
        .map(|s| s.parse().map_err(|_| "bad asset-id"))
        .transpose()?
        .unwrap_or(if is_native { 1 } else { 77 });
    let unit: u64 = o.unit.as_deref()
        .map(|s| s.parse().map_err(|_| "bad unit"))
        .transpose()?
        .unwrap_or(if is_native { 1_000_000 } else { 1_000 });
    let domain = match o.domain_hex.as_deref() {
        Some(h) => unhex_fixed::<32>(h)?,
        None => DEFAULT_DOMAIN,
    };
    let expected_genesis = o.expected_genesis.as_deref().unwrap_or("").to_string();
    let master = aspis_pool::pool_v1_pair_forest_master_address(&pool, &mint).0;

    let _lock = cx.store.lock()?;

    let (id, phrase) = build_identity(o, &pool.to_string(), &mint.to_string(), master.to_bytes(), domain)?;
    id.save_encrypted(cx, &secret, kdf_rounds)?;

    let store_doc = json!({
        "version": 3,
        "owner": id.owner_hex,
        "pool": pool.to_string(),
        "mint": mint.to_string(),
        "token_program": token_program.to_string(),
        "registry": registry.to_string(),
        "verifier": verifier.to_string(),
        "upload": upload.to_string(),
        "pool_account": master.to_string(),
        "asset_id": asset_id,
        "unit": unit,
        "domain": hex(&domain),
        "expected_genesis": expected_genesis,
        "creation_slot": 0,
        "last_signature": null,
        "through_slot": 0,
        "lane_sequences": [0, 0, 0, 0, 0, 0, 0, 0],
        "events": [],
        "seen_signatures": [],
        "recovered_notes": [],
        "spent_nullifiers": [],
        "skipped_payloads": [],
        "pending_changes": {},
        "unresolved": [],
        "address_high_water": 0,
        "next_address": 1,
        "pending_spends": [],
        "carriers": 0,
        "transactions": 0,
    });
    save_store(cx, &id, &store_doc)?;
    let _ns = NonceLog::open(cx.store.clone())?;

    Ok((id.public_json(), phrase))
}

pub(crate) fn cmd_address(cx: &Ctx, o: &Opts) -> Result<Value> {
    let secret = o.unlock()?;
    let _lock = cx.store.lock()?;
    let id = WalletIdentity::load_encrypted(cx, &secret)?;
    let _ = load_store(cx, &id)?;
    let mut out = id.public_json();
    if let Some(i) = o.index.as_deref() {
        let d: u32 = i.parse().map_err(|_| "bad --index")?;
        let a = id.address_at(d)?;
        out["index"] = json!(d);
        out["owner"] = json!(hex(a.owner_key()));
        out["address"] = json!(a.encode());
        out["fingerprint"] = json!(a.fingerprint_grouped());
    }
    Ok(out)
}

/// Hand out the next unused receiving address (also used by default for each deposit).
pub(crate) fn cmd_new_address(cx: &Ctx, o: &Opts) -> Result<Value> {
    let secret = o.unlock()?;
    let _lock = cx.store.lock()?;
    let id = WalletIdentity::load_encrypted(cx, &secret)?;
    id.require_spending()?;
    if !id.can_derive_more_addresses() {
        return Err("this wallet has a single address; migrate to a new-mode account".into());
    }
    let mut store_doc = load_store(cx, &id)?;
    let d = store_doc["next_address"].as_u64().unwrap_or(1) as u32;
    let a = id.address_at(d)?;
    store_doc["next_address"] = json!(d + 1);
    save_store(cx, &id, &store_doc)?;
    Ok(json!({"index": d, "owner": hex(a.owner_key()), "address": a.encode(), "fingerprint": a.fingerprint_grouped()}))
}

/// Export the incoming viewing key (decrypts and shows received notes; cannot spend).
pub(crate) fn cmd_export_ivk(cx: &Ctx, o: &Opts) -> Result<Value> {
    let secret = o.unlock()?;
    let n: u32 = o.owners.as_deref()
        .map(|s| s.parse().map_err(|_| "bad --owners"))
        .transpose()?
        .unwrap_or(IVK_DEFAULT_OWNERS);
    let _lock = cx.store.lock()?;
    let id = WalletIdentity::load_encrypted(cx, &secret)?;
    let ivk = Zeroizing::new(id.export_ivk(n)?);
    // The caller decides whether to show it or write it to a file.
    Ok(json!({"ivk": &*ivk, "owners": n}))
}

pub(crate) fn cmd_balance(cx: &Ctx, o: &Opts) -> Result<Value> {
    let secret = o.unlock()?;
    let _lock = cx.store.lock()?;
    let id = WalletIdentity::load_encrypted(cx, &secret)?;
    let store_doc = load_store(cx, &id)?;
    let out = json!({
        "owner": id.owner_hex,
        "through_slot": store_doc["through_slot"],
        "lane_sequences": store_doc["lane_sequences"],
        "events_count": store_doc["events"].as_array().map(|a| a.len()).unwrap_or(0),
        "display": store_doc.get("last_display").cloned().unwrap_or(json!({"totals": [], "notes": [], "warnings": []})),
        "watch_only": id.is_watch_only(),
        "spent_status": if id.is_watch_only() { if id.is_split_fvk_watch() { "tracked by nullifier (full viewing key)" } else if id.tag_key().is_some() { "tracked through spend tags (full viewing key)" } else { "unknown (incoming viewing key)" } } else { "tracked" },
        "pending_spends": store_doc["pending_spends"].as_array().map(|a| a.len()).unwrap_or(0),
        "address_high_water": store_doc["address_high_water"],
    });
    Ok(out)
}

pub(crate) fn cmd_scan(cx: &Ctx, o: &Opts) -> Result<Value> {
    let rpc_url = cx.rpc_url()?;
    let secret = o.unlock()?;
    let _lock = cx.store.lock()?;
    let id = WalletIdentity::load_encrypted(cx, &secret)?;
    let mut store_doc = load_store(cx, &id)?;
    let mut rpc = CliRpc::new(cx, rpc_url);
    let out = cmd_scan_inner(cx, &id, &mut store_doc, &mut rpc)?;
    Ok(out)
}

pub(crate) fn cmd_nonce_status(cx: &Ctx, _o: &Opts) -> Result<Value> {
    let _lock = cx.store.lock()?;
    let ns = NonceLog::open(cx.store.clone())?;
    Ok(json!({
            "record_count": ns.record_count(),
            "log_bytes": ns.log_len()?,
            "pending_bytes": ns.intent_len()?,
            "recovered_intent": ns.recovered_intent(),
        }))
}

pub(crate) fn cmd_rekey(cx: &Ctx, o: &Opts) -> Result<Value> {
    let old_secret =
        o.unlock()?;
    let new_secret = o.new_unlock.clone().ok_or_else(|| {
        Error::InvalidInput("supply exactly one of --new-passphrase-file, --new-passphrase-env, or --new-store-key-file".into())
    })?;
    let kdf_rounds: u32 = o.kdf_rounds.as_deref()
        .map(|s| s.parse().map_err(|_| "bad --kdf-rounds"))
        .transpose()?
        .unwrap_or(DEFAULT_PBKDF2_ROUNDS);
    let _lock = cx.store.lock()?;
    let id = WalletIdentity::load_encrypted(cx, &old_secret)?;
    let _ = load_store(cx, &id)?;
    id.save_encrypted(cx, &new_secret, kdf_rounds)?;
    Ok(json!({"status": "rekeyed", "fingerprint": id.fingerprint}))
}

/// Sweep every spendable note of this (typically signature-only / pre-key-tree) account into
/// a new-mode account: one private transfer to `--to` per note, amount = value - fee.
pub(crate) fn cmd_migrate(cx: &Ctx, o: &Opts) -> Result<Value> {
    let rpc_url = cx.rpc_url()?;
    let secret = o.unlock()?;
    let _ = PqAddressV2::decode(req(o.to.as_deref(), "--to")?).map_err(|e| err!("invalid aspis1 address: {e:?}"))?;
    let mut moved = 0u32;
    loop {
        let (asset_id, notes, fee) = {
            let _lock = cx.store.lock()?;
            let id = WalletIdentity::load_encrypted(cx, &secret)?;
            id.require_spending()?;
            let mut store_doc = load_store(cx, &id)?;
            let mut rpc = CliRpc::new(cx, rpc_url.clone());
            let _ = cmd_scan_inner(cx, &id, &mut store_doc, &mut rpc)?;
            resolve_pending_spends(cx, &id, &mut store_doc)?;
            let asset_id = store_doc["asset_id"].as_u64().ok_or("asset_id")? as u32;
            let tr_fee = match resolve_cli_submission(cx, o, &store_doc, asset_id, false, None)? {
                SubmissionMode::Relayer { fee, .. } | SubmissionMode::Kora { fee, .. } => fee,
                SubmissionMode::SelfSubmit { .. } => 0,
            };
            let spent: BTreeSet<[u8; DIGEST24_BYTES]> = store_doc["spent_nullifiers"]
                .as_array()
                .cloned()
                .unwrap_or_default()
                .into_iter()
                .filter_map(|x| x.as_str().and_then(|s| unhex_fixed(s).ok()))
                .collect();
            let mut entries = Vec::new();
            for n in store_doc["recovered_notes"].as_array().cloned().unwrap_or_default() {
                entries.push(ReceivedNoteEntry24 {
                    commitment: unhex_fixed(n["commitment"].as_str().ok_or("cm")?)?,
                    nullifier: unhex_fixed(n["nullifier"].as_str().ok_or("nf")?)?,
                    value: n["value"].as_u64().ok_or("val")? as u32,
                    asset_id: n["asset"].as_u64().ok_or("asset")? as u32,
                    meta: n,
                });
            }
            let book = ReceivedNoteBook24::from_history(entries, spent);
            let notes: Vec<(String, u32)> = book
                .into_classified_notes()
                .into_iter()
                .filter(|c| c.spendable() && c.entry.value > tr_fee)
                .map(|c| (c.entry.meta["commitment"].as_str().unwrap_or("").to_string(), c.entry.value))
                .collect();
            (asset_id, notes, tr_fee)
        };
        let _ = asset_id;
        let Some((cm, value)) = notes.first().cloned() else { break };
        let mut o2 = o.clone();
        o2.amount = Some((value - fee).to_string());
        o2.note_commitment = Some(cm);
        let receipt = cmd_spend(cx, &o2, false)?;
        cx.emit(crate::events::Event::MigratedNote { receipt });
        moved += 1;
    }
    Ok(json!({"migrated_notes": moved}))
}

pub(crate) fn cmd_deposit(cx: &Ctx, o: &Opts) -> Result<Value> {
    let rpc_url = cx.rpc_url()?;
    let payer_sk: &dyn TxSigner = o.payer.as_deref().ok_or_else(|| Error::InvalidInput("missing --payer".into()))?;
    let secret = o.unlock()?;
    let amount: u32 = req(o.amount.as_deref(), "--amount")?.parse().map_err(|_| "bad amount")?;
    if amount == 0 || amount >= (1u32 << 30) {
        return Err("amount out of range".into());
    }
    let lane_opt: Option<u8> = o.lane.as_deref()
        .map(|s| s.parse().map_err(|_| "bad lane"))
        .transpose()?;
    let cosigner_url = o.cosigner.as_deref();
    let source_ata_opt = o.source_ata.as_deref();

    let _lock = cx.store.lock()?;
    let id = WalletIdentity::load_encrypted(cx, &secret)?;
    let mut store_doc = load_store(cx, &id)?;
    let mut rpc = CliRpc::new(cx, rpc_url);
    verify_genesis(&mut rpc, &store_doc)?;

    let pool = Pubkey::from_str(store_doc["pool"].as_str().ok_or("pool")?).map_err(|e| Error::Protocol(e.to_string()))?;
    let mint = Pubkey::from_str(store_doc["mint"].as_str().ok_or("mint")?).map_err(|e| Error::Protocol(e.to_string()))?;
    let token_program =
        Pubkey::from_str(store_doc["token_program"].as_str().ok_or("token_program")?)
            .map_err(|e| Error::Protocol(e.to_string()))?;
    let asset_id = store_doc["asset_id"].as_u64().ok_or("asset_id")? as u32;
    let unit = store_doc["unit"].as_u64().ok_or("unit")?;
    let domain: [u8; 32] = unhex_fixed(store_doc["domain"].as_str().ok_or("domain")?)?;
    let d = Deployment24 {
        pool,
        mint,
        token_program,
        registry_program: Pubkey::from_str(store_doc["registry"].as_str().ok_or("registry")?)
            .map_err(|e| Error::Protocol(e.to_string()))?,
        verifier: Pubkey::from_str(store_doc["verifier"].as_str().ok_or("verifier")?)
            .map_err(|e| Error::Protocol(e.to_string()))?,
        upload: Pubkey::from_str(store_doc["upload"].as_str().ok_or("upload")?)
            .map_err(|e| Error::Protocol(e.to_string()))?,
        domain,
        asset_id,
        unit,
        profile: v2_browser_wallet::local_payment_v2::DEFAULT_PROFILE,
        release: v2_browser_wallet::local_payment_v2::DEFAULT_RELEASE,
    };
    let master = d.master();
    id.require_spending()?;
    // Each deposit goes to a fresh receiving address (the owner key is public on chain), so
    // deposits do not share an owner key with each other or with change notes.
    let dep_index: u32 = match o.address.as_deref() {
        Some(sx) => sx.parse().map_err(|_| "bad --address index")?,
        None if id.can_derive_more_addresses() => {
            store_doc["next_address"].as_u64().unwrap_or(1) as u32
        }
        None => 0,
    };
    let dep_payer_pk = payer_sk.pubkey().to_string();
    record_deposit_payer(&mut store_doc, &dep_payer_pk);
    if o.address.as_deref().is_none() && id.can_derive_more_addresses() {
        store_doc["next_address"] = json!(dep_index + 1);
    }
    save_store(cx, &id, &store_doc)?;
    let owner_key = dg24(&json!(hex(&id.owner_at(dep_index)?)))?;

    let (lane_pks, mut all_lanes) = read_all_8_lanes_24(&mut rpc, &d, &master)?;
    let mut order: Vec<usize> = match lane_opt {
        Some(l) if l < 8 => vec![usize::from(l)],
        Some(_) => return Err("lane must be 0..7".into()),
        None => {
            let mut r = [0u8; 1];
            getrandom::fill(&mut r).map_err(|_| "entropy")?;
            let start = usize::from(r[0] & 7);
            (0..8).map(|k| (start + k) & 7).collect()
        }
    };
    let mut chosen = None;
    for lidx in order.drain(..) {
        let raw = std::mem::replace(&mut all_lanes[lidx], Err("moved".into()))?;
        let ls = PairForestLaneState24::decode(&raw).map_err(|e| err!("{e:?}"))?;
        let seq = ls.tree.next_leaf_index;
        if seq >= PAIR_CAPACITY_24 {
            continue;
        }
        let salt = derive_deposit_salt_24(lidx as u8, seq).map_err(|e| err!("{e:?}"))?;
        let opening = NoteOpening24::from_digests(&owner_key, amount, asset_id, &salt)
            .map_err(|e| err!("{e:?}"))?;
        chosen = Some((lidx as u8, seq, opening));
        break;
    }
    let (lane_id, cur_seq, opening) = chosen.ok_or("no available lane")?;
    let lane_pk = lane_pks[usize::from(lane_id)];
    let cur_page_num = cur_seq / (ROOT_PAGE_24_CAPACITY as u64);
    let next_page_num = (cur_seq + 1) / (ROOT_PAGE_24_CAPACITY as u64);
    let is_genesis = cur_seq == 0;
    let is_rollover = next_page_num != cur_page_num;
    let cur_page_pk = pool_v1_root_page_address(&d.pool, &lane_pk, cur_page_num).0;
    let next_page_pk = pool_v1_root_page_address(&d.pool, &lane_pk, next_page_num).0;

    let ck = id.change_key()?;
    let ctx = NoteContext24::new(
        master.to_bytes(),
        d.domain,
        cur_seq * 2,
        opening.commitment_bytes(),
    )
    .map_err(|e| err!("{e:?}"))?;
    let payload = encrypt_change_note_24(&opening, &ctx, &ck).map_err(|e| err!("{e:?}"))?;
    // Every deposit carries a payload of one fixed length, whoever the note belongs to.
    if payload.len() != CHANGE_ENVELOPE_24_BYTES {
        return Err("deposit payload length".into());
    }
    let ix_data = encode_pair_forest_deposit_w24_instruction_with_payload(
        &opening.owner_key(),
        opening.value(),
        lane_id,
        cur_seq,
        &payload,
    )
    .map_err(|e| err!("{e:?}"))?;

    let (vault_pk, _) = d.vault();
    let user_pk = payer_sk.pubkey();
    let mut sponsor_pk = user_pk;
    if let (false, Some(cu)) = (d.is_native_sol(), cosigner_url) {
        let (st, resp) = curl_json(cx, 
            &format!("{}/fees", cu.trim_end_matches('/')),
            "GET",
            None,
            None,
            30,
        )?;
        if st != 200 {
            return Err(err!("cosigner /fees HTTP {st}"));
        }
        let fv: Value = serde_json::from_slice(&resp).map_err(|_| "bad cosigner /fees".to_string())?;
        sponsor_pk = Pubkey::from_str(
            fv["deposit_sponsor"]
                .as_str()
                .ok_or("missing deposit_sponsor")?,
        )
        .map_err(|e| Error::Protocol(e.to_string()))?;
    }

    let mut accounts = if d.is_native_sol() {
        let mut a = vec![
            AccountMeta::new_readonly(master, false),
            AccountMeta::new(lane_pk, false),
        ];
        if is_rollover {
            a.push(AccountMeta::new_readonly(cur_page_pk, false));
            a.push(AccountMeta::new(next_page_pk, false));
        } else {
            a.push(AccountMeta::new(cur_page_pk, false));
        }
        a.push(AccountMeta::new(user_pk, true));
        a.push(AccountMeta::new(vault_pk, false));
        a.push(AccountMeta::new_readonly(Pubkey::default(), false));
        a
    } else {
        let src_ta = Pubkey::from_str(source_ata_opt.ok_or("SPL deposit requires --source-ata")?)
            .map_err(|e| Error::Protocol(e.to_string()))?;
        let mut a = vec![
            AccountMeta::new_readonly(master, false),
            AccountMeta::new(lane_pk, false),
        ];
        if is_rollover {
            a.push(AccountMeta::new_readonly(cur_page_pk, false));
            a.push(AccountMeta::new(next_page_pk, false));
        } else {
            a.push(AccountMeta::new(cur_page_pk, false));
        }
        a.push(AccountMeta::new_readonly(d.mint, false));
        a.push(AccountMeta::new(src_ta, false));
        a.push(AccountMeta::new_readonly(user_pk, true));
        a.push(AccountMeta::new(vault_pk, false));
        a.push(AccountMeta::new_readonly(d.token_program, false));
        if is_genesis || is_rollover {
            a.push(AccountMeta::new(sponsor_pk, true));
            a.push(AccountMeta::new_readonly(Pubkey::default(), false));
        }
        a
    };

    // Automatic Pool deposit-limits detection and local pre-check (V2-PIN-9 vs V2-PIN-10-POOL).
    let (limits_det, limits_acct) = v2_browser_wallet::deposit_limits_v2::detect_pool_deposit_limits(
        &d.pool,
        &master,
        o.deposit_limits_mode,
        |pk, slice| fetch_rpc_account_raw(&rpc, pk, slice).map_err(|e| e.to_string()),
    )
    .map_err(Error::Protocol)?;
    if limits_det.supports_limits {
        let base_units = u64::from(amount)
            .checked_mul(d.unit)
            .ok_or_else(|| Error::InvalidInput("deposit amount overflow".into()))?;
        v2_browser_wallet::deposit_limits_v2::check_deposit_limits_before_send(
            &d.pool,
            &master,
            limits_acct.as_ref(),
            base_units,
            || read_vault_spendable_rpc(&rpc, &d, &vault_pk).map_err(|e| e.to_string()),
        )
        .map_err(Error::DepositLimitRefused)?;
        let limits_pk =
            v2_browser_wallet::deposit_limits_v2::pool_v24_deposit_limits_address(&d.pool, &master).0;
        accounts.push(AccountMeta::new_readonly(limits_pk, false));
    }

    let dep_ix = Instruction {
        program_id: d.pool,
        accounts,
        data: ix_data,
    };
    let ixs = vec![cu_limit_ix(STRICT_CU_LIMIT), dep_ix];
    let send_res = if !d.is_native_sol() && cosigner_url.is_some() && sponsor_pk != user_pk {
        let cu_url = cosigner_url.unwrap().trim_end_matches('/');
        let bh_s = rpc
            .call("getLatestBlockhash", json!([{"commitment": "confirmed"}]))?["value"]["blockhash"]
            .as_str()
            .ok_or("blockhash")?
            .to_string();
        let bh = Hash::from_str(&bh_s).map_err(|e| Error::Protocol(e.to_string()))?;
        let msg = VersionedMessage::V0(
            v0::Message::try_compile(&sponsor_pk, &ixs, &[], bh).map_err(|e| err!("{e:?}"))?,
        );
        let raw_msg = msg.serialize();
        let user_sig = checked_sign(payer_sk, &raw_msg)?;
        let body = json!({"message": hex(&raw_msg), "user_signature": hex(&user_sig)})
            .to_string()
            .into_bytes();
        let (st, resp) = curl_json(cx, 
            &format!("{cu_url}/cosign-deposit"),
            "POST",
            Some("application/json"),
            Some(&body),
            60,
        )?;
        if st != 200 {
            let msg = String::from_utf8_lossy(&resp);
            return Err(err!("cosigner refused ({st}): {msg}"));
        }
        let co: Value =
            serde_json::from_slice(&resp).map_err(|_| "bad cosigner response".to_string())?;
        let sponsor_sig = unhex_fixed::<64>(co["signature"].as_str().ok_or("cosigner sig")?)?;
        let mut wire = Vec::with_capacity(1 + 128 + raw_msg.len());
        wire.push(2u8);
        wire.extend_from_slice(&sponsor_sig);
        wire.extend_from_slice(&user_sig);
        wire.extend_from_slice(&raw_msg);
        let sig = rpc
            .call(
                "sendTransaction",
                json!([STANDARD.encode(&wire), {"encoding": "base64", "preflightCommitment": "confirmed"}]),
            )?
            .as_str()
            .ok_or("sig")?
            .to_string();
        wait_tx_finalized(&rpc, &sig)
    } else {
        send_and_finalize(&rpc, &ixs, &[payer_sk])
    };
    let (sig, cu) = match send_res {
        Ok(v) => v,
        Err(e) => {
            if let Some(plain) =
                v2_browser_wallet::deposit_limits_v2::map_pool_deposit_limits_error(&e.to_string())
            {
                return Err(Error::DepositLimitRefused(plain.to_string()));
            }
            return Err(e);
        }
    };

    let _ = cmd_scan_inner(cx, &id, &mut store_doc, &mut rpc)?;
    Ok(json!({
            "signature": sig,
            "lane": lane_id,
            "leaf_index": cur_seq,
            "commitment": hex(&opening.commitment_bytes()),
            "value": amount,
            "compute_units": cu,
            "deposit_limits_used": limits_det.supports_limits,
            "deposit_limits_source": limits_det.source,
            "pool_elf_sha256": limits_det.elf_sha256,
        }))
}

// ============================================================================
// Payment splitting (client R13)
// ============================================================================
//
// When no single spendable note covers `amount + fee` but the spendable notes together do, the
// payment is made as k ordinary one-input payments, each with its own proof, transaction and
// relayer fee. Each part spends a different existing note, so no part waits for the change of
// another. Selection rule (also in web/split.js):
//   1. k is the least number of notes whose payable values (value - fee, only notes with value >
//      fee) add up to at least `amount`; k > 1 here because no single note is enough.
//   2. The k notes are drawn one after another, each uniformly at random from the notes that still
//      allow the payment to be completed in k parts (OS CSPRNG only).
//   3. The last note drawn pays the remainder (and keeps the change); every other part pays
//      value - fee, so it leaves no change.
//   4. Parts run in descending order of amount.

#[derive(Clone, Debug, PartialEq, Eq)]
struct SplitPart {
    note_cm: String,
    note_value: u32,
    amount: u32,
}

fn random_below(n: usize) -> Result<usize> {
    if n == 0 {
        return Err("empty range".into());
    }
    let n64 = n as u64;
    let limit = u64::MAX - (u64::MAX % n64);
    loop {
        let mut b = [0u8; 8];
        getrandom::fill(&mut b).map_err(|_| "entropy failed".to_string())?;
        let x = u64::from_le_bytes(b);
        if x < limit {
            return Ok((x % n64) as usize);
        }
    }
}

/// Plan the parts of a split payment. `notes` are (commitment, value). Returns `None` when the
/// notes cannot pay `amount` even when all of them are used.
fn plan_split(
    notes: &[(String, u32)],
    amount: u32,
    fee: u32,
    below: &mut dyn FnMut(usize) -> Result<usize>,
) -> Result<Option<Vec<SplitPart>>> {
    let cap = |i: usize| u64::from(notes[i].1 - fee);
    let usable: Vec<usize> = (0..notes.len()).filter(|&i| notes[i].1 > fee).collect();
    let mut caps: Vec<u64> = usable.iter().map(|&i| cap(i)).collect();
    caps.sort_unstable_by(|a, b| b.cmp(a));
    let target = u64::from(amount);
    let (mut k, mut acc) = (0usize, 0u64);
    for c in &caps {
        acc += c;
        k += 1;
        if acc >= target {
            break;
        }
    }
    if acc < target || target == 0 {
        return Ok(None);
    }
    let mut free = usable;
    let mut chosen: Vec<usize> = Vec::new();
    let mut need = target;
    let mut remainder = 0u64;
    for j in 0..k {
        let slots = k - j - 1;
        let mut cands: Vec<usize> = Vec::new();
        for pos in 0..free.len() {
            let mut others: Vec<u64> =
                free.iter().enumerate().filter(|(p, _)| *p != pos).map(|(_, &i)| cap(i)).collect();
            others.sort_unstable_by(|a, b| b.cmp(a));
            let rest: u64 = others.iter().take(slots).sum();
            if cap(free[pos]) + rest >= need {
                cands.push(pos);
            }
        }
        if cands.is_empty() {
            return Err("internal: no candidate note".into());
        }
        let pos = cands[below(cands.len())?];
        let i = free.swap_remove(pos);
        if j + 1 == k {
            remainder = need;
        }
        need = need.saturating_sub(cap(i));
        chosen.push(i);
    }
    if remainder == 0 || remainder > cap(*chosen.last().unwrap()) {
        return Err("internal: bad remainder".into());
    }
    let mut parts: Vec<SplitPart> = chosen
        .iter()
        .enumerate()
        .map(|(j, &i)| SplitPart {
            note_cm: notes[i].0.clone(),
            note_value: notes[i].1,
            amount: if j + 1 == k { remainder as u32 } else { cap(i) as u32 },
        })
        .collect();
    parts.sort_by(|a, b| b.amount.cmp(&a.amount));
    Ok(Some(parts))
}

/// Spendable notes as (commitment, value), by the same classification `pick_spendable_note` uses.
fn spendable_note_values(store: &Value, id: &WalletIdentity) -> Result<Vec<(String, u32)>> {
    let spent: BTreeSet<[u8; DIGEST24_BYTES]> = store["spent_nullifiers"]
        .as_array()
        .cloned()
        .unwrap_or_default()
        .into_iter()
        .filter_map(|x| x.as_str().and_then(|s| unhex_fixed(s).ok()))
        .collect();
    let mut entries = Vec::new();
    for n in store["recovered_notes"].as_array().cloned().unwrap_or_default() {
        let cm_b: [u8; DIGEST24_BYTES] = unhex_fixed(n["commitment"].as_str().ok_or("cm")?)?;
        let nf_b: [u8; DIGEST24_BYTES] = unhex_fixed(n["nullifier"].as_str().ok_or("nf")?)?;
        entries.push(ReceivedNoteEntry24 {
            commitment: cm_b,
            nullifier: nf_b,
            value: n["value"].as_u64().ok_or("val")? as u32,
            asset_id: n["asset"].as_u64().ok_or("asset")? as u32,
            meta: n,
        });
    }
    id.require_spending()?;
    let mut out = Vec::new();
    for c in ReceivedNoteBook24::from_history(entries, spent).into_classified_notes() {
        if c.spendable() {
            out.push((
                c.entry.meta["commitment"].as_str().ok_or("cm")?.to_string(),
                c.entry.meta["value"].as_u64().unwrap_or(0) as u32,
            ));
        }
    }
    Ok(out)
}


/// Run `f` on the decrypted store under the store lock and save it.
fn split_store_update<T>(cx: &Ctx, 
    o: &Opts,
    f: impl FnOnce(&mut Value, &WalletIdentity) -> Result<T>,
) -> Result<T> {
    let secret = o.unlock()?;
    let _lock = cx.store.lock()?;
    let id = WalletIdentity::load_encrypted(cx, &secret)?;
    let mut doc = load_store(cx, &id)?;
    let out = f(&mut doc, &id)?;
    save_store(cx, &id, &doc)?;
    Ok(out)
}

fn split_remaining(plan: &Value) -> u64 {
    plan["parts"]
        .as_array()
        .map(|a| {
            a.iter()
                .filter(|p| p["state"].as_str() != Some("settled"))
                .map(|p| p["amount"].as_u64().unwrap_or(0))
                .sum()
        })
        .unwrap_or(0)
}

fn split_plan_view(plan: &Value) -> Value {
    let fee = plan["fee"].as_u64().unwrap_or(0);
    let parts: Vec<Value> = plan["parts"]
        .as_array()
        .cloned()
        .unwrap_or_default()
        .iter()
        .enumerate()
        .map(|(i, p)| json!({"part": i + 1, "amount": p["amount"], "fee": fee, "state": p["state"]}))
        .collect();
    let pending: Vec<&Value> = plan["parts"]
        .as_array()
        .map(|a| a.iter().filter(|p| p["state"].as_str() != Some("settled")).collect())
        .unwrap_or_default();
    json!({
        "plan_id": plan["id"],
        "kind": plan["kind"],
        "to": plan["to"],
        "amount": plan["amount"],
        "parts": parts,
        "fee_per_part": fee,
        "total_fees": fee * pending.len() as u64,
        "remaining_amount": split_remaining(plan),
    })
}

fn approve_split(cx: &Ctx, o: &Opts, view: &Value) -> Result<()> {
    cx.emit(crate::events::Event::SplitPlan(view.clone()));
    note!(cx, 
        "Split payment: {} to {}, in {} parts. Each part is its own proof, transaction and relayer fee ({} each, {} in total).",
        view["remaining_amount"], view["to"], view["parts"].as_array().map(|a| a.len()).unwrap_or(0),
        view["fee_per_part"], view["total_fees"]
    );
    if let Some(parts) = view["parts"].as_array() {
        for p in parts {
            if p["state"].as_str() != Some("settled") {
                note!(cx, "  part {}: amount {} fee {}", p["part"], p["amount"], p["fee"]);
            }
        }
    }
    note!(cx, "An observer sees {} payments close together, and the recipient receives {} notes.",
        view["parts"].as_array().map(|a| a.len()).unwrap_or(0), view["parts"].as_array().map(|a| a.len()).unwrap_or(0));
    if o.approve_split {
        return Ok(());
    }
    match &o.approve {
        Some(f) => f(view),
        None => Err(Error::SplitNotApproved),
    }
}

/// Send the parts of the journaled plan that are not yet settled, one after another. Stops at the
/// first part that does not settle and never resubmits it.
fn run_split_parts(cx: &Ctx, o: &Opts, is_withdrawal: bool) -> Result<Value> {
    let (to, fee, total) = split_store_update(cx, o, |d, _| {
        Ok((
            d["split_plan"]["to"].as_str().unwrap_or("").to_string(),
            d["split_plan"]["fee"].as_u64().unwrap_or(0),
            d["split_plan"]["parts"].as_array().map(|a| a.len()).unwrap_or(0),
        ))
    })?;
    for idx in 0..total {
        let (state, cm, amount) = split_store_update(cx, o, |d, _| {
            let p = &d["split_plan"]["parts"][idx];
            Ok((
                p["state"].as_str().unwrap_or("planned").to_string(),
                p["note_commitment"].as_str().unwrap_or("").to_string(),
                p["amount"].as_u64().unwrap_or(0),
            ))
        })?;
        if state == "settled" {
            continue;
        }
        split_store_update(cx, o, |d, _| {
            d["split_plan"]["parts"][idx]["state"] = json!("submitted");
            Ok(())
        })?;
        #[cfg(feature = "test-hooks")]
        {
            if cx.hooks.split_fail_part == Some(idx + 1) {
                split_store_update(cx, o, |d, _| {
                    d["split_plan"]["parts"][idx]["state"] = json!("planned");
                    Ok(())
                })?;
                return Err(split_stop(cx, o, idx, err!("injected failure before split part {}", idx + 1)));
            }
        }
        let mut o2 = o.clone();
        o2.amount = Some(amount.to_string());
        o2.expect_fee = Some(fee.to_string());
        o2.note_commitment = Some(cm.clone());
        o2.to = Some(to.clone());
        o2.approve_split = false;
        match cmd_spend_one(cx, &o2, is_withdrawal) {
            Ok(receipt) => {
                split_store_update(cx, o, |d, _| {
                    d["split_plan"]["parts"][idx]["state"] = json!("settled");
                    Ok(())
                })?;
                cx.emit(crate::events::Event::SplitPartSettled { part: idx + 1, of: total, receipt });
                #[cfg(feature = "test-hooks")]
                cx.crash_at(&format!("after_split_part_{}", idx + 1));
            }
            Err(e) => return Err(split_stop(cx, o, idx, e)),
        }
    }
    split_store_update(cx, o, |d, _| {
        d["split_plan"] = Value::Null;
        Ok(())
    })?;
    Ok(json!({"split_result": "complete", "parts": total}))
}

/// Record where a split payment stopped and report it. Never resends.
fn split_stop(cx: &Ctx, o: &Opts, idx: usize, err: Error) -> Error {
    let err = err.to_string();
    let r = split_store_update(cx, o, |d, _| {
        let pending: BTreeSet<String> = d["pending_spends"]
            .as_array()
            .map(|a| a.iter().filter_map(|r| r["commitment"].as_str().map(String::from)).collect())
            .unwrap_or_default();
        let mut settled = Vec::new();
        let mut unknown = Vec::new();
        let n = d["split_plan"]["parts"].as_array().map(|a| a.len()).unwrap_or(0);
        for i in 0..n {
            let cm = d["split_plan"]["parts"][i]["note_commitment"].as_str().unwrap_or("").to_string();
            let st = d["split_plan"]["parts"][i]["state"].as_str().unwrap_or("planned").to_string();
            if st == "settled" {
                settled.push(i + 1);
            } else if st == "submitted" {
                if pending.contains(&cm) {
                    unknown.push(i + 1);
                } else {
                    d["split_plan"]["parts"][i]["state"] = json!("planned");
                }
            }
        }
        Ok((settled, unknown, split_remaining(&d["split_plan"])))
    });
    let (settled, unknown, remaining) = match r {
        Ok(v) => v,
        Err(e) => return e,
    };
    let record = json!({
            "split_result": "stopped",
            "stopped_at_part": idx + 1,
            "settled_parts": settled,
            "outcome_unknown_parts": unknown,
            "remaining_amount": remaining,
            "error": err,
            "next": "resume-split continues with the parts that are not settled; abandon-split discards the plan. Nothing is resent automatically."
        });
    Error::SplitStopped(Box::new(crate::SplitStopReport { stopped_at_part: idx + 1, error: err, record }))
}

fn apply_settled_spend_locally(
    cx: &Ctx,
    id: &WalletIdentity,
    store: &mut Value,
    req: &PairForestTerminalRequest24,
    bump_hints: &[u8; W24_BUMP_HINTS_BYTES],
    carrier: &[u8],
    is_withdrawal: bool,
    input_nf_hex: &str,
    cfg: &Value,
    verify_sig: &str,
    verify_slot: u64,
) -> Result<bool> {
    let table = spend_table(id, store);
    let (deliv, rcm_opt, ccm) = match req.payment {
        PaymentPublic24::PrivateTransfer(p) => (p.delivery_digest, Some(p.recipient_commitment), p.change_commitment),
        PaymentPublic24::Withdrawal(p) => (p.delivery_digest, None, p.change_commitment),
    };
    // Self-transfers also deliver a recipient note to our own wallet; let a full scan classify both.
    if !is_withdrawal {
        if let (Some(ro), Some(rs), Some(rv), Some(ra)) = (
            cfg["recipient"]["owner"].as_str(),
            cfg["recipient"]["salt"].as_str(),
            cfg["recipient"]["value"].as_u64(),
            cfg["recipient"]["asset"].as_u64(),
        ) {
            if let (Ok(ro_b), Ok(rs_b)) = (unhex_fixed::<DIGEST24_BYTES>(ro), unhex_fixed::<DIGEST24_BYTES>(rs)) {
                if let Ok(op) = NoteOpening24::new(ro_b, rv as u32, ra as u32, rs_b) {
                    if id.resolve_nk(&op, &table).is_some() {
                        return Ok(false);
                    }
                }
            }
        }
    }
    let chg_owner_s = cfg["change"]["owner"].as_str().ok_or("chg owner")?;
    let chg_salt_s = cfg["change"]["salt"].as_str().ok_or("chg salt")?;
    let chg_val = cfg["change"]["value"].as_u64().ok_or("chg val")? as u32;
    let chg_asset = cfg["change"]["asset"].as_u64().ok_or("chg asset")? as u32;
    let chg_owner_b: [u8; DIGEST24_BYTES] = unhex_fixed(chg_owner_s)?;
    let chg_salt_b: [u8; DIGEST24_BYTES] = unhex_fixed(chg_salt_s)?;
    let chg_opening = NoteOpening24::new(chg_owner_b, chg_val, chg_asset, chg_salt_b)
        .map_err(|e| err!("{e:?}"))?;
    let Some((chg_key_ref, chg_nk)) = id.resolve_nk(&chg_opening, &table) else {
        return Ok(false);
    };
    let chg_nf_bytes = encode_digest24_canonical(&derive_note_nullifier_24(&chg_nk, &chg_opening.salt()));
    let chg_cm_bytes = encode_digest24_canonical(&ccm);
    let lane = usize::from(req.output_lane);

    // Build exact 433-byte ASQ24V01+bump_hints event matching cmd_scan_inner.
    let mut ev_raw = req.encode().map_err(|e| err!("{e:?}"))?.to_vec();
    ev_raw.extend_from_slice(bump_hints);
    if ev_raw.len() != TERMINAL_REQUEST_24_BYTES + W24_BUMP_HINTS_BYTES {
        return Ok(false);
    }

    let chg_env = decode_carrier_24(carrier, is_withdrawal, &deliv)
        .ok()
        .map(|(_, chg_ct)| chg_ct.to_vec());

    // Update seen_signatures (do NOT advance last_signature so concurrent other-user txs still scan later).
    let mut seen_sigs: BTreeSet<String> = store["seen_signatures"]
        .as_array()
        .cloned()
        .unwrap_or_default()
        .into_iter()
        .filter_map(|x| x.as_str().map(String::from))
        .collect();
    if !seen_sigs.insert(verify_sig.to_string()) {
        return Ok(true);
    }

    let mut events: Vec<String> = store["events"]
        .as_array()
        .cloned()
        .unwrap_or_default()
        .into_iter()
        .filter_map(|x| x.as_str().map(String::from))
        .collect();
    events.push(hex(&ev_raw));

    let mut counts = [0u64; 8];
    if let Some(arr) = store["lane_sequences"].as_array() {
        for (i, v) in arr.iter().take(8).enumerate() {
            counts[i] = v.as_u64().unwrap_or(0);
        }
    }
    counts[lane] += 1;

    let mut spent: BTreeSet<[u8; DIGEST24_BYTES]> = store["spent_nullifiers"]
        .as_array()
        .cloned()
        .unwrap_or_default()
        .into_iter()
        .filter_map(|x| x.as_str().and_then(|s| unhex_fixed(s).ok()))
        .collect();
    spent.insert(unhex_fixed(input_nf_hex)?);

    let mut stored_notes: Vec<Value> = store["recovered_notes"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    stored_notes.push(json!({
        "owner": chg_owner_s,
        "salt": chg_salt_s,
        "value": chg_val,
        "asset": chg_asset,
        "commitment": hex(&chg_cm_bytes),
        "nullifier": hex(&chg_nf_bytes),
        "key_ref": chg_key_ref,
        "lane": lane,
        "slot": verify_slot,
        "received_at": verify_slot,
    }));

    let mut spend_events_json: Vec<Value> = store["spend_events"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    spend_events_json.push(SpendEvent::from_request(verify_sig, verify_slot, req, chg_env.as_deref()).to_json());

    let skipped_payloads: Vec<Value> = store["skipped_payloads"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    let total_carriers = store["carriers"].as_u64().unwrap_or(0) + 1 + u64::from(rcm_opt.is_some());
    let total_txs = store["transactions"].as_u64().unwrap_or(0) + 1;
    let through_slot = store["through_slot"].as_u64().unwrap_or(0).max(verify_slot);

    let mut dedup_seen = BTreeSet::new();
    let mut entries = Vec::new();
    for n in &stored_notes {
        let cm_s = n["commitment"].as_str().unwrap_or("");
        let slot = n["slot"].as_u64().unwrap_or(0);
        if !dedup_seen.insert((cm_s.to_string(), slot)) {
            continue;
        }
        let cm_b: [u8; DIGEST24_BYTES] = unhex_fixed(cm_s)?;
        let nf_b: [u8; DIGEST24_BYTES] = unhex_fixed(n["nullifier"].as_str().ok_or("nf")?)?;
        entries.push(ReceivedNoteEntry24 {
            commitment: cm_b,
            nullifier: nf_b,
            value: n["value"].as_u64().ok_or("val")? as u32,
            asset_id: n["asset"].as_u64().ok_or("asset")? as u32,
            meta: n.clone(),
        });
    }
    let summary = summarize_balance_24_with_skipped(
        entries,
        spent.clone(),
        total_carriers as usize,
        total_txs as usize,
        skipped_payloads,
    )
    .map_err(|e| err!("{e}"))?;

    store["through_slot"] = json!(through_slot);
    store["lane_sequences"] = json!(counts.to_vec());
    store["events"] = json!(events);
    store["seen_signatures"] = json!(seen_sigs.into_iter().collect::<Vec<_>>());
    store["recovered_notes"] = json!(stored_notes);
    store["spend_events"] = json!(spend_events_json);
    store["spent_nullifiers"] = json!(spent.iter().map(|nf| hex(nf)).collect::<Vec<_>>());
    store["carriers"] = json!(total_carriers);
    store["transactions"] = json!(total_txs);
    store["last_display"] = summary["display"].clone();
    save_store(cx, id, store)?;
    Ok(true)
}


const PRIVACY_SELF_SUBMIT_NOTE: &str =
    "Your Solana paying address is visible on chain when you submit a payment yourself.";
pub(crate) const WITHDRAWAL_LINKAGE_WARNING: &str =
    "The wallet paying the fee will be publicly linked to the address you withdraw to; use a relayer to avoid this.";
const WITHDRAWAL_DEST_PAYS_NOTE: &str =
    "The destination address is paying its own Solana fee (private if its SOL came from an unrelated source).";

const DEVNET_GENESIS_R17: &str = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG";
const EDGENET_GENESIS_R17: &str = "AE5oKD8UMTERYvmqBFaUepp6YFXUHzaeZfsxm4swKqFC";
const MAINNET_GENESIS_R17: &str = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d";

// Built-in test relayer endpoints (Kora + Aspis gateway) for devnet and Edgenet.
// Mainnet ships empty by design: no owner host is baked in.
const BUILTIN_DEVNET_RELAYERS: &[&str] = &["https://aspis.djbmaths.uk/relay/devnet"];
const BUILTIN_EDGENET_RELAYERS: &[&str] = &["https://aspis.djbmaths.uk/relay/edgenet"];
const BUILTIN_MAINNET_RELAYERS: &[&str] = &[];

fn default_relayers_for_store(store_doc: &Value) -> Vec<String> {
    let genesis = store_doc
        .get("expected_genesis")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .or_else(|| store_doc.get("genesis_hash").and_then(Value::as_str))
        .unwrap_or("");
    let slice: &[&str] = if genesis == DEVNET_GENESIS_R17 {
        BUILTIN_DEVNET_RELAYERS
    } else if genesis == EDGENET_GENESIS_R17 {
        BUILTIN_EDGENET_RELAYERS
    } else if genesis == MAINNET_GENESIS_R17 {
        BUILTIN_MAINNET_RELAYERS
    } else {
        &[]
    };
    slice.iter().map(|s| (*s).to_string()).collect()
}

fn parse_relayer_list_entries(raw: &str) -> Vec<String> {
    let mut out = Vec::new();
    for part in raw.split(|c| c == ',' || c == '\n' || c == '\r') {
        let s = part.trim().trim_end_matches('/');
        if s.is_empty() || s.starts_with('#') {
            continue;
        }
        if !out.iter().any(|x| x == s) {
            out.push(s.to_string());
        }
    }
    out
}

fn push_unique_relayers(out: &mut Vec<String>, raw: &str) {
    for s in parse_relayer_list_entries(raw) {
        if !out.iter().any(|x| x == &s) {
            out.push(s);
        }
    }
}

fn collect_relayer_candidates(o: &Opts, store_doc: &Value) -> Result<Vec<String>> {
    let mut out: Vec<String> = Vec::new();
    if let Some(entries) = &o.relayer_entries {
        for e in entries {
            push_unique_relayers(&mut out, e);
        }
        return Ok(out);
    }
    if let Some(arr) = store_doc.get("relayers").and_then(Value::as_array) {
        for item in arr {
            if let Some(u) = item.as_str() {
                push_unique_relayers(&mut out, u);
            }
        }
        return Ok(out);
    }
    Ok(default_relayers_for_store(store_doc))
}

fn record_deposit_payer(store_doc: &mut Value, payer_pk: &str) {
    let mut list: Vec<String> = store_doc
        .get("deposit_payers")
        .and_then(Value::as_array)
        .map(|a| a.iter().filter_map(|v| v.as_str().map(String::from)).collect())
        .unwrap_or_default();
    if !list.iter().any(|x| x == payer_pk) {
        list.push(payer_pk.to_string());
        store_doc["deposit_payers"] = json!(list);
    }
}

fn is_known_linked_payer(store_doc: &Value, payer_pk: &str) -> bool {
    store_doc
        .get("deposit_payers")
        .and_then(Value::as_array)
        .map(|a| a.iter().any(|v| v.as_str() == Some(payer_pk)))
        .unwrap_or(false)
}

#[derive(Clone, Debug)]
struct ProbedRelayer {
    index: usize,
    url: String,
    payout: String,
    transfer_fee: u32,
    withdrawal_fee: u32,
    is_kora: bool,
}

/// Default maximum relayer fee in pool units for Automatic relayer selection. The public demo
/// relayers charge 10 units per transfer or withdrawal; the cap allows five times that.
pub(crate) const DEFAULT_MAX_RELAYER_FEE: u32 = 50;

#[derive(Clone)]

pub(crate) enum SubmissionMode {
    Relayer {
        url: String,
        payout: String,
        fee: u32,
        tried: Vec<Value>,
    },
    SelfSubmit {
        payer: Arc<dyn TxSigner>,
        fallback: bool,
        destination_pays: bool,
        linkage_warning: bool,
        tried: Vec<Value>,
    },
    Kora {
        url: String,
        payout: String,
        fee: u32,
        paid_gateway: bool,
        tried: Vec<Value>,
    },
}

fn probe_endpoint_fees(cx: &Ctx, url: &str, asset_id: u32) -> Result<(String, u32, u32, bool)> {
    let fee_url = format!("{}/fees", url.trim_end_matches('/'));
    let (st, resp) = curl_json(cx, &fee_url, "GET", None, None, 10)?;
    if st != 200 {
        return Err(err!("GET /fees HTTP {st}"));
    }
    let v: Value = serde_json::from_slice(&resp).map_err(|_| "bad /fees JSON")?;
    let payout = v["payout_account"]
        .as_str()
        .ok_or("/fees missing payout_account")?
        .to_string();
    let is_kora = v.get("protocol").and_then(Value::as_str) == Some("kora")
        || v.get("mode").and_then(Value::as_str) == Some("kora-paid")
        || v.get("kora_signer").and_then(Value::as_str).map(|s| !s.is_empty()).unwrap_or(false);
    let rows = v["fee_table"]
        .as_array()
        .ok_or("/fees missing fee_table")?;
    for r in rows {
        if let Some(a) = r.as_array() {
            if a.len() >= 3 && a[0].as_u64() == Some(u64::from(asset_id)) {
                let tr = a[1].as_u64().ok_or("bad transfer fee")? as u32;
                let wd = a[2].as_u64().ok_or("bad withdrawal fee")? as u32;
                return Ok((payout, tr, wd, is_kora));
            }
        }
    }
    Err(err!("/fees missing asset {asset_id}"))
}

fn pick_cheapest_probed(mut list: Vec<ProbedRelayer>, is_withdrawal: bool) -> Option<ProbedRelayer> {
    if list.is_empty() {
        return None;
    }
    list.sort_by_key(|r| (if is_withdrawal { r.withdrawal_fee } else { r.transfer_fee }, r.index));
    list.into_iter().next()
}

fn fetch_kora_optional_fees(cx: &Ctx, kora_url: &str, asset_id: u32) -> Result<Option<(String, u32, u32)>> {
    let url = format!("{}/fees", kora_url.trim_end_matches('/'));
    let (st, resp) = match curl_json(cx, &url, "GET", None, None, 10) {
        Ok(v) => v,
        Err(_) => return Ok(None),
    };
    if st == 404 || st == 405 {
        return Ok(None);
    }
    if st != 200 {
        return Err(err!("kora /fees HTTP {st}"));
    }
    let v: Value = serde_json::from_slice(&resp).map_err(|_| "bad kora /fees JSON")?;
    let payout = v["payout_account"]
        .as_str()
        .ok_or("kora /fees missing payout_account")?
        .to_string();
    let rows = v["fee_table"]
        .as_array()
        .ok_or("kora /fees missing fee_table")?;
    for r in rows {
        if let Some(a) = r.as_array() {
            if a.len() >= 3 && a[0].as_u64() == Some(u64::from(asset_id)) {
                let tr = a[1].as_u64().ok_or("bad kora transfer fee")? as u32;
                let wd = a[2].as_u64().ok_or("bad kora withdrawal fee")? as u32;
                return Ok(Some((payout, tr, wd)));
            }
        }
    }
    Err(err!("kora /fees missing asset {asset_id}"))
}

fn resolve_withdrawal_self_submit(cx: &Ctx, 
    o: &Opts,
    store_doc: &Value,
    payer: Arc<dyn TxSigner>,
    expect_fee: Option<u32>,
    destination_pays_flag: bool,
    tried: Vec<Value>,
) -> Result<SubmissionMode> {
    if let Some(ef) = expect_fee {
        if ef != 0 {
            return Err(err!("fee mismatch: self-submit 0 != expected {ef}"));
        }
    }
    let allow_wd_self = o.allow_withdrawal_self_submit || o.confirm_withdrawal_link;
    let payer_pk = payer.pubkey().to_string();
    let dest_opt = o.to.as_deref();
    let is_dest_payer = dest_opt.map(|d| d == payer_pk).unwrap_or(false);
    let is_linked = is_known_linked_payer(store_doc, &payer_pk);

    if destination_pays_flag && !is_dest_payer {
        return Err(err!(
            "--destination-pays requires --payer keypair ({payer_pk}) to match --to destination ({})",
            dest_opt.unwrap_or("<missing>")
        ));
    }
    if is_dest_payer && !is_linked {
        note!(cx, "note: {WITHDRAWAL_DEST_PAYS_NOTE}");
        return Ok(SubmissionMode::SelfSubmit {
            payer,
            fallback: false,
            destination_pays: true,
            linkage_warning: false,
            tried,
        });
    }
    if !allow_wd_self {
        return Err(Error::LinkageNotAcknowledged(format!(
            "withdrawal self-submit refused without explicit opt-in: {WITHDRAWAL_LINKAGE_WARNING} Pass --allow-withdrawal-self-submit to proceed, or use --destination-pays --payer <DEST_KEYPAIR_FILE>."
        )));
    }
    if is_linked {
        note!(cx, "warning: {WITHDRAWAL_LINKAGE_WARNING}");
    } else {
        note!(cx, "note: {PRIVACY_SELF_SUBMIT_NOTE}");
    }
    Ok(SubmissionMode::SelfSubmit {
        payer,
        fallback: false,
        destination_pays: is_dest_payer,
        linkage_warning: is_linked,
        tried,
    })
}

fn resolve_cli_submission(cx: &Ctx, 
    o: &Opts,
    store_doc: &Value,
    asset_id: u32,
    is_withdrawal: bool,
    expect_fee: Option<u32>,
) -> Result<SubmissionMode> {
    let self_submit_flag = o.self_submit;
    let dest_pays_flag = o.destination_pays;
    let kora_opt = o.kora.as_deref();
    if (self_submit_flag || dest_pays_flag) && kora_opt.is_some() {
        return Err("cannot combine --self-submit / --destination-pays with --kora".into());
    }
    if let Some(ku) = kora_opt {
        let (payout, fee, paid_gateway) = match fetch_kora_optional_fees(cx, ku, asset_id)? {
            Some((p, tr, wd)) => (p, if is_withdrawal { wd } else { tr }, true),
            None => (Pubkey::default().to_string(), 0u32, false),
        };
        if let Some(ef) = expect_fee {
            if ef != fee {
                return Err(err!("fee mismatch: kora {fee} != expected {ef}"));
            }
        }
        return Ok(SubmissionMode::Kora {
            url: ku.trim_end_matches('/').to_string(),
            payout,
            fee,
            paid_gateway,
            tried: vec![json!({"url": ku.trim_end_matches('/'), "ok": true, "protocol": "kora"})],
        });
    }
    if dest_pays_flag {
        if !is_withdrawal {
            return Err("--destination-pays is only valid for withdrawals".into());
        }
        let payer = o
            .payer
            .clone()
            .ok_or_else(|| Error::InvalidInput("--destination-pays requires --payer <DEST_KEYPAIR_FILE>".into()))?;
        return resolve_withdrawal_self_submit(cx, o, store_doc, payer, expect_fee, true, Vec::new());
    }
    if self_submit_flag {
        let payer = o
            .payer
            .clone()
            .ok_or_else(|| Error::InvalidInput("--self-submit requires --payer <KEYPAIR_FILE>".into()))?;
        if is_withdrawal {
            return resolve_withdrawal_self_submit(cx, o, store_doc, payer, expect_fee, false, Vec::new());
        }
        if let Some(ef) = expect_fee {
            if ef != 0 {
                return Err(err!("fee mismatch: self-submit 0 != expected {ef}"));
            }
        }
        note!(cx, "note: {PRIVACY_SELF_SUBMIT_NOTE}");
        return Ok(SubmissionMode::SelfSubmit {
            payer,
            fallback: false,
            destination_pays: false,
            linkage_warning: false,
            tried: Vec::new(),
        });
    }

    // Automatic mode: probe every candidate relayer (Kora gateway or relayer_v2) and pick the cheapest responsive one.
    let candidates = collect_relayer_candidates(o, store_doc)?;
    let mut tried: Vec<Value> = Vec::new();
    let mut responsive: Vec<ProbedRelayer> = Vec::new();
    for (index, url) in candidates.iter().enumerate() {
        match probe_endpoint_fees(cx, url, asset_id) {
            Ok((payout, tr_fee, wd_fee, is_kora)) => {
                tried.push(json!({
                    "url": url,
                    "ok": true,
                    "protocol": if is_kora { "kora" } else { "relayer_v2" },
                    "transfer": tr_fee,
                    "withdrawal": wd_fee,
                }));
                responsive.push(ProbedRelayer {
                    index,
                    url: url.clone(),
                    payout,
                    transfer_fee: tr_fee,
                    withdrawal_fee: wd_fee,
                    is_kora,
                });
            }
            Err(e) => {
                tried.push(json!({"url": url, "ok": false, "error": e.to_string()}));
            }
        }
    }
    // Fee cap: a relayer may charge any fee the note covers, so Automatic mode refuses offers
    // above the cap (an explicit --expect-fee raises it to that fee).
    let cap = o.max_fee.unwrap_or(DEFAULT_MAX_RELAYER_FEE).max(expect_fee.unwrap_or(0));
    let fee_of = |r: &ProbedRelayer| if is_withdrawal { r.withdrawal_fee } else { r.transfer_fee };
    let cheapest_over_cap = responsive.iter().map(fee_of).filter(|f| *f > cap).min();
    let responsive: Vec<ProbedRelayer> = responsive
        .into_iter()
        .filter(|r| {
            let ok = fee_of(r) <= cap;
            if !ok {
                for t in tried.iter_mut() {
                    if t["url"].as_str() == Some(r.url.as_str()) {
                        t["above_fee_cap"] = json!(cap);
                    }
                }
            }
            ok
        })
        .collect();
    if let Some(best) = pick_cheapest_probed(responsive, is_withdrawal) {
        let fee = if is_withdrawal { best.withdrawal_fee } else { best.transfer_fee };
        if let Some(ef) = expect_fee {
            if ef != fee {
                return Err(err!("fee mismatch: relayer {} {fee} != expected {ef}", best.url));
            }
        }
        if best.is_kora {
            return Ok(SubmissionMode::Kora {
                url: best.url,
                payout: best.payout,
                fee,
                paid_gateway: true,
                tried,
            });
        }
        return Ok(SubmissionMode::Relayer {
            url: best.url,
            payout: best.payout,
            fee,
            tried,
        });
    }

    // No relayer responded, or every offer is above the cap.
    if let Some(cheapest) = cheapest_over_cap {
        if is_withdrawal || o.payer.is_none() {
            return Err(Error::RelayerFeeAboveCap { cheapest, cap });
        }
        note!(cx, "note: every responsive relayer charges more than the maximum fee ({cheapest} > {cap} units)");
    }
    if is_withdrawal {
        // Withdrawals NEVER self-submit silently when relayers are down.
        return Err(Error::NoRelayer(format!(
            "no relayer responded for withdrawal (never self-submitting silently). Options: (1) wait and retry with a responsive relayer, (2) have the destination pay its own fee with `--destination-pays --payer <DEST_KEYFILE>`, or (3) pay from another wallet with `--self-submit --payer <KEYFILE> --allow-withdrawal-self-submit` ({WITHDRAWAL_LINKAGE_WARNING}). Tried: {}",
            serde_json::to_string(&tried).unwrap_or_default()
        )));
    }

    if let Some(payer) = o.payer.clone() {
        if let Some(ef) = expect_fee {
            if ef != 0 {
                return Err(err!("fee mismatch: self-submit fallback 0 != expected {ef}"));
            }
        }
        let fallback = !candidates.is_empty();
        if fallback {
            note!(cx, "note: all configured relayers failed; falling back to self-submit. {PRIVACY_SELF_SUBMIT_NOTE}");
        } else {
            note!(cx, "note: no relayers configured; using self-submit. {PRIVACY_SELF_SUBMIT_NOTE}");
        }
        return Ok(SubmissionMode::SelfSubmit {
            payer,
            fallback,
            destination_pays: false,
            linkage_warning: false,
            tried,
        });
    }
    if candidates.is_empty() {
        Err(Error::NoRelayer("no relayer configured; pass --relayer <URL>, configure relayers with `cli_wallet_v2 relayers --set ...`, pass --kora <URL>, or pass --self-submit --payer <KEYPAIR_FILE>".into()))
    } else {
        Err(Error::NoRelayer(format!(
            "all {} configured relayer(s) failed and no --payer keypair was provided for self-submit fallback: {}",
            candidates.len(),
            serde_json::to_string(&tried).unwrap_or_default()
        )))
    }
}

pub(crate) fn cmd_relayers(cx: &Ctx, o: &Opts) -> Result<Value> {
    let secret = o.unlock()?;
    let _lock = cx.store.lock()?;
    let id = WalletIdentity::load_encrypted(cx, &secret)?;
    let mut store_doc = load_store(cx, &id)?;
    let clear = o.clear;
    let reset_default = o.reset_default;
    let set_opt = o.set.as_deref();
    if reset_default {
        if let Some(obj) = store_doc.as_object_mut() {
            obj.remove("relayers");
        }
        save_store(cx, &id, &store_doc)?;
    } else if clear {
        store_doc["relayers"] = json!([]);
        save_store(cx, &id, &store_doc)?;
    } else if let Some(raw) = set_opt {
        let list = parse_relayer_list_entries(raw);
        store_doc["relayers"] = json!(list);
        save_store(cx, &id, &store_doc)?;
    }
    let current = collect_relayer_candidates(&Opts::default(), &store_doc)?;
    let custom = store_doc.get("relayers").is_some();
    Ok(json!({"relayers": current, "custom": custom}))
}

type DeferredCleanup = Box<dyn FnOnce() + Send>;

fn cli_self_submit_send_v1_tx_opts(
    rpc: &CliRpc,
    wire: &[u8],
    expected_sig: &str,
    timeout_s: u64,
    want_meta: bool,
) -> Result<(String, Option<u64>, Option<u64>)> {
    let encoded = STANDARD.encode(wire);
    let returned = rpc
        .call(
            "sendTransaction",
            json!([encoded, {"encoding": "base64", "skipPreflight": false, "preflightCommitment": "confirmed", "maxRetries": 5}]),
        )?
        .as_str()
        .ok_or("sendTransaction missing signature")?
        .to_string();
    if returned != expected_sig {
        return Err(err!("signature mismatch: {returned} != {expected_sig}"));
    }
    let deadline = Instant::now() + Duration::from_secs(timeout_s);
    while Instant::now() < deadline {
        let st = rpc.call(
            "getSignatureStatuses",
            json!([[expected_sig], {"searchTransactionHistory": true}]),
        )?;
        let row = &st["value"][0];
        if !row.is_null() {
            if !row["err"].is_null() {
                return Err(err!("tx {expected_sig} failed: {}", row["err"]));
            }
            let cs = row["confirmationStatus"].as_str().unwrap_or("");
            if cs == "confirmed" || cs == "finalized" {
                let mut cu = None;
                let mut slot = row["slot"].as_u64();
                if want_meta {
                    for _ in 0..20 {
                        if let Ok(tx) = rpc.call(
                            "getTransaction",
                            json!([expected_sig, {"encoding": "json", "commitment": "confirmed", "maxSupportedTransactionVersion": 1}]),
                        ) {
                            if !tx.is_null() {
                                cu = tx["meta"]["computeUnitsConsumed"].as_u64();
                                if tx["slot"].as_u64().is_some() {
                                    slot = tx["slot"].as_u64();
                                }
                                break;
                            }
                        }
                        thread::sleep(Duration::from_millis(100));
                    }
                }
                return Ok((expected_sig.to_string(), cu, slot));
            }
        }
        thread::sleep(Duration::from_millis(100));
    }
    Err(err!("timeout waiting for tx {expected_sig}"))
}

fn parallel_send_chunks(
    rpc: &CliRpc,
    batch: Vec<(usize, String, Option<String>)>,
) -> Vec<(usize, String)> {
    thread::scope(|s| {
        let mut handles = Vec::with_capacity(batch.len());
        for (idx, b64_wire, expected_sig) in batch {
            let rpc_c = rpc.clone_client();
            handles.push(s.spawn(move || {
                let res = rpc_c.call(
                    "sendTransaction",
                    json!([b64_wire, {"encoding": "base64", "skipPreflight": true, "maxRetries": 5}]),
                );
                match res {
                    Ok(sig_v) => {
                        if let Some(sig) = sig_v.as_str() {
                            if let Some(exp) = expected_sig {
                                if sig != exp {
                                    return None;
                                }
                            }
                            return Some((idx, sig.to_string()));
                        }
                        None
                    }
                    Err(_) => None,
                }
            }));
        }
        let mut sent = Vec::new();
        for h in handles {
            if let Ok(Some(item)) = h.join() {
                sent.push(item);
            }
        }
        sent
    })
}

fn verify_staged_proof_readback(
    rpc: &CliRpc,
    proof_pk: Pubkey,
    expected_owner: Pubkey,
    expected_blob: &[u8],
) -> bool {
    let want_owner = expected_owner.to_string();
    for _ in 0..10 {
        if let Ok(info) = rpc.call(
            "getAccountInfo",
            json!([proof_pk.to_string(), {"encoding": "base64", "commitment": "confirmed"}]),
        ) {
            let val = &info["value"];
            if val["owner"].as_str() == Some(want_owner.as_str()) {
                if let Some(b64) = val["data"][0].as_str() {
                    if let Ok(raw) = STANDARD.decode(b64) {
                        if raw == expected_blob {
                            return true;
                        }
                    }
                }
            }
        }
        thread::sleep(Duration::from_millis(100));
    }
    false
}

fn cli_get_blockhash_32(rpc: &CliRpc) -> Result<[u8; 32]> {
    let bh = rpc
        .call("getLatestBlockhash", json!([{"commitment": "confirmed"}]))?["value"]["blockhash"]
        .as_str()
        .ok_or("missing blockhash")?
        .to_string();
    Ok(v2_browser_wallet::self_submit_v1::bs58_decode_32(&bh)?)
}

fn cli_detect_registry_v1(rpc: &CliRpc, registry: Pubkey, pool: Pubkey, mint: Pubkey) -> bool {
    let v2_pda = v2_browser_wallet::self_submit_v1::registry_v2_pda(registry, pool, mint);
    match rpc.call(
        "getAccountInfo",
        json!([v2_pda.to_string(), {"encoding": "base64", "commitment": "confirmed"}]),
    ) {
        Ok(v) => v["value"].is_null(),
        Err(_) => false,
    }
}

fn cli_self_submit_payment(
    cx: &Ctx,
    id: &WalletIdentity,
    rpc: &CliRpc,
    store_doc: &Value,
    body: &[u8],
    payer: &dyn TxSigner,
) -> Result<(Option<u64>, Value, Option<DeferredCleanup>)> {
    use aspis_statement::pool_v1::f5w24_types::PaymentPublic24;
    use v2_browser_wallet::self_submit_v1::{
        parse_relay_body, SelfSubmitPlan, STRICT_CU_LIMIT, VCHECK_ACCOUNT_BYTES,
    };
    let payer_pk = payer.pubkey();
    let pool = Pubkey::from_str(store_doc["pool"].as_str().ok_or("pool")?).map_err(|e| Error::Protocol(e.to_string()))?;
    let mint = Pubkey::from_str(store_doc["mint"].as_str().ok_or("mint")?).map_err(|e| Error::Protocol(e.to_string()))?;
    let registry = Pubkey::from_str(store_doc["registry"].as_str().ok_or("registry")?).map_err(|e| Error::Protocol(e.to_string()))?;
    let verifier = Pubkey::from_str(store_doc["verifier"].as_str().ok_or("verifier")?).map_err(|e| Error::Protocol(e.to_string()))?;
    let upload = Pubkey::from_str(store_doc["upload"].as_str().ok_or("upload")?).map_err(|e| Error::Protocol(e.to_string()))?;

    let parsed = parse_relay_body(body)?;
    // When the withdrawal destination itself pays the fee, use a fresh ephemeral
    // session keypair funded by `payer_pk` and swept back after closing staging.
    // This satisfies `aspis-pool`'s `require_unique_accounts` check (`payer != destination`)
    // without touching any on-chain program, matching the browser wallet's flow.
    let use_ephemeral = match parsed.request.payment {
        PaymentPublic24::Withdrawal(w) => w.destination_token_account == payer_pk.to_bytes(),
        _ => false,
    };
    let session = if use_ephemeral { Some(crate::signer::Keypair::generate()?) } else { None };
    let active: &dyn TxSigner = match &session {
        Some(k) => k,
        None => payer,
    };
    let active_pk = active.pubkey();

    let mut seed_raw = [0u8; 16];
    getrandom::fill(&mut seed_raw).map_err(|_| "entropy failed")?;
    let seed_str = hex(&seed_raw);
    let blob_len = parsed.afterstate_bytes.len() + parsed.proof.len();

    // Fetch registry version, rent minimums, and initial blockhash concurrently.
    let (use_reg_v1, proof_rent, vcheck_rent, marker_rent, acct_rent, bh_init) = thread::scope(|s| {
        let r1 = rpc.clone_client();
        let h_reg = s.spawn(move || cli_detect_registry_v1(&r1, registry, pool, mint));
        let r2 = rpc.clone_client();
        let h_pr = s.spawn(move || {
            r2.call("getMinimumBalanceForRentExemption", json!([blob_len]))
                .and_then(|v| v.as_u64().ok_or_else(|| "proof rent".into()))
        });
        let r3 = rpc.clone_client();
        let h_vr = s.spawn(move || {
            r3.call("getMinimumBalanceForRentExemption", json!([VCHECK_ACCOUNT_BYTES]))
                .and_then(|v| v.as_u64().ok_or_else(|| "vcheck rent".into()))
        });
        let r4 = rpc.clone_client();
        let h_mr = s.spawn(move || {
            if !use_ephemeral {
                return 0u64;
            }
            r4.call("getMinimumBalanceForRentExemption", json!([113u64]))
                .ok()
                .and_then(|v| v.as_u64())
                .unwrap_or(1_677_120)
        });
        let r5 = rpc.clone_client();
        let h_ar = s.spawn(move || {
            if !use_ephemeral {
                return 0u64;
            }
            r5.call("getMinimumBalanceForRentExemption", json!([0u64]))
                .ok()
                .and_then(|v| v.as_u64())
                .unwrap_or(890_880)
        });
        let r6 = rpc.clone_client();
        let h_bh = s.spawn(move || cli_get_blockhash_32(&r6));
        Ok::<_, Error>((
            h_reg.join().map_err(|_| "prep thread panicked")?,
            h_pr.join().map_err(|_| "prep thread panicked")??,
            h_vr.join().map_err(|_| "prep thread panicked")??,
            h_mr.join().map_err(|_| "prep thread panicked")?,
            h_ar.join().map_err(|_| "prep thread panicked")?,
            h_bh.join().map_err(|_| "prep thread panicked")??,
        ))
    })?;

    let plan = SelfSubmitPlan::build(
        &parsed, pool, mint, registry, verifier, upload, active_pk, seed_str, use_reg_v1,
    )?;

    let mut txs: Vec<Value> = Vec::new();
    let mut session_fund_sig: Option<String> = None;
    let mut bh_active = bh_init;
    let mut bh_at = Instant::now();
    if use_ephemeral {
        let session_lamports = proof_rent
            .saturating_add(vcheck_rent)
            .saturating_add(marker_rent)
            .saturating_add(acct_rent)
            .saturating_add(500_000);
        // Persist the session key and staging accounts before funding so an interrupted run
        // can close both staging accounts and sweep every lamport on the next sync.
        if let Some(k) = &session {
            session_key_record_with_staging(
                cx,
                id,
                k,
                &payer_pk,
                Some((plan.proof_pk, plan.vcheck_pk, plan.seed_str.clone(), upload, verifier)),
            )?;
        }
        let fund_ix = solana_program::system_instruction::transfer(&payer_pk, &active_pk, session_lamports);
        let (fw, fexp) = sign_v1_tx(&[fund_ix], payer, bh_active, 200_000)?;
        let (fsig, fcu, fslot) = cli_self_submit_send_v1_tx_opts(rpc, &fw, &fexp, 120, false)?;
        txs.push(json!({"stage": "session_fund", "sig": fsig, "state": "confirmed", "cu": fcu, "slot": fslot}));
        session_fund_sig = Some(fsig);
    }

    let open_ixs = plan.open_ixs(proof_rent, vcheck_rent);
    if bh_at.elapsed() >= Duration::from_secs(15) {
        bh_active = cli_get_blockhash_32(rpc)?;
        bh_at = Instant::now();
    }
    let (open_wire, open_expected) = sign_v1_tx(&open_ixs, active, bh_active, 200_000)?;
    let (open_sig, open_cu, open_slot) =
        cli_self_submit_send_v1_tx_opts(rpc, &open_wire, &open_expected, 120, false)?;
    txs.push(json!({"stage": "fund", "sig": open_sig, "state": "confirmed", "cu": open_cu, "slot": open_slot}));

    let run_upload_and_settle = (|| -> Result<(Option<u64>, Value)> {
        let n_chunks = plan.chunk_count();
        let mut done: Vec<Option<String>> = vec![None; n_chunks];
        for round in 0..4 {
            let pending: Vec<usize> = (0..n_chunks).filter(|&i| done[i].is_none()).collect();
            if pending.is_empty() {
                break;
            }
            let bh = if round == 0 && bh_at.elapsed() < Duration::from_secs(15) {
                bh_active
            } else {
                let fresh = cli_get_blockhash_32(rpc)?;
                bh_active = fresh;
                bh_at = Instant::now();
                fresh
            };
            let mut batch: Vec<(usize, String, Option<String>)> = Vec::with_capacity(pending.len());
            for &idx in &pending {
                let ix = plan.chunk_ix(idx)?;
                let (wire, sig) = sign_v1_tx(&[ix], active, bh, 200_000)?;
                batch.push((idx, STANDARD.encode(&wire), Some(sig)));
            }
            let sent_batch = parallel_send_chunks(rpc, batch);
            let deadline = Instant::now() + Duration::from_secs(30);
            let mut inflight = sent_batch;
            while !inflight.is_empty() && Instant::now() < deadline {
                let sigs: Vec<String> = inflight.iter().map(|(_, s)| s.clone()).collect();
                if let Ok(st) = rpc.call(
                    "getSignatureStatuses",
                    json!([sigs, {"searchTransactionHistory": true}]),
                ) {
                    let mut next = Vec::new();
                    for ((idx, sig), row) in inflight
                        .into_iter()
                        .zip(st["value"].as_array().cloned().unwrap_or_default())
                    {
                        if !row.is_null() && row["err"].is_null() {
                            let cs = row["confirmationStatus"].as_str().unwrap_or("");
                            if cs == "confirmed" || cs == "finalized" {
                                done[idx] = Some(sig);
                                continue;
                            }
                        }
                        if row.is_null() || row["err"].is_null() {
                            next.push((idx, sig));
                        }
                    }
                    inflight = next;
                }
                if !inflight.is_empty() {
                    thread::sleep(Duration::from_millis(100));
                }
            }
            if round + 1 < 4 && done.iter().any(Option::is_none) {
                thread::sleep(Duration::from_millis(150));
            }
        }
        if done.iter().any(Option::is_none) {
            return Err("self-submit upload incomplete".into());
        }
        for s in done.into_iter().flatten() {
            txs.push(json!({"stage": "upload", "sig": s, "state": "confirmed"}));
        }
        if !verify_staged_proof_readback(rpc, plan.proof_pk, plan.upload, &plan.blob) {
            return Err("self-submit staged proof readback mismatch".into());
        }
        let settle_ixs = plan.settle_ixs();
        let bh3 = if bh_at.elapsed() < Duration::from_secs(15) {
            bh_active
        } else {
            let fresh = cli_get_blockhash_32(rpc)?;
            bh_active = fresh;
            bh_at = Instant::now();
            fresh
        };
        let (settle_wire, settle_expected) =
            sign_v1_tx(&settle_ixs, active, bh3, STRICT_CU_LIMIT)?;
        let (verify_sig, verify_cu, verify_slot) =
            cli_self_submit_send_v1_tx_opts(rpc, &settle_wire, &settle_expected, 120, true)?;
        txs.push(json!({
            "stage": "verify",
            "sig": verify_sig,
            "state": "confirmed",
            "cu": verify_cu,
            "slot": verify_slot,
        }));
        Ok((verify_cu, json!({
            "outcome": "settled",
            "fee_payer": active_pk.to_string(),
            "funding_payer": payer_pk.to_string(),
            "ephemeral_session": use_ephemeral,
            "session_fund_sig": session_fund_sig,
            "proof_pk": plan.proof_pk.to_string(),
            "vcheck_pk": plan.vcheck_pk.to_string(),
            "privacy_notice": PRIVACY_SELF_SUBMIT_NOTE,
            "txs": txs,
        })))
    })();

    let close_ixs = plan.close_ixs(true, true);
    match run_upload_and_settle {
        Ok((cu, st)) => {
            // Defer close + sweep to background after settlement verification so the user
            // sees settled immediately; for non-ephemeral payers (who cannot be signed from a
            // background thread because `&dyn TxSigner` is borrowed), pre-sign close now.
            let bg: Option<DeferredCleanup> = if let Some(k) = session {
                let rpc_bg = rpc.clone_client();
                let cx_bg = cx.clone();
                let ck_bg = id.change_key()?;
                let aad_bg = session_keys_aad(id);
                let bh_hint = if bh_at.elapsed() < Duration::from_secs(15) { Some(bh_active) } else { None };
                Some(Box::new(move || {
                    for attempt in 0..3 {
                        let bh = if attempt == 0 {
                            bh_hint.or_else(|| cli_get_blockhash_32(&rpc_bg).ok())
                        } else {
                            cli_get_blockhash_32(&rpc_bg).ok()
                        };
                        if let Some(bh4) = bh {
                            if let Ok((cw, csig)) = sign_v1_tx(&close_ixs, &k, bh4, 200_000) {
                                if cli_self_submit_send_v1_tx_opts(&rpc_bg, &cw, &csig, 120, false).is_ok() {
                                    break;
                                }
                            }
                        }
                        thread::sleep(Duration::from_millis(250));
                    }
                    if sweep_session_key(&rpc_bg, &k, &payer_pk).is_ok() {
                        let _ = session_key_forget_with_key(&cx_bg, &ck_bg, &aad_bg, &k.pubkey());
                    }
                }))
            } else {
                let bh_cl = if bh_at.elapsed() < Duration::from_secs(15) {
                    Ok(bh_active)
                } else {
                    cli_get_blockhash_32(rpc)
                };
                if let Ok(bh4) = bh_cl {
                    if let Ok((cw, csig)) = sign_v1_tx(&close_ixs, active, bh4, 200_000) {
                        let rpc_bg = rpc.clone_client();
                        Some(Box::new(move || {
                            let _ = cli_self_submit_send_v1_tx_opts(&rpc_bg, &cw, &csig, 120, false);
                        }))
                    } else {
                        None
                    }
                } else {
                    None
                }
            };
            Ok((cu, st, bg))
        }
        Err(e) => {
            for _ in 0..3 {
                if let Ok(bh4) = cli_get_blockhash_32(rpc) {
                    if let Ok((cw, csig)) = sign_v1_tx(&close_ixs, active, bh4, 200_000) {
                        if cli_self_submit_send_v1_tx_opts(rpc, &cw, &csig, 120, false).is_ok() {
                            break;
                        }
                    }
                }
                thread::sleep(Duration::from_millis(250));
            }
            if let Some(k) = &session {
                match sweep_session_key(rpc, k, &payer_pk) {
                    Ok(_) => {
                        let _ = session_key_forget(cx, id, &k.pubkey());
                    }
                    Err(se) => note!(cx, "note: session key sweep deferred to the next sync ({se})"),
                }
            }
            Err(e)
        }
    }
}

/// Sign a Transaction V1 with `signer`; byte-identical to the browser wallet's
/// `build_and_sign_v1_tx` for an in-memory key, but works with any [`TxSigner`].
fn sign_v1_tx(
    ixs: &[Instruction],
    signer: &dyn TxSigner,
    blockhash: [u8; 32],
    cu_limit: u32,
) -> Result<(Vec<u8>, String)> {
    use v2_browser_wallet::self_submit_v1::{build_unsigned_v1_tx, compile_v1_message};
    let msg = compile_v1_message(ixs, signer.pubkey(), blockhash, cu_limit)?;
    let raw_msg = msg.serialize();
    let mut wire = build_unsigned_v1_tx(ixs, signer.pubkey(), blockhash, cu_limit)?;
    // Transaction V1 wire = message || signatures (64 bytes each, count in the message header).
    let n = raw_msg.len();
    if wire.len() != n + 64 || wire[..n] != raw_msg[..] || wire[n..].iter().any(|b| *b != 0) {
        return Err("unexpected Transaction V1 wire layout".into());
    }
    let sig = checked_sign(signer, &raw_msg)?;
    wire[n..].copy_from_slice(&sig);
    Ok((wire, b58(&sig)))
}

const SESSION_KEYS_FILE: &str = "session-keys.enc";

fn session_keys_aad(id: &WalletIdentity) -> String {
    format!("aspis:v2:session-keys:v1:{}:{}:{}", id.owner_hex, id.pool, id.mint)
}

fn session_keys_load(cx: &Ctx, id: &WalletIdentity) -> Result<Vec<Value>> {
    let Some(raw) = cx.store.read(SESSION_KEYS_FILE)? else { return Ok(Vec::new()) };
    if raw.is_empty() {
        return Ok(Vec::new());
    }
    let ck = id.change_key()?;
    let pt = Zeroizing::new(
        opfs_open_bytes(&ck, &session_keys_aad(id), &raw)
            .map_err(|_| Error::Store("session key store authentication failed".into()))?,
    );
    let v: Value = serde_json::from_slice(&pt).map_err(|_| Error::Store("corrupt session key store".into()))?;
    Ok(v.as_array().cloned().unwrap_or_default())
}

fn session_keys_save(cx: &Ctx, id: &WalletIdentity, list: &[Value]) -> Result<()> {
    let ck = id.change_key()?;
    let body = Zeroizing::new(serde_json::to_vec(list).map_err(|e| Error::Store(e.to_string()))?);
    let sealed = opfs_seal_bytes(&ck, &session_keys_aad(id), &body)
        .map_err(|e| Error::Store(format!("session key seal failed: {e:?}")))?;
    cx.store.replace(SESSION_KEYS_FILE, &sealed)
}

/// Durably record a destination-pays session key (and optional staging account metadata)
/// before it is funded.
fn session_key_record_with_staging(
    cx: &Ctx,
    id: &WalletIdentity,
    k: &crate::signer::Keypair,
    funder: &Pubkey,
    staging: Option<(Pubkey, Pubkey, String, Pubkey, Pubkey)>,
) -> Result<()> {
    let mut list = session_keys_load(cx, id)?;
    let seed = k.secret_seed().ok_or("session key")?;
    let mut entry = json!({
        "seed": hex(&seed[..]),
        "pubkey": k.pubkey().to_string(),
        "funder": funder.to_string(),
    });
    if let Some((proof_pk, vcheck_pk, seed_str, upload, verifier)) = staging {
        entry["proof_pk"] = json!(proof_pk.to_string());
        entry["vcheck_pk"] = json!(vcheck_pk.to_string());
        entry["seed_str"] = json!(seed_str);
        entry["upload"] = json!(upload.to_string());
        entry["verifier"] = json!(verifier.to_string());
    }
    list.push(entry);
    session_keys_save(cx, id, &list)
}

/// Durably record a destination-pays session key before it is funded.
#[cfg(test)]
fn session_key_record(cx: &Ctx, id: &WalletIdentity, k: &crate::signer::Keypair, funder: &Pubkey) -> Result<()> {
    session_key_record_with_staging(cx, id, k, funder, None)
}

fn session_key_forget_with_key(cx: &Ctx, ck: &ChangeNoteKey, aad: &str, pk: &Pubkey) -> Result<()> {
    let Some(raw) = cx.store.read(SESSION_KEYS_FILE)? else { return Ok(()) };
    if raw.is_empty() {
        return Ok(());
    }
    let pt = Zeroizing::new(
        opfs_open_bytes(ck, aad, &raw)
            .map_err(|_| Error::Store("session key store authentication failed".into()))?,
    );
    let v: Value = serde_json::from_slice(&pt).map_err(|_| Error::Store("corrupt session key store".into()))?;
    let list: Vec<Value> = v
        .as_array()
        .cloned()
        .unwrap_or_default()
        .into_iter()
        .filter(|r| r["pubkey"].as_str() != Some(&pk.to_string()))
        .collect();
    let body = Zeroizing::new(serde_json::to_vec(&list).map_err(|e| Error::Store(e.to_string()))?);
    let sealed = opfs_seal_bytes(ck, aad, &body)
        .map_err(|e| Error::Store(format!("session key seal failed: {e:?}")))?;
    cx.store.replace(SESSION_KEYS_FILE, &sealed)
}

fn session_key_forget(cx: &Ctx, id: &WalletIdentity, pk: &Pubkey) -> Result<()> {
    let ck = id.change_key()?;
    session_key_forget_with_key(cx, &ck, &session_keys_aad(id), pk)
}

/// Send a session key's remaining lamports (above the 5,000-lamport fee) back to `funder`.
/// `Ok(None)` when nothing is left to sweep.
fn sweep_session_key(rpc: &CliRpc, k: &crate::signer::Keypair, funder: &Pubkey) -> Result<Option<String>> {
    let mut last: Option<Error> = None;
    for _ in 0..4 {
        match rpc.call("getBalance", json!([k.pubkey().to_string(), {"commitment": "confirmed"}])) {
            Ok(bal_v) => {
                let rem = bal_v["value"].as_u64().unwrap_or(0);
                if rem <= 5_000 {
                    return Ok(None);
                }
                let r = cli_get_blockhash_32(rpc).and_then(|bh5| {
                    let sweep_ix = solana_program::system_instruction::transfer(&k.pubkey(), funder, rem - 5_000);
                    let (sw, sexp) = sign_v1_tx(&[sweep_ix], k, bh5, 200_000)?;
                    cli_self_submit_send_v1_tx_opts(rpc, &sw, &sexp, 120, false)
                });
                match r {
                    Ok((sig, _, _)) => return Ok(Some(sig)),
                    Err(e) => last = Some(e),
                }
            }
            Err(e) => last = Some(e),
        }
        thread::sleep(Duration::from_millis(250));
    }
    Err(last.unwrap_or_else(|| "sweep failed".into()))
}

/// Sweep every recorded session key (left by an interrupted destination-pays withdrawal
/// or deferred background cleanup), closing any remaining staging accounts first.
/// Failures are reported as notes and retried at the next sync.
fn sweep_recorded_session_keys(cx: &Ctx, id: &WalletIdentity, rpc: &CliRpc) {
    let list = match session_keys_load(cx, id) {
        Ok(l) => l,
        Err(e) => {
            note!(cx, "note: cannot read session key store ({e})");
            return;
        }
    };
    for r in list {
        let (Some(seed_hex), Some(funder)) = (r["seed"].as_str(), r["funder"].as_str()) else { continue };
        let (Ok(seed), Ok(funder)) = (unhex_fixed::<32>(seed_hex), Pubkey::from_str(funder)) else { continue };
        let k = crate::signer::Keypair::from_seed(seed);
        if let (Some(proof_s), Some(vcheck_s), Some(seed_str), Some(up_s), Some(ver_s)) = (
            r["proof_pk"].as_str(),
            r["vcheck_pk"].as_str(),
            r["seed_str"].as_str(),
            r["upload"].as_str(),
            r["verifier"].as_str(),
        ) {
            if let (Ok(proof_pk), Ok(vcheck_pk), Ok(upload), Ok(verifier)) = (
                Pubkey::from_str(proof_s),
                Pubkey::from_str(vcheck_s),
                Pubkey::from_str(up_s),
                Pubkey::from_str(ver_s),
            ) {
                let mut close_ixs = Vec::new();
                if rpc
                    .call("getAccountInfo", json!([proof_pk.to_string(), {"encoding": "base64", "commitment": "confirmed"}]))
                    .map(|v| !v["value"].is_null())
                    .unwrap_or(false)
                {
                    close_ixs.push(v2_browser_wallet::self_submit_v1::upload_close_ix(
                        upload, proof_pk, k.pubkey(), seed_str,
                    ));
                }
                if rpc
                    .call("getAccountInfo", json!([vcheck_pk.to_string(), {"encoding": "base64", "commitment": "confirmed"}]))
                    .map(|v| !v["value"].is_null())
                    .unwrap_or(false)
                {
                    close_ixs.push(v2_browser_wallet::self_submit_v1::verifier_close_checkpoint_ix(
                        verifier, vcheck_pk, k.pubkey(), seed_str,
                    ));
                }
                if !close_ixs.is_empty() {
                    if let Ok(bh) = cli_get_blockhash_32(rpc) {
                        if let Ok((cw, csig)) = sign_v1_tx(&close_ixs, &k, bh, 200_000) {
                            let _ = cli_self_submit_send_v1_tx_opts(rpc, &cw, &csig, 120, false);
                        }
                    }
                }
            }
        }
        match sweep_session_key(rpc, &k, &funder) {
            Ok(sig) => {
                if let Some(sig) = sig {
                    note!(cx, "note: swept an interrupted withdrawal's session key back to its funding payer ({sig})");
                }
                let _ = session_key_forget(cx, id, &k.pubkey());
            }
            Err(e) => note!(cx, "note: session key sweep failed, will retry at the next sync ({e})"),
        }
    }
}

fn kora_rpc_call(cx: &Ctx, kora_url: &str, method: &str, params: Value) -> Result<Value> {
    let body = json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params})
        .to_string()
        .into_bytes();
    let (st, resp) = curl_json(cx, kora_url, "POST", Some("application/json"), Some(&body), 120)?;
    if st != 200 {
        let preview = String::from_utf8_lossy(&resp);
        return Err(err!("kora HTTP {st}: {preview}"));
    }
    let v: Value = serde_json::from_slice(&resp).map_err(|_| "bad kora JSON")?;
    if !v["error"].is_null() {
        return Err(err!("kora {method} error: {}", v["error"]));
    }
    Ok(v["result"].clone())
}

fn kora_sign_only(cx: &Ctx, kora_url: &str, signer_pk: &str, wire: &[u8]) -> Result<String> {
    let b64 = STANDARD.encode(wire);
    let res = kora_rpc_call(cx, 
        kora_url,
        "signTransaction",
        json!({
            "transaction": b64,
            "signer_key": signer_pk,
        }),
    )?;
    res["signed_transaction"]
        .as_str()
        .ok_or_else(|| Error::Relayer("kora signTransaction missing signed_transaction".into()))
        .map(String::from)
}

fn kora_sign_and_send(cx: &Ctx, kora_url: &str, signer_pk: &str, wire: &[u8]) -> Result<String> {
    let b64 = STANDARD.encode(wire);
    let mut last_err = Error::Relayer(String::new());
    for attempt in 0..4 {
        match kora_rpc_call(cx, 
            kora_url,
            "signAndSendTransaction",
            json!({
                "transaction": b64,
                "signer_key": signer_pk,
                "respond_after": "confirmed",
            }),
        ) {
            Ok(res) => {
                return res["signature"]
                    .as_str()
                    .ok_or_else(|| Error::Relayer("kora response missing signature".into()))
                    .map(String::from);
            }
            Err(e) => {
                last_err = e;
                if attempt + 1 < 4 {
                    thread::sleep(Duration::from_millis(800));
                }
            }
        }
    }
    Err(last_err)
}

fn kora_register_paid_session(cx: &Ctx, 
    kora_url: &str,
    request_bytes: &[u8],
    seed_str: &str,
    payer_pk: Pubkey,
    proof_pk: Pubkey,
    vcheck_pk: Pubkey,
) -> Result<()> {
    let url = format!("{}/aspis/session", kora_url.trim_end_matches('/'));
    let payload = json!({
        "request_b64": STANDARD.encode(request_bytes),
        "seed": seed_str,
        "payer": payer_pk.to_string(),
        "proof_pk": proof_pk.to_string(),
        "vcheck_pk": vcheck_pk.to_string(),
    })
    .to_string()
    .into_bytes();
    let (st, resp) = curl_json(cx, &url, "POST", Some("application/json"), Some(&payload), 30)?;
    if st != 200 {
        let preview = String::from_utf8_lossy(&resp);
        return Err(err!("kora /aspis/session HTTP {st}: {preview}"));
    }
    Ok(())
}

fn cli_kora_submit_payment(cx: &Ctx, 
    rpc: &CliRpc,
    store_doc: &Value,
    body: &[u8],
    kora_url: &str,
    paid_gateway: bool,
) -> Result<(Option<u64>, Value, Option<DeferredCleanup>)> {
    use v2_browser_wallet::self_submit_v1::{
        build_unsigned_v1_tx, parse_relay_body, SelfSubmitPlan, STRICT_CU_LIMIT,
        VCHECK_ACCOUNT_BYTES,
    };
    let ps = kora_rpc_call(cx, kora_url, "getPayerSigner", json!({}))?;
    let signer_str = ps["signer_address"]
        .as_str()
        .ok_or("kora getPayerSigner missing signer_address")?
        .to_string();
    let payer_pk = Pubkey::from_str(&signer_str).map_err(|e| err!("bad kora signer: {e}"))?;
    let pool = Pubkey::from_str(store_doc["pool"].as_str().ok_or("pool")?).map_err(|e| Error::Protocol(e.to_string()))?;
    let mint = Pubkey::from_str(store_doc["mint"].as_str().ok_or("mint")?).map_err(|e| Error::Protocol(e.to_string()))?;
    let registry = Pubkey::from_str(store_doc["registry"].as_str().ok_or("registry")?).map_err(|e| Error::Protocol(e.to_string()))?;
    let verifier = Pubkey::from_str(store_doc["verifier"].as_str().ok_or("verifier")?).map_err(|e| Error::Protocol(e.to_string()))?;
    let upload = Pubkey::from_str(store_doc["upload"].as_str().ok_or("upload")?).map_err(|e| Error::Protocol(e.to_string()))?;

    let parsed = parse_relay_body(body)?;
    let mut seed_raw = [0u8; 16];
    getrandom::fill(&mut seed_raw).map_err(|_| "entropy failed")?;
    let seed_str = hex(&seed_raw);
    let plan0 = SelfSubmitPlan::build(
        &parsed, pool, mint, registry, verifier, upload, payer_pk, seed_str.clone(), false,
    )?;
    let blob_len = plan0.blob.len();
    let proof_pk0 = plan0.proof_pk;
    let vcheck_pk0 = plan0.vcheck_pk;
    let req_bytes0 = plan0.request_bytes;

    // Run registry check, rent minimums, initial blockhash, and paid-gateway session registration concurrently.
    let (use_reg_v1, proof_rent, vcheck_rent, bh1) = thread::scope(|s| {
        let r1 = rpc.clone_client();
        let h_reg = s.spawn(move || cli_detect_registry_v1(&r1, registry, pool, mint));
        let r2 = rpc.clone_client();
        let h_pr = s.spawn(move || {
            r2.call("getMinimumBalanceForRentExemption", json!([blob_len]))
                .and_then(|v| v.as_u64().ok_or_else(|| "proof rent".into()))
        });
        let r3 = rpc.clone_client();
        let h_vr = s.spawn(move || {
            r3.call("getMinimumBalanceForRentExemption", json!([VCHECK_ACCOUNT_BYTES]))
                .and_then(|v| v.as_u64().ok_or_else(|| "vcheck rent".into()))
        });
        let r4 = rpc.clone_client();
        let h_bh = s.spawn(move || cli_get_blockhash_32(&r4));
        let h_sess = if paid_gateway {
            let cx2 = cx.clone();
            let ku = kora_url.to_string();
            let ss = seed_str.clone();
            Some(s.spawn(move || {
                kora_register_paid_session(&cx2, &ku, &req_bytes0, &ss, payer_pk, proof_pk0, vcheck_pk0)
            }))
        } else {
            None
        };
        if let Some(hs) = h_sess {
            hs.join().map_err(|_| "kora session thread panicked")??;
        }
        Ok::<_, Error>((
            h_reg.join().map_err(|_| "kora prep thread panicked")?,
            h_pr.join().map_err(|_| "kora prep thread panicked")??,
            h_vr.join().map_err(|_| "kora prep thread panicked")??,
            h_bh.join().map_err(|_| "kora prep thread panicked")??,
        ))
    })?;
    let plan = if use_reg_v1 {
        SelfSubmitPlan::build(
            &parsed, pool, mint, registry, verifier, upload, payer_pk, seed_str, true,
        )?
    } else {
        plan0
    };

    let mut txs: Vec<Value> = Vec::new();
    let mut bh_active = bh1;
    let mut bh_at = Instant::now();
    // Stage 1: open staging accounts via Kora
    let open_wire = build_unsigned_v1_tx(&plan.open_ixs(proof_rent, vcheck_rent), payer_pk, bh_active, 200_000)?;
    let open_sig = kora_sign_and_send(cx, kora_url, &signer_str, &open_wire)?;
    txs.push(json!({"stage": "fund", "sig": open_sig, "state": "confirmed"}));

    let run_upload_and_settle = (|| -> Result<(Option<u64>, Value, [u8; 32])> {
        // Stage 2: parallel chunk signing + concurrent RPC `sendTransaction` +
        // single batched `getSignatureStatuses` poll + selective retry + byte-for-byte read-back.
        let n_chunks = plan.chunk_count();
        let mut done: Vec<Option<String>> = vec![None; n_chunks];
        let mut use_sign_only = true;
        let t_upload_start = Instant::now();
        for round in 0..4 {
            let pending: Vec<usize> = (0..n_chunks).filter(|&i| done[i].is_none()).collect();
            if pending.is_empty() {
                break;
            }
            let bh = if round == 0 && bh_at.elapsed() < Duration::from_secs(15) {
                bh_active
            } else {
                let fresh = cli_get_blockhash_32(rpc)?;
                bh_active = fresh;
                bh_at = Instant::now();
                fresh
            };
            let mut wires: Vec<(usize, Vec<u8>)> = Vec::with_capacity(pending.len());
            for &idx in &pending {
                wires.push((idx, build_unsigned_v1_tx(&[plan.chunk_ix(idx)?], payer_pk, bh, 200_000)?));
            }
            if use_sign_only {
                // Sign all pending chunks concurrently in one wave (up to 19 chunks).
                let signed_results: Vec<(usize, Result<String>)> = thread::scope(|s| {
                    let mut handles = Vec::with_capacity(wires.len());
                    for (idx, w) in &wires {
                        let ku = kora_url.to_string();
                        let sp = signer_str.clone();
                        let wb = w.clone();
                        let i = *idx;
                        let cx2 = cx.clone();
                        handles.push(s.spawn(move || (i, kora_sign_only(&cx2, &ku, &sp, &wb))));
                    }
                    let mut out = Vec::with_capacity(handles.len());
                    for h in handles {
                        out.push(h.join().map_err(|_| "kora sign worker panicked")?);
                    }
                    Ok::<_, Error>(out)
                })?;
                if signed_results.iter().all(|(_, r)| r.is_err()) {
                    // Server likely has `sign_transaction = false`; fall back to parallel signAndSendTransaction.
                    use_sign_only = false;
                } else {
                    // Send all signed chunks concurrently via pooled RPC threads.
                    let send_batch: Vec<(usize, String, Option<String>)> = signed_results
                        .into_iter()
                        .filter_map(|(idx, res)| res.ok().map(|b64| (idx, b64, None)))
                        .collect();
                    let sent_batch = parallel_send_chunks(rpc, send_batch);
                    let deadline = Instant::now() + Duration::from_secs(30);
                    let mut inflight = sent_batch;
                    while !inflight.is_empty() && Instant::now() < deadline {
                        let sigs: Vec<String> = inflight.iter().map(|(_, s)| s.clone()).collect();
                        if let Ok(st) = rpc.call(
                            "getSignatureStatuses",
                            json!([sigs, {"searchTransactionHistory": true}]),
                        ) {
                            let mut next = Vec::new();
                            for ((idx, sig), row) in inflight
                                .into_iter()
                                .zip(st["value"].as_array().cloned().unwrap_or_default())
                            {
                                if !row.is_null() && row["err"].is_null() {
                                    let cs = row["confirmationStatus"].as_str().unwrap_or("");
                                    if cs == "confirmed" || cs == "finalized" {
                                        done[idx] = Some(sig);
                                        continue;
                                    }
                                }
                                if row.is_null() || row["err"].is_null() {
                                    next.push((idx, sig));
                                }
                            }
                            inflight = next;
                        }
                        if !inflight.is_empty() {
                            thread::sleep(Duration::from_millis(100));
                        }
                    }
                }
            }
            if !use_sign_only {
                let pending2: Vec<(usize, Vec<u8>)> = wires
                    .into_iter()
                    .filter(|(idx, _)| done[*idx].is_none())
                    .collect();
                for chunk_group in pending2.chunks(6) {
                    let mut handles = Vec::new();
                    for (idx, w) in chunk_group {
                        let ku = kora_url.to_string();
                        let sp = signer_str.clone();
                        let wb = w.clone();
                        let i = *idx;
                        let cx2 = cx.clone();
                        handles.push(thread::spawn(move || (i, kora_sign_and_send(&cx2, &ku, &sp, &wb))));
                    }
                    for h in handles {
                        let (idx, res) = h.join().map_err(|_| "kora upload worker panicked")?;
                        if let Ok(sig) = res {
                            done[idx] = Some(sig);
                        }
                    }
                }
            }
            if round + 1 < 4 && done.iter().any(Option::is_none) {
                thread::sleep(Duration::from_millis(150));
            }
        }
        if done.iter().any(Option::is_none) {
            return Err("kora parallel upload incomplete".into());
        }
        let upload_ms = t_upload_start.elapsed().as_millis() as u64;
        for (idx, sig) in done.into_iter().enumerate() {
            if let Some(s) = sig {
                txs.push(json!({"stage": "upload", "sig": s, "state": "confirmed", "chunk": idx}));
            }
        }
        // Byte-for-byte read back of proof_pk before Stage 3
        if !verify_staged_proof_readback(rpc, plan.proof_pk, plan.upload, &plan.blob) {
            return Err("kora staged proof readback mismatch".into());
        }
        // Stage 3: atomic [ASC8, ASQ2] via Kora (reuse fresh confirmed blockhash if < 15 s old)
        let bh3 = if bh_at.elapsed() < Duration::from_secs(15) {
            bh_active
        } else {
            let fresh = cli_get_blockhash_32(rpc)?;
            bh_active = fresh;
            bh_at = Instant::now();
            fresh
        };
        let settle_wire = build_unsigned_v1_tx(&plan.settle_ixs(), payer_pk, bh3, STRICT_CU_LIMIT)?;
        let verify_sig = kora_sign_and_send(cx, kora_url, &signer_str, &settle_wire)?;
        let mut verify_cu = None;
        let mut verify_slot = None;
        for _ in 0..20 {
            if let Ok(tx) = rpc.call(
                "getTransaction",
                json!([verify_sig, {"encoding": "json", "commitment": "confirmed", "maxSupportedTransactionVersion": 1}]),
            ) {
                if !tx.is_null() {
                    verify_cu = tx["meta"]["computeUnitsConsumed"].as_u64();
                    verify_slot = tx["slot"].as_u64();
                    break;
                }
            }
            thread::sleep(Duration::from_millis(100));
        }
        txs.push(json!({
            "stage": "verify",
            "sig": verify_sig,
            "state": "confirmed",
            "cu": verify_cu,
            "slot": verify_slot,
        }));
        Ok((verify_cu, json!({
            "outcome": "settled",
            "fee_payer": signer_str,
            "proof_pk": plan.proof_pk.to_string(),
            "vcheck_pk": plan.vcheck_pk.to_string(),
            "kora_paid_gateway": paid_gateway,
            "kora_parallel_upload_ms": upload_ms,
            "kora_sign_only_uploads": use_sign_only,
            "txs": txs,
        }), bh3))
    })();

    let close_ixs = plan.close_ixs(true, true);
    match run_upload_and_settle {
        Ok((cu, st, bh_close)) => {
            // Defer Stage 4 close to a background task after settlement is reported so the
            // caller does not block on Kora rent reclamation (the operator sweeper also recovers
            // abandoned accounts if the process exits first).
            let cx_bg = cx.clone();
            let ku_bg = kora_url.to_string();
            let sp_bg = signer_str.clone();
            let rpc_bg = rpc.clone_client();
            let bg: Option<DeferredCleanup> = Some(Box::new(move || {
                for attempt in 0..3 {
                    let bh = if attempt == 0 {
                        Ok(bh_close)
                    } else {
                        cli_get_blockhash_32(&rpc_bg)
                    };
                    if let Ok(bh4) = bh {
                        if let Ok(cw) = build_unsigned_v1_tx(&close_ixs, payer_pk, bh4, 200_000) {
                            if kora_sign_and_send(&cx_bg, &ku_bg, &sp_bg, &cw).is_ok() {
                                break;
                            }
                        }
                    }
                    thread::sleep(Duration::from_millis(250));
                }
            }));
            Ok((cu, st, bg))
        }
        Err(e) => {
            for _ in 0..3 {
                if let Ok(bh4) = cli_get_blockhash_32(rpc) {
                    if let Ok(cw) = build_unsigned_v1_tx(&close_ixs, payer_pk, bh4, 200_000) {
                        if kora_sign_and_send(cx, kora_url, &signer_str, &cw).is_ok() {
                            break;
                        }
                    }
                }
                thread::sleep(Duration::from_millis(250));
            }
            Err(e)
        }
    }
}

pub(crate) fn cmd_spend(cx: &Ctx, o: &Opts, is_withdrawal: bool) -> Result<Value> {
    let t_cmd_start = Instant::now();
    if o.note_commitment.as_deref().is_some() || o.no_split {
        return cmd_spend_one(cx, o, is_withdrawal);
    }
    let rpc_url = cx.rpc_url()?;
    let amount: u32 = req(o.amount.as_deref(), "--amount")?.parse().map_err(|_| "bad amount")?;
    if amount == 0 || amount >= (1u32 << 30) {
        return Err("amount out of range".into());
    }
    let to_str = req(o.to.as_deref(), "--to")?.to_string();
    let secret = o.unlock()?;
    let planned: Option<Value> = {
        let _lock = cx.store.lock()?;
        let t_unlock = Instant::now();
        let id = WalletIdentity::load_encrypted(cx, &secret)?;
        id.require_spending()?;
        let mut store_doc = load_store(cx, &id)?;
        let unlock_ms = t_unlock.elapsed().as_millis() as u64;
        if store_doc["split_plan"].is_object() {
            return Err(Error::SplitUnfinished { remaining: split_remaining(&store_doc["split_plan"]) });
        }
        let mut rpc = CliRpc::new(cx, rpc_url);
        let t_setup = Instant::now();
        verify_genesis(&mut rpc, &store_doc)?;
        let asset_id = store_doc["asset_id"].as_u64().ok_or("asset_id")? as u32;
        let expect_fee: Option<u32> = o.expect_fee.as_deref()
            .map(|s| s.parse().map_err(|_| "bad expect-fee"))
            .transpose()?;
        let mode = resolve_cli_submission(cx, o, &store_doc, asset_id, is_withdrawal, expect_fee)?;
        let (relayer_url_owned, payout, fee) = match &mode {
            SubmissionMode::Relayer { url, payout, fee, .. } => (url.clone(), payout.clone(), *fee),
            SubmissionMode::Kora { payout, fee, .. } => (String::new(), payout.clone(), *fee),
            SubmissionMode::SelfSubmit { .. } => (String::new(), Pubkey::default().to_string(), 0),
        };
        let setup_ms = t_setup.elapsed().as_millis() as u64;
        let t_scan = Instant::now();
        let _ = cmd_scan_inner(cx, &id, &mut store_doc, &mut rpc)?;
        resolve_pending_spends(cx, &id, &mut store_doc)?;
        let scan_ms = t_scan.elapsed().as_millis() as u64;
        let notes = spendable_note_values(&store_doc, &id)?;
        let need = amount.checked_add(fee).ok_or("amount+fee overflow")?;
        if notes.iter().any(|(_, v)| *v >= need) {
            // Fast path: reuse lock, unlocked identity, scanned store, verified genesis, fees, and RPC directly.
            return cmd_spend_one_loaded(cx, 
                o,
                is_withdrawal,
                &id,
                &mut store_doc,
                &mut rpc,
                &relayer_url_owned,
                &mode,
                &payout,
                fee,
                t_cmd_start,
                unlock_ms,
                setup_ms,
                scan_ms,
            );
        } else {
            match plan_split(&notes, amount, fee, &mut random_below)? {
                None => {
                    return cmd_spend_one_loaded(cx, 
                        o,
                        is_withdrawal,
                        &id,
                        &mut store_doc,
                        &mut rpc,
                        &relayer_url_owned,
                        &mode,
                        &payout,
                        fee,
                        t_cmd_start,
                        unlock_ms,
                        setup_ms,
                        scan_ms,
                    );
                }
                Some(parts) => {
                    let mut idb = [0u8; 8];
                    getrandom::fill(&mut idb).map_err(|_| "entropy failed".to_string())?;
                    Some(json!({
                        "id": hex(&idb),
                        "kind": if is_withdrawal { "withdrawal" } else { "transfer" },
                        "to": to_str,
                        "amount": amount,
                        "fee": fee,
                        "parts": parts.iter().map(|p| json!({
                            "note_commitment": p.note_cm, "note_value": p.note_value,
                            "amount": p.amount, "state": "planned"})).collect::<Vec<_>>(),
                    }))
                }
            }
        }
    };
    let Some(plan) = planned else {
        return cmd_spend_one(cx, o, is_withdrawal);
    };
    // The whole plan is shown and approved before it is saved or any part is sent.
    approve_split(cx, o, &split_plan_view(&plan))?;
    split_store_update(cx, o, |d, _| {
        if d["split_plan"].is_object() {
            return Err("an earlier split payment is unfinished; run resume-split or abandon-split first".into());
        }
        d["split_plan"] = plan.clone();
        Ok(())
    })?;
    #[cfg(feature = "test-hooks")]
    cx.crash_at("after_split_plan_saved");
    run_split_parts(cx, o, is_withdrawal)
}

/// `split-status`: the journal of the unfinished split payment, if any (no network access).
pub(crate) fn cmd_split_status(cx: &Ctx, o: &Opts) -> Result<Value> {
    let view = split_store_update(cx, o, |d, _| {
        Ok(if d["split_plan"].is_object() { split_plan_view(&d["split_plan"]) } else { Value::Null })
    })?;
    Ok(json!({"split_plan": view}))
}

pub(crate) fn cmd_abandon_split(cx: &Ctx, o: &Opts) -> Result<Value> {
    let had = split_store_update(cx, o, |d, _| {
        let had = d["split_plan"].is_object();
        d["split_plan"] = Value::Null;
        Ok(had)
    })?;
    Ok(json!({"abandoned": had}))
}

/// `resume-split`: after a stop or a crash, scan, mark the parts whose input note is spent on
/// chain as settled, show the remaining parts for approval and send them.
pub(crate) fn cmd_resume_split(cx: &Ctx, o: &Opts) -> Result<Value> {
    let rpc_url = cx.rpc_url()?;
    let secret = o.unlock()?;
    let (kind, view) = {
        let _lock = cx.store.lock()?;
        let id = WalletIdentity::load_encrypted(cx, &secret)?;
        id.require_spending()?;
        let mut doc = load_store(cx, &id)?;
        if !doc["split_plan"].is_object() {
            return Err("no unfinished split payment".into());
        }
        let mut rpc = CliRpc::new(cx, rpc_url);
        verify_genesis(&mut rpc, &doc)?;
        let _ = cmd_scan_inner(cx, &id, &mut doc, &mut rpc)?;
        resolve_pending_spends(cx, &id, &mut doc)?;
        let spent: BTreeSet<String> = doc["spent_nullifiers"]
            .as_array()
            .cloned()
            .unwrap_or_default()
            .into_iter()
            .filter_map(|x| x.as_str().map(String::from))
            .collect();
        let nf_of: BTreeMap<String, String> = doc["recovered_notes"]
            .as_array()
            .cloned()
            .unwrap_or_default()
            .iter()
            .filter_map(|n| Some((n["commitment"].as_str()?.to_string(), n["nullifier"].as_str()?.to_string())))
            .collect();
        let n = doc["split_plan"]["parts"].as_array().map(|a| a.len()).unwrap_or(0);
        for i in 0..n {
            let cm = doc["split_plan"]["parts"][i]["note_commitment"].as_str().unwrap_or("").to_string();
            let st = doc["split_plan"]["parts"][i]["state"].as_str().unwrap_or("planned").to_string();
            if st != "settled" {
                match nf_of.get(&cm) {
                    Some(nf) if spent.contains(nf) => {
                        doc["split_plan"]["parts"][i]["state"] = json!("settled");
                    }
                    Some(_) => doc["split_plan"]["parts"][i]["state"] = json!("planned"),
                    None => return Err(err!("part {} input note is no longer in this wallet; abandon-split", i + 1)),
                }
            }
        }
        save_store(cx, &id, &doc)?;
        (doc["split_plan"]["kind"].as_str().unwrap_or("transfer").to_string(), split_plan_view(&doc["split_plan"]))
    };
    if view["remaining_amount"].as_u64() == Some(0) {
        split_store_update(cx, o, |d, _| {
            d["split_plan"] = Value::Null;
            Ok(())
        })?;
        return Ok(json!({"split_result": "complete"}));
    }
    approve_split(cx, o, &view)?;
    run_split_parts(cx, o, kind == "withdrawal")
}


pub(crate) fn cmd_spend_one(cx: &Ctx, o: &Opts, is_withdrawal: bool) -> Result<Value> {
    let t_cmd_start = Instant::now();
    let rpc_url = cx.rpc_url()?;
    let secret = o.unlock()?;
    let expect_fee: Option<u32> = o.expect_fee.as_deref()
        .map(|s| s.parse().map_err(|_| "bad expect-fee"))
        .transpose()?;

    let _lock = cx.store.lock()?;
    let t_unlock = Instant::now();
    let id = WalletIdentity::load_encrypted(cx, &secret)?;
    id.require_spending()?;
    let mut store_doc = load_store(cx, &id)?;
    let unlock_ms = t_unlock.elapsed().as_millis() as u64;

    let mut rpc = CliRpc::new(cx, rpc_url);
    let t_setup = Instant::now();
    verify_genesis(&mut rpc, &store_doc)?;
    let asset_id = store_doc["asset_id"].as_u64().ok_or("asset_id")? as u32;
    let mode = resolve_cli_submission(cx, o, &store_doc, asset_id, is_withdrawal, expect_fee)?;
    let (relayer_url_owned, payout, fee_amount) = match &mode {
        SubmissionMode::Relayer { url, payout, fee, .. } => (url.clone(), payout.clone(), *fee),
        SubmissionMode::Kora { payout, fee, .. } => (String::new(), payout.clone(), *fee),
        SubmissionMode::SelfSubmit { .. } => (String::new(), Pubkey::default().to_string(), 0),
    };
    let setup_ms = t_setup.elapsed().as_millis() as u64;

    let t_scan = Instant::now();
    let _ = cmd_scan_inner(cx, &id, &mut store_doc, &mut rpc)?;
    // A previous submission whose outcome is unknown blocks new payments until the scan
    // shows its input nullifier spent, or its output lane advanced past the submission.
    resolve_pending_spends(cx, &id, &mut store_doc)?;
    let scan_ms = t_scan.elapsed().as_millis() as u64;

    cmd_spend_one_loaded(cx, 
        o,
        is_withdrawal,
        &id,
        &mut store_doc,
        &mut rpc,
        &relayer_url_owned,
        &mode,
        &payout,
        fee_amount,
        t_cmd_start,
        unlock_ms,
        setup_ms,
        scan_ms,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn cmd_spend_one_loaded(cx: &Ctx, 
    o: &Opts,
    is_withdrawal: bool,
    id: &WalletIdentity,
    store_doc: &mut Value,
    rpc: &mut CliRpc,
    relayer_url: &str,
    mode: &SubmissionMode,
    payout: &str,
    fee_amount: u32,
    t_cmd_start: Instant,
    unlock_ms: u64,
    setup_ms: u64,
    scan_ms: u64,
) -> Result<Value> {
    let to_str = req(o.to.as_deref(), "--to")?;
    let amount: u32 = req(o.amount.as_deref(), "--amount")?.parse().map_err(|_| "bad amount")?;
    if amount == 0 || amount >= (1u32 << 30) {
        return Err("amount out of range".into());
    }

    // Reopen and validate the durable nonce log (replaying any complete intent) before proving.
    let nonce_store = Arc::new(Mutex::new(NonceLog::open(cx.store.clone())?));

    let asset_id = store_doc["asset_id"].as_u64().ok_or("asset_id")? as u32;
    let unit = store_doc["unit"].as_u64().ok_or("unit")?;
    let pool = Pubkey::from_str(store_doc["pool"].as_str().ok_or("pool")?).map_err(|e| Error::Protocol(e.to_string()))?;
    let mint = Pubkey::from_str(store_doc["mint"].as_str().ok_or("mint")?).map_err(|e| Error::Protocol(e.to_string()))?;

    let need = amount.checked_add(fee_amount).ok_or("amount+fee overflow")?;
    let input_note = pick_spendable_note(store_doc, id, need, o.note_commitment.as_deref())?;

    let t_cp = Instant::now();
    let (lane, pair) = note_position(&store_doc["events"], asset_id, &input_note["commitment"])?;
    let (checkpoint_seq, cp_slot, ckpt_lane_seqs) =
        maybe_checkpoint(cx, store_doc, rpc, o, Coverage::Note { lane, pair })?;
    let anchor_events = anchor_events_at(&store_doc["events"], &ckpt_lane_seqs)?;
    let checkpoint_ms = t_cp.elapsed().as_millis() as u64;
    let input_val = input_note["value"].as_u64().ok_or("input value")? as u32;
    let input_cm_hex = input_note["commitment"].as_str().ok_or("input cm")?.to_string();
    let input_salt_d = dg24(&input_note["salt"])?;
    let nk_d = dg24(&input_note["key"])?;
    let auth_secret_d = id.auth_secret()?;
    let ak_d = id.auth_key()?;
    let chg_nk = id.change_nk(&nk_d, &input_salt_d)?;
    let chg_owner_default = hex(&encode_digest24_canonical(
        &aspis_statement::poseidon24::split_owner(&ak_d, &chg_nk),
    ));
    let change_val = input_val.checked_sub(need).ok_or("insufficient balance")?;

    // Expiry: the pool accepts the payment while its clock slot is <= expiry_slot. Default window 900 slots.
    cx.emit(crate::events::Event::Payment { stage: crate::events::Stage::Preparing });
    let t_prep = Instant::now();
    let expiry_window: u64 = o.expiry_window.as_deref()
        .map(|w| w.parse().map_err(|_| "bad expiry-window"))
        .transpose()?
        .unwrap_or(900);
    let now_slot = if cp_slot > 0 {
        cp_slot
    } else {
        rpc.call("getSlot", json!([{"commitment": "confirmed"}]))?
            .as_u64()
            .ok_or("getSlot")?
    };
    let expiry_slot = now_slot.saturating_add(expiry_window).min(u64::from(u32::MAX));
    let mut cfg = deployment_from_store(store_doc)?;
    cfg["expiry_slot"] = json!(expiry_slot);
    cfg["checkpoint"] = json!(checkpoint_seq);
    cfg["events"] = store_doc["events"].clone();
    cfg["anchor_events"] = Value::Array(anchor_events);
    cfg["fee"] = json!({"amount": fee_amount, "payout": payout});
    cfg["view_public"] = json!(id.view_public_hex);
    cfg["change_key"] = json!(id.change_key_hex);
    cfg["xwing_public"] = json!(id.xwing_public_hex);
    cfg["xwing_seed"] = json!(id.xwing_seed_hex);
    let mut in_with_auth = input_note.clone();
    in_with_auth["auth_secret"] = json!(hex(&encode_digest24_canonical(&auth_secret_d)));
    cfg["input"] = in_with_auth;
    if let Some(tk) = id.tag_key() {
        cfg["spent_tag_key"] = json!(hex(&tk));
    }

    if is_withdrawal {
        let dest = Pubkey::from_str(to_str).map_err(|_| "invalid destination pubkey".to_string())?;
        let master = aspis_pool::pool_v1_pair_forest_master_address(&pool, &mint).0;
        let vault = if mint == NATIVE_SOL_ASSET_MINT {
            aspis_pool::pool_v1_native_vault_address(&pool, &master).0
        } else {
            aspis_pool::pool_v1_vault_token_account_address(&pool, &master).0
        };
        if dest == vault {
            return Err("cannot withdraw to pool vault".into());
        }
        if fee_amount > 0 && dest.to_string() == payout {
            return Err("cannot withdraw to relayer fee payout address".into());
        }
        let facts_url: &str = match mode {
            SubmissionMode::Relayer { url, .. } => url.as_str(),
            SubmissionMode::Kora { url, paid_gateway: true, .. } => url.as_str(),
            _ => "",
        };
        let allow_rpc_dest = facts_url.is_empty() || o.allow_rpc_destination;
        let facts = if facts_url.is_empty() {
            facts_via_rpc(rpc, &dest)?
        } else {
            destination_facts(facts_url, rpc, &dest, allow_rpc_dest)?
        };
        let before: u64 = if mint == NATIVE_SOL_ASSET_MINT {
            if !facts["exists"].as_bool().unwrap_or(false) {
                let rent = facts["rent_exempt_min_0"].as_u64().ok_or("rent minimum")?;
                if u64::from(amount) * unit < rent {
                    return Err("empty destination requires rent-exempt minimum".into());
                }
                0
            } else {
                if facts["owner"].as_str() != Some("11111111111111111111111111111111")
                    || facts["executable"].as_bool() == Some(true)
                    || facts["data_len"].as_u64() != Some(0)
                {
                    return Err("destination must be a plain SOL account".into());
                }
                facts["lamports"].as_u64().unwrap_or(0)
            }
        } else {
            if !facts["exists"].as_bool().unwrap_or(false)
                || facts["owner"].as_str() != Some(&LEGACY_SPL_TOKEN_PROGRAM_ID.to_string())
            {
                return Err("SPL destination must be an initialized token account".into());
            }
            if facts["data_len"].as_u64() != Some(165)
                || facts["token"]["mint"].as_str() != Some(&mint.to_string())
            {
                return Err("SPL destination mint mismatch".into());
            }
            facts["token"]["amount"].as_u64().ok_or("token amount")?
        };
        let (chg_salt_hex, chg_owner_hex) = match load_pending_change(store_doc, id, &input_cm_hex)? {
            Some((v, s, a)) if v == change_val && a == asset_id => (s, chg_owner_default.clone()),
            _ => {
                let chg =
                    construct_withdrawal_change_split_24(&nk_d, &input_salt_d, &ak_d, &chg_nk, change_val, asset_id)
                        .map_err(|e| err!("{e:?}"))?;
                let op = chg.opening();
                let s_hex = hex(op.salt_bytes());
                save_pending_change(store_doc, id, &input_cm_hex, change_val, &s_hex, asset_id)?;
                save_store(cx, id, store_doc)?;
                (s_hex, hex(op.owner_key_bytes()))
            }
        };
        cfg["withdrawal"] = json!(true);
        cfg["amount"] = json!(amount);
        cfg["destination"] = json!(dest.to_string());
        cfg["destination_owner"] = json!(dest.to_string());
        cfg["balance_before"] = json!(before);
        cfg["unit"] = json!(unit);
        cfg["recipient"] = input_note.clone();
        cfg["change"] = json!({"owner": chg_owner_hex, "value": change_val, "asset": asset_id, "salt": chg_salt_hex});
    } else {
        let pq = PqAddressV2::decode(to_str).map_err(|e| err!("invalid aspis1 address: {e:?}"))?;
        let rcp_owner_d =
            decode_digest24_canonical(pq.owner_key()).map_err(|_| "bad recipient owner")?;
        let (rcp, chg) = construct_transfer_outputs_split_24(
            &nk_d,
            &input_salt_d,
            &rcp_owner_d,
            amount,
            &ak_d,
            &chg_nk,
            change_val,
            asset_id,
        )
        .map_err(|e| err!("{e:?}"))?;
        let chg_op = chg.opening();
        cfg["recipient"] = json!({
            "owner": hex(rcp.owner_key_bytes()),
            "value": rcp.value(),
            "asset": rcp.asset_id(),
            "salt": hex(rcp.salt_bytes()),
        });
        cfg["change"] = json!({
            "owner": hex(chg_op.owner_key_bytes()),
            "value": chg_op.value(),
            "asset": chg_op.asset_id(),
            "salt": hex(chg_op.salt_bytes()),
        });
        cfg["recipient_xwing"] = json!(hex(pq.xwing_public_key().as_bytes()));
        cfg["recipient_address"] = json!(pq.encode());
    }

    let prepared = prepare_24(&cfg, rpc)?;
    let prep_ms = t_prep.elapsed().as_millis() as u64;
    let prepare_handle = if !relayer_url.is_empty() {
        let prepare_url = relayer_url.to_string();
        let cx2 = cx.clone();
        Some(thread::spawn(move || relayer_prepare(&cx2, &prepare_url)))
    } else {
        None
    };

    let reserve_err: Arc<Mutex<Option<String>>> = Arc::new(Mutex::new(None));
    let ns_cb = Arc::clone(&nonce_store);
    let err_cb = Arc::clone(&reserve_err);

    let t_prove = Instant::now();
    cx.emit(crate::events::Event::Payment { stage: crate::events::Stage::Proving });
    let prove_res = prove_f5w24_with_nonce_store(
        &prepared.statement,
        &prepared.trace,
        Variant::S2,
        move |stmt_hash, seed| {
            let mut guard = match ns_cb.lock() {
                Ok(g) => g,
                Err(_) => {
                    if let Ok(mut e) = err_cb.lock() {
                        *e = Some("nonce store mutex poisoned".into());
                    }
                    return false;
                }
            };
            match guard.reserve(stmt_hash, seed) {
                Ok(ok) => ok,
                Err(msg) => {
                    if let Ok(mut e) = err_cb.lock() {
                        *e = Some(msg.to_string());
                    }
                    false
                }
            }
        },
        None,
    );
    if let Some(msg) = reserve_err.lock().ok().and_then(|mut g| g.take()) {
        return Err(Error::Store(format!("nonce store error: {msg}")));
    }
    let (proof, _ranks, attempt) = prove_res.map_err(|e| Error::Proving(format!("prover error: {e:?}")))?;
    let prove_s = t_prove.elapsed().as_secs_f64();

    #[cfg(feature = "test-hooks")]
    cx.crash_at("after_reserve_before_submit");

    if proof.len() != PROOF_BYTES {
        return Err("unexpected proof length".into());
    }
    f5w24_one_tx::verify_unobserved(&prepared.statement, &proof, LegacyHashFn(HOST_HASH))
        .map_err(|e| Error::Proving(format!("local verify failed: {e:?}")))?;
    cx.emit(crate::events::Event::Payment { stage: crate::events::Stage::Proved });

    let afterstate_bytes = prepared.statement.transition.candidate_afterstate.encode();
    let body = frame_relay_body(
        &prepared.request,
        &afterstate_bytes,
        &proof,
        &prepared.bump_hints,
        &prepared.carrier,
    )?;
    let input_nf_hex = input_note["nullifier"].as_str().ok_or("input nullifier")?.to_string();
    record_pending_spend(cx, id, store_doc, &input_nf_hex, &input_cm_hex)?;
    let session_id = prepare_handle.and_then(|h| h.join().ok().flatten());
    let t_relay = Instant::now();
    cx.emit(crate::events::Event::Payment { stage: crate::events::Stage::Uploading });
    let (verify_cu, status_val, bg_cleanup) = match mode {
        SubmissionMode::SelfSubmit { payer, .. } => {
            match cli_self_submit_payment(cx, id, rpc, store_doc, &body, payer.as_ref()) {
                Ok(v) => v,
                Err(e) => return Err(Error::OutcomeUnknown(format!("self-submit failed: {e}"))),
            }
        }
        SubmissionMode::Kora { url, paid_gateway, .. } => {
            match cli_kora_submit_payment(cx, rpc, store_doc, &body, url, *paid_gateway) {
                Ok(v) => v,
                Err(e) => return Err(Error::OutcomeUnknown(format!("kora-submit failed: {e}"))),
            }
        }
        SubmissionMode::Relayer { url, .. } => {
            match relayer_submit_and_poll(cx, url, &body, session_id.as_deref()) {
                Ok((cu, st)) => (cu, st, None),
                Err(e) => {
                    let m = e.to_string();
                    if m.starts_with("relayer conflict (409)") || m.starts_with("relayer rate limited (429)") {
                        clear_pending_spend(cx, id, store_doc, &input_nf_hex)?;
                        return Err(Error::Relayer(m));
                    }
                    return Err(Error::OutcomeUnknown(format!("outcome unknown: {m}; new payments stay blocked until a scan shows this payment spent or its lane advanced")));
                }
            }
        }
    };
    let relay_ms = t_relay.elapsed().as_millis() as u64;
    cx.emit(crate::events::Event::Payment { stage: crate::events::Stage::Settling });

    // Verify settlement on chain at confirmed commitment (bounded retry for load-balanced RPC lag
    // or finalized lag on withdrawal /account-facts). Always clear pre-settlement lane cache first.
    let t_vset = Instant::now();
    rpc.cached_accounts.clear();
    rpc.confirmed_reads = true;
    let allow_rpc_dest = o.allow_rpc_destination;
    let max_vset_wait = if is_withdrawal { Duration::from_secs(20) } else { Duration::from_secs(6) };
    let vset_deadline = Instant::now() + max_vset_wait;
    let settle_facts_url: &str = match mode {
        SubmissionMode::Relayer { url, .. } => url.as_str(),
        SubmissionMode::Kora { url, paid_gateway: true, .. } => url.as_str(),
        _ => "",
    };
    let mut settle_cfg = cfg.clone();
    let is_dest_pays_native = matches!(mode, SubmissionMode::SelfSubmit { destination_pays: true, .. })
        && store_doc["mint"].as_str() == Some(&NATIVE_SOL_ASSET_MINT.to_string());
    let mut known_dest_cost: Option<u64> = None;
    if matches!(mode, SubmissionMode::SelfSubmit { destination_pays: true, .. }) {
        settle_cfg["destination_pays_fee"] = json!(true);
        if is_dest_pays_native {
            let dest = settle_cfg["destination"].as_str().unwrap_or("").to_string();
            known_dest_cost = destination_spent_in_txs(rpc, &dest, &status_val["txs"]);
            if let Some(cost) = known_dest_cost {
                settle_cfg["destination_pays_exact_cost"] = json!(cost);
            }
        }
    }
    let settlement = loop {
        let res = if settle_facts_url.is_empty() {
            verify_settlement_24(&settle_cfg, &prepared.request, rpc)
        } else {
            verify_settlement_24(
                &settle_cfg,
                &prepared.request,
                &mut DestinationViaRelayer {
                    inner: rpc,
                    relayer_url: settle_facts_url.to_string(),
                    allow_rpc: allow_rpc_dest,
                },
            )
        };
        match res {
            Ok(s) => break s,
            Err(e) => {
                let lag = e.contains("nullifier marker missing")
                    || e.contains("output lane root or index mismatch")
                    || e.contains("destination balance delta mismatch");
                if lag && Instant::now() < vset_deadline {
                    thread::sleep(Duration::from_millis(100));
                    continue;
                }
                rpc.confirmed_reads = false;
                return Err(Error::OutcomeUnknown(format!("outcome unknown: settlement check failed: {e}")));
            }
        }
    };
    // Destination-pays native-SOL withdrawals: enforce exact measured cost
    // (fund_debit - sweep_credit; when sweep is deferred to background, sweep_credit = 0).
    if is_dest_pays_native {
        let dest = settle_cfg["destination"].as_str().unwrap_or("").to_string();
        let before = settle_cfg["balance_before"].as_u64().unwrap_or(0);
        let credited = u64::from(amount) * unit;
        let known_cost = known_dest_cost.or_else(|| destination_spent_in_txs(rpc, &dest, &status_val["txs"]));
        let after = rpc.destination_native_balance(Pubkey::from_str(&dest).map_err(|e| Error::Protocol(e.to_string()))?)?;
        if !dest_pays_delta_ok(before, after, credited, known_cost) {
            rpc.confirmed_reads = false;
            return Err(Error::OutcomeUnknown(format!(
                "outcome unknown: settlement check failed: destination balance delta mismatch: before={before} after={after} credited={credited} destination_fees={known_cost:?}"
            )));
        }
    }
    rpc.confirmed_reads = false;
    let vset_ms = t_vset.elapsed().as_millis() as u64;

    clear_pending_spend(cx, id, store_doc, &input_nf_hex)?;

    // Local sent record (payee text and amount), keyed by the spent note. A restored wallet
    // rebuilds it from the chain and a candidate list; this copy only names payees it cannot test.
    store_doc["sent_log"][input_cm_hex.as_str()] = json!({"to": to_str, "amount": amount, "fee": fee_amount});
    if is_withdrawal {
        clear_pending_change(store_doc, &input_cm_hex);
    }

    let t_post = Instant::now();
    let verify_tx = status_val["txs"]
        .as_array()
        .and_then(|arr| arr.iter().find(|t| t["stage"].as_str() == Some("verify")));
    let verify_sig = verify_tx.and_then(|t| t["sig"].as_str());
    let verify_slot = verify_tx.and_then(|t| t["slot"].as_u64());
    let applied_locally = if let (Some(vsig), Some(vslot)) = (verify_sig, verify_slot) {
        apply_settled_spend_locally(
            cx,
            id,
            store_doc,
            &prepared.request,
            &prepared.bump_hints,
            &prepared.carrier,
            is_withdrawal,
            &input_nf_hex,
            &cfg,
            vsig,
            vslot,
        )?
    } else {
        false
    };
    if !applied_locally {
        let _ = cmd_scan_inner(cx, id, store_doc, rpc)?;
    }
    let post_ms = t_post.elapsed().as_millis() as u64;

    let nonce_count = nonce_store
        .lock()
        .map(|g| g.record_count())
        .unwrap_or(0);

    cx.emit(crate::events::Event::Payment { stage: crate::events::Stage::Settled });
    if let Some(cleanup) = bg_cleanup {
        let _ = thread::Builder::new().name("aspis-bg-cleanup".into()).spawn(cleanup);
    }
    if o.profile {
        note!(cx, 
            "{}",
            json!({
                "cli_profile": {
                    "kind": if is_withdrawal { "withdrawal" } else { "transfer" },
                    "unlock_ms": unlock_ms,
                    "setup_ms": setup_ms,
                    "scan_ms": scan_ms,
                    "checkpoint_ms": checkpoint_ms,
                    "prep_ms": prep_ms,
                    "prove_ms": (prove_s * 1000.0).round() as u64,
                    "relay_ms": relay_ms,
                    "vset_ms": vset_ms,
                    "post_ms": post_ms,
                    "local_update": applied_locally,
                    "overlapped_prepare": session_id.is_some(),
                    "total_ms": t_cmd_start.elapsed().as_millis() as u64,
                }
            })
        );
    }

    Ok(json!({
            "kind": if is_withdrawal { "withdrawal" } else { "transfer" },
            "fee": fee_amount,
            "proof_bytes": proof.len(),
            "proof_seconds": (prove_s * 1000.0).round() / 1000.0,
            "attempt": attempt,
            "verify_cu": verify_cu,
            "verify_sig": verify_sig,
            "self_submitted": matches!(mode, SubmissionMode::SelfSubmit { .. }),
            "fallback_to_self_submit": matches!(mode, SubmissionMode::SelfSubmit { fallback: true, .. }),
            "destination_pays": matches!(mode, SubmissionMode::SelfSubmit { destination_pays: true, .. }),
            "withdrawal_linkage_warning": matches!(mode, SubmissionMode::SelfSubmit { linkage_warning: true, .. }),
            "kora_submitted": matches!(mode, SubmissionMode::Kora { .. }),
            "kora_url": match mode { SubmissionMode::Kora { url, .. } => json!(url), _ => Value::Null },
            "kora_paid_gateway": status_val["kora_paid_gateway"],
            "kora_parallel_upload_ms": status_val["kora_parallel_upload_ms"],
            "kora_sign_only_uploads": status_val["kora_sign_only_uploads"],
            "relayer_used": match mode { SubmissionMode::Relayer { url, .. } | SubmissionMode::Kora { url, .. } => json!(url), _ => Value::Null },
            "relayers_tried": match mode { SubmissionMode::Relayer { tried, .. } | SubmissionMode::SelfSubmit { tried, .. } | SubmissionMode::Kora { tried, .. } => json!(tried), },
            "privacy_notice": status_val["privacy_notice"],
            "fee_payer": status_val["fee_payer"],
            "funding_payer": status_val["funding_payer"],
            "session_fund_sig": status_val["session_fund_sig"],
            "session_sweep_sig": status_val["session_sweep_sig"],
            "close_sig": status_val["close_sig"],
            "txs": status_val["txs"],
            "nonce_records": nonce_count,
            "settlement": settlement,
        }))
}

#[cfg(feature = "test-hooks")]
pub(crate) fn cmd_test_try_reserve(cx: &Ctx, o: &Opts) -> Result<Value> {
    let raw = o.pair.clone().ok_or("missing --pair-file")?;
    if raw.len() != 64 {
        return Err("pair file must be 64 raw bytes (stmt_hash || seed)".into());
    }
    let stmt_hash: [u8; 32] = raw[0..32].try_into().unwrap();
    let seed: [u8; 32] = raw[32..64].try_into().unwrap();
    let _lock = cx.store.lock()?;
    let mut ns = NonceLog::open(cx.store.clone())?;
    let reserved = ns.reserve(&stmt_hash, &seed)?;
    Ok(json!({
            "reserved": reserved,
            "record_count": ns.record_count(),
            "recovered_intent": ns.recovered_intent(),
        }))
}

#[cfg(feature = "test-hooks")]
pub(crate) fn cmd_test_crash_intent(cx: &Ctx, _o: &Opts) -> Result<Value> {
    let mut stmt_hash = [0u8; 32];
    let mut seed = [0u8; 32];
    getrandom::fill(&mut stmt_hash).map_err(|_| "entropy")?;
    getrandom::fill(&mut seed).map_err(|_| "entropy")?;
    let _lock = cx.store.lock()?;
    let mut ns = NonceLog::open(cx.store.clone())?;
    ns.write_intent_only(&stmt_hash, &seed)?;
    cx.crash_at("after_intent_before_log");
    Ok(Value::Null)
}

/// Export the full viewing key: incoming viewing key plus the spend-visibility key.
pub(crate) fn cmd_export_fvk(cx: &Ctx, o: &Opts) -> Result<Value> {
    let secret = o.unlock()?;
    let n: u32 = o.owners.as_deref()
        .map(|s| s.parse().map_err(|_| "bad --owners"))
        .transpose()?
        .unwrap_or(IVK_DEFAULT_OWNERS);
    let _lock = cx.store.lock()?;
    let id = WalletIdentity::load_encrypted(cx, &secret)?;
    let fvk = Zeroizing::new(id.export_fvk(n)?);
    Ok(json!({"fvk": &*fvk, "owners": n, "issue_addresses": IVK_DEFAULT_ISSUE}))
}

/// Hand out the next fresh receiving address from the issue range. Works from a watch-only
/// wallet: the address data comes from the viewing key, and the spending wallet finds the
/// payments within its gap window.
pub(crate) fn cmd_issue_address(cx: &Ctx, o: &Opts) -> Result<Value> {
    let secret = o.unlock()?;
    let _lock = cx.store.lock()?;
    let id = WalletIdentity::load_encrypted(cx, &secret)?;
    let mut store_doc = load_store(cx, &id)?;
    let k = store_doc["next_issue"].as_u64().unwrap_or(0) as u32;
    let a = match &id.keys {
        Keys::SplitWatch(v) => v
            .address_issue(k)
            .map_err(|_| err!("issue range exhausted after {k} addresses; export a fresh viewing key from the spending wallet"))?,
        Keys::Watch(v) => v
            .issue_address(k as usize)
            .map_err(|_| err!("issue range exhausted after {k} addresses; export a fresh viewing key from the spending wallet"))?,
        _ => return Err("issue-address is for watch-only wallets; a spending wallet uses new-address".into()),
    };
    store_doc["next_issue"] = json!(k + 1);
    save_store(cx, &id, &store_doc)?;
    Ok(json!({"issue_index": k, "owner": hex(a.owner_key()), "address": a.encode(), "fingerprint": a.fingerprint_grouped()}))
}

fn candidate_payees(id: &WalletIdentity, store: &Value, o: &Opts) -> Result<Vec<Candidate>> {
    let mut out: Vec<Candidate> = Vec::new();
    let table = spend_table(id, store);
    for (i, o) in table.owners.iter().enumerate() {
        out.push(Candidate { label: format!("own address {i}"), owner: *o });
    }
    for (i, o) in table.issue.iter().enumerate() {
        out.push(Candidate { label: format!("own issued address {i}"), owner: *o });
    }
    let mut add = |text: &str, label: Option<&str>| -> Result<()> {
        let a = PqAddressV2::decode(text).map_err(|e| err!("bad payee address: {e:?}"))?;
        out.push(Candidate { label: label.unwrap_or(text).to_string(), owner: *a.owner_key() });
        Ok(())
    };
    if let Some(sent) = store["sent_log"].as_object() {
        for rec in sent.values() {
            if let Some(t) = rec["to"].as_str() {
                let _ = add(t, None);
            }
        }
    }
    if let Some(txt) = o.payee_list.as_deref() {
        for line in txt.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#')) {
            match line.split_once(char::is_whitespace) {
                Some((a, label)) => add(a.trim(), Some(label.trim()))?,
                None => add(line, None)?,
            }
        }
    }
    Ok(out)
}

fn load_history_inputs(_cx: &Ctx, 
    id: &WalletIdentity,
    store: &Value,
    o: &Opts,
) -> Result<(Vec<SpendEvent>, Vec<Value>, Vec<Value>)> {
    let tk = id.tag_key();
    let events: Vec<SpendEvent> = store["spend_events"]
        .as_array()
        .map(|a| a.iter().filter_map(|v| SpendEvent::from_json(v).ok()).collect())
        .unwrap_or_default();
    let notes: Vec<Value> = store["recovered_notes"].as_array().cloned().unwrap_or_default();
    let table = spend_table(id, store);
    let cands = candidate_payees(id, store, o)?;
    let local: BTreeMap<String, String> = store["sent_log"]
        .as_object()
        .map(|m| {
            m.iter()
                .filter_map(|(k, v)| v["to"].as_str().map(|t| (k.clone(), t.to_string())))
                .collect()
        })
        .unwrap_or_default();
    let nk_of = |n: &Value| id.nk_for_note(n, &table).ok();
    let out = match tk {
        Some(tk) => outgoing_history(&events, &notes, &tk, &nk_of, &cands, &local),
        // Split-key wallets (and restored wallets) have no spend tags: link each spend event to
        // the wallet's own note by nullifier, which the scan records for every held note.
        None if !id.is_watch_only() || id.is_split_fvk_watch() => {
            crate::history::outgoing_by_nullifier(&events, &notes, &nk_of, &cands, &local)
        }
        None => return Err("this account has no spend-visibility key (pre key-tree account)".into()),
    };
    Ok((events, notes, out))
}

/// Sent and received history rebuilt from the scanned chain data and the keys.
pub(crate) fn cmd_history(cx: &Ctx, o: &Opts) -> Result<Value> {
    let secret = o.unlock()?;
    let _lock = cx.store.lock()?;
    let id = WalletIdentity::load_encrypted(cx, &secret)?;
    let store_doc = load_store(cx, &id)?;
    let (_events, notes, outgoing) = load_history_inputs(cx, &id, &store_doc, o)?;
    let mut incoming: Vec<Value> = notes
        .iter()
        .filter(|n| n["key_ref"].as_str() != Some("chg"))
        .map(|n| json!({"slot": n["slot"], "value": n["value"], "asset": n["asset"], "commitment": n["commitment"], "to": n["key_ref"]}))
        .collect();
    incoming.sort_by_key(|n| n["slot"].as_u64().unwrap_or(0));
    Ok(json!({"incoming": incoming, "outgoing": outgoing}))
}

fn store_master(store: &Value) -> Result<(String, String, String)> {
    let pool = Pubkey::from_str(store["pool"].as_str().ok_or("pool")?).map_err(|e| Error::Protocol(e.to_string()))?;
    let mint = Pubkey::from_str(store["mint"].as_str().ok_or("mint")?).map_err(|e| Error::Protocol(e.to_string()))?;
    let master = aspis_pool::pool_v1_pair_forest_master_address(&pool, &mint).0;
    Ok((pool.to_string(), master.to_string(), store["domain"].as_str().ok_or("domain")?.to_string()))
}

/// `disclose --signature SIG` (a payment this wallet sent) or `--note-commitment CM` (a note it
/// holds): writes a package that proves one note's payee and amount against the chain.
pub(crate) fn cmd_disclose(cx: &Ctx, o: &Opts) -> Result<Value> {
    let secret = o.unlock()?;
    let _lock = cx.store.lock()?;
    let id = WalletIdentity::load_encrypted(cx, &secret)?;
    let store_doc = load_store(cx, &id)?;
    let (pool, master, domain) = store_master(&store_doc)?;
    let pkg = if let Some(sig) = o.signature.as_deref() {
        id.require_spending()?;
        let (events, _notes, outgoing) = load_history_inputs(cx, &id, &store_doc, o)?;
        let rec = outgoing
            .iter()
            .find(|r| r["signature"].as_str() == Some(sig))
            .ok_or("no payment of this wallet with that signature")?;
        let slot = rec["slot"].as_u64().unwrap_or(0);
        if rec["kind"].as_str() == Some("withdrawal") {
            json!({
                "format": v2_browser_wallet::history_v2::DISCLOSURE_FORMAT,
                "pool_program": pool, "pool_account": master, "domain": domain,
                "signature": sig, "slot": slot, "role": "withdrawal",
            })
        } else {
            let owner_hex = rec["payee_owner"].as_str().ok_or(
                "the payee of this payment is not known: add the payee address with --payee-file",
            )?;
            let _ = &events;
            let op = NoteOpening24::new(
                unhex_fixed(owner_hex)?,
                rec["amount"].as_u64().ok_or("amount")? as u32,
                rec["asset"].as_u64().ok_or("asset")? as u32,
                unhex_fixed(rec["recipient_salt"].as_str().ok_or("recipient salt")?)?,
            )
            .map_err(|e| err!("{e:?}"))?;
            disclosure_package(&pool, &master, &domain, sig, slot, "recipient", &op, o.payee_address.as_deref())
        }
    } else if let Some(cm) = o.note_commitment.as_deref() {
        let n = store_doc["recovered_notes"]
            .as_array()
            .into_iter()
            .flatten()
            .find(|n| n["commitment"].as_str() == Some(cm))
            .ok_or("no such note")?;
        let op = NoteOpening24::new(
            unhex_fixed(n["owner"].as_str().ok_or("owner")?)?,
            n["value"].as_u64().ok_or("value")? as u32,
            n["asset"].as_u64().ok_or("asset")? as u32,
            unhex_fixed(n["salt"].as_str().ok_or("salt")?)?,
        )
        .map_err(|e| err!("{e:?}"))?;
        let sig = o.note_signature.as_deref().ok_or("--note-signature (the transaction that created the note) is required")?;
        disclosure_package(&pool, &master, &domain, sig, n["slot"].as_u64().unwrap_or(0), "note", &op, None)
    } else {
        return Err("give --signature SIG (a payment sent) or --note-commitment CM --note-signature SIG".into());
    };
    Ok(pkg)
}

/// `verify-disclosure --package FILE (--rpc URL | --tx-file FILE) [--pool PROGRAM]`.
pub(crate) fn cmd_verify_disclosure(cx: &Ctx, o: &Opts) -> Result<Value> {
    let pkg: Value = serde_json::from_str(req(o.package.as_deref(), "--package")?)
        .map_err(|e| Error::InvalidInput(format!("package: {e}")))?;
    let tx: Value = if let Some(t) = &o.tx_json {
        t.clone()
    } else {
        let rpc = CliRpc::new(cx, cx.rpc_url()?);
        rpc.call(
            "getTransaction",
            json!([pkg["signature"], {"encoding": "json", "commitment": "finalized", "maxSupportedTransactionVersion": 1}]),
        )?
    };
    let v = verify_disclosure(&pkg, &tx, o.pool.as_deref())?;
    let mut out = json!({
        "verified": true,
        "kind": v.kind,
        "signature": v.signature,
        "slot": v.slot,
        "value": v.value,
        "asset": v.asset,
        "owner": v.owner.map(|o| hex(&o)),
        "pool_program": pkg["pool_program"],
        "pool_account": pkg["pool_account"],
    });
    if let (Some(a), Some(owner)) = (pkg["payee_address"].as_str(), v.owner) {
        let ok = PqAddressV2::decode(a).map(|p| *p.owner_key() == owner).unwrap_or(false);
        out["payee_address_matches_owner"] = json!(ok);
    }
    Ok(out)
}

/// Largest destination-pays shortfall accepted when the destination's own fees are not known
/// (the shared settlement check's bound).
pub(crate) const DEST_PAYS_FEE_BOUND: u64 = 5_000_000;

/// Destination-pays native-SOL withdrawal balance check. With the destination's own spending
/// known (`known_cost`), the balance must match exactly; otherwise it may fall short of the
/// credit by at most [`DEST_PAYS_FEE_BOUND`] and must never exceed it.
pub(crate) fn dest_pays_delta_ok(before: u64, after: u64, credited: u64, known_cost: Option<u64>) -> bool {
    let Some(expected) = before.checked_add(credited) else { return false };
    match known_cost {
        Some(cost) => expected.checked_sub(cost) == Some(after),
        None => after <= expected && after >= expected.saturating_sub(DEST_PAYS_FEE_BOUND),
    }
}

/// Lamports `dest` spent across the non-verify transactions in `txs` (pre minus post balance,
/// fees included), from `getTransaction`. `None` when any of them cannot be read.
fn destination_spent_in_txs(rpc: &CliRpc, dest: &str, txs: &Value) -> Option<u64> {
    let mut total: i128 = 0;
    for t in txs.as_array()? {
        if t["stage"].as_str() == Some("verify") {
            continue;
        }
        let stage = t["stage"].as_str().unwrap_or("");
        // Only the session funding and sweep transactions touch the destination; the staging
        // uploads are paid by the session key.
        if stage != "session_fund" && stage != "session_sweep" {
            continue;
        }
        let sig = t["sig"].as_str()?;
        let tx = rpc
            .call(
                "getTransaction",
                json!([sig, {"encoding": "json", "commitment": "confirmed", "maxSupportedTransactionVersion": 1}]),
            )
            .ok()?;
        let keys = tx["transaction"]["message"]["accountKeys"].as_array()?;
        let i = keys.iter().position(|k| k.as_str() == Some(dest))?;
        let pre = tx["meta"]["preBalances"][i].as_u64()?;
        let post = tx["meta"]["postBalances"][i].as_u64()?;
        total += i128::from(pre) - i128::from(post);
    }
    u64::try_from(total).ok()
}

/// Bring the pool's checkpoint up to date (see [`maybe_checkpoint`]); returns
/// `{"checkpoint_sequence": N, "slot": S}`.
pub(crate) fn cmd_checkpoint(cx: &Ctx, o: &Opts) -> Result<Value> {
    let secret = o.unlock()?;
    let store_doc = {
        let _lock = cx.store.lock()?;
        let id = WalletIdentity::load_encrypted(cx, &secret)?;
        load_store(cx, &id)?
    };
    let mut rpc = CliRpc::new(cx, cx.rpc_url()?);
    verify_genesis(&mut rpc, &store_doc)?;
    let (seq, slot, _) = maybe_checkpoint(cx, &store_doc, &mut rpc, o, Coverage::AllLanes)?;
    Ok(json!({"checkpoint_sequence": seq, "slot": slot}))
}

/// Whether a store already holds a wallet.
pub(crate) fn store_has_wallet(cx: &Ctx) -> Result<bool> {
    Ok(cx.store.read(IDENTITY_FILE)?.is_some())
}

fn fetch_rpc_account_raw(
    rpc: &CliRpc,
    pk: &Pubkey,
    slice: Option<(usize, usize)>,
) -> Result<Option<v2_browser_wallet::deposit_limits_v2::RpcAccountRaw>> {
    let mut opts = json!({"encoding": "base64", "commitment": "confirmed"});
    if let Some((off, len)) = slice {
        opts["dataSlice"] = json!({"offset": off, "length": len});
    }
    let resp = rpc.call("getAccountInfo", json!([pk.to_string(), opts]))?;
    let val = &resp["value"];
    if val.is_null() {
        return Ok(None);
    }
    let owner = Pubkey::from_str(val["owner"].as_str().ok_or("account owner")?)
        .map_err(|e| Error::Protocol(e.to_string()))?;
    let lamports = val["lamports"].as_u64().unwrap_or(0);
    let data = STANDARD
        .decode(val["data"][0].as_str().ok_or("account data")?)
        .map_err(|e| Error::Protocol(e.to_string()))?;
    Ok(Some(v2_browser_wallet::deposit_limits_v2::RpcAccountRaw {
        owner,
        data,
        lamports,
    }))
}

fn read_vault_spendable_rpc(rpc: &CliRpc, d: &Deployment24, vault_pk: &Pubkey) -> Result<u64> {
    let vault = rpc.call(
        "getAccountInfo",
        json!([vault_pk.to_string(), {"encoding": "base64", "commitment": "confirmed"}]),
    )?;
    let vv = &vault["value"];
    if vv.is_null() {
        return Err("pool vault account not found".into());
    }
    if d.is_native_sol() {
        let lamports = vv["lamports"].as_u64().ok_or("vault lamports")?;
        let rent0 = rpc
            .call("getMinimumBalanceForRentExemption", json!([0]))?
            .as_u64()
            .ok_or("rent")?;
        Ok(lamports.saturating_sub(rent0))
    } else {
        let b = STANDARD
            .decode(vv["data"][0].as_str().ok_or("vault data")?)
            .map_err(|e| Error::Protocol(e.to_string()))?;
        Ok(u64::from_le_bytes(
            b.get(64..72).ok_or("vault token data too short")?.try_into().unwrap(),
        ))
    }
}

/// Read the deployed Pool's deposit-limits status (`ASDL` account, ProgramData detection, vault).
pub(crate) fn cmd_deposit_limits(
    cx: &Ctx,
    pool: Pubkey,
    mint: Pubkey,
    mode: v2_browser_wallet::deposit_limits_v2::DepositLimitsMode,
) -> Result<Value> {
    let rpc = CliRpc::new(cx, cx.rpc_url()?);
    let master = aspis_pool::pool_v1_pair_forest_master_address(&pool, &mint).0;
    let is_native = mint == aspis_pool::NATIVE_SOL_ASSET_MINT;
    let vault_pk = if is_native {
        aspis_pool::pool_v1_native_vault_address(&pool, &master).0
    } else {
        aspis_pool::pool_v1_vault_token_account_address(&pool, &master).0
    };
    let (det, limits_acct) = v2_browser_wallet::deposit_limits_v2::detect_pool_deposit_limits(
        &pool,
        &master,
        mode,
        |pk, slice| fetch_rpc_account_raw(&rpc, pk, slice).map_err(|e| e.to_string()),
    )
    .map_err(Error::Protocol)?;
    let limits_pda =
        v2_browser_wallet::deposit_limits_v2::pool_v24_deposit_limits_address(&pool, &master).0;
    let decoded = limits_acct
        .as_ref()
        .filter(|a| a.owner == pool && !a.data.is_empty())
        .map(|a| v2_browser_wallet::deposit_limits_v2::decode_deposit_limits_account_v1(&a.data))
        .transpose()
        .map_err(Error::Protocol)?;
    let vault_spendable = if is_native {
        let v = rpc.call(
            "getAccountInfo",
            json!([vault_pk.to_string(), {"encoding": "base64", "commitment": "confirmed"}]),
        )?;
        if v["value"].is_null() {
            None
        } else {
            let lamports = v["value"]["lamports"].as_u64().unwrap_or(0);
            let rent0 = rpc
                .call("getMinimumBalanceForRentExemption", json!([0]))?
                .as_u64()
                .unwrap_or(890_880);
            Some(lamports.saturating_sub(rent0))
        }
    } else {
        let v = rpc.call(
            "getAccountInfo",
            json!([vault_pk.to_string(), {"encoding": "base64", "commitment": "confirmed"}]),
        )?;
        v["value"]["data"][0].as_str().and_then(|s| {
            let b = STANDARD.decode(s).ok()?;
            let sl = b.get(64..72)?;
            Some(u64::from_le_bytes(sl.try_into().unwrap()))
        })
    };
    Ok(json!({
        "pool": pool.to_string(),
        "mint": mint.to_string(),
        "master": master.to_string(),
        "limits_pda": limits_pda.to_string(),
        "supports_limits": det.supports_limits,
        "source": det.source,
        "deploy_slot": det.deploy_slot,
        "elf_sha256": det.elf_sha256,
        "upgrade_authority": det.upgrade_authority.map(|p| p.to_string()),
        "initialized": decoded.is_some(),
        "paused": decoded.map_or(false, |d| d.paused),
        "max_deposit": decoded.map_or(0, |d| d.max_deposit),
        "max_total": decoded.map_or(0, |d| d.max_total),
        "vault": vault_pk.to_string(),
        "vault_spendable": vault_spendable,
    }))
}

/// Admin command: submit `AS2L` (SetDepositLimits) signed by the Pool program's upgrade authority.
pub(crate) fn cmd_set_deposit_limits(
    cx: &Ctx,
    pool: Pubkey,
    mint: Pubkey,
    authority: &dyn TxSigner,
    paused: bool,
    max_deposit: u64,
    max_total: u64,
) -> Result<Value> {
    let rpc = CliRpc::new(cx, cx.rpc_url()?);
    let master = aspis_pool::pool_v1_pair_forest_master_address(&pool, &mint).0;
    let limits_pda =
        v2_browser_wallet::deposit_limits_v2::pool_v24_deposit_limits_address(&pool, &master).0;
    let ix = v2_browser_wallet::deposit_limits_v2::build_set_deposit_limits_instruction_v1(
        pool,
        master,
        authority.pubkey(),
        paused,
        max_deposit,
        max_total,
    );
    let (sig, cu) = match send_and_finalize(&rpc, &[cu_limit_ix(STRICT_CU_LIMIT), ix], &[authority]) {
        Ok(v) => v,
        Err(e) => {
            if let Some(plain) =
                v2_browser_wallet::deposit_limits_v2::map_pool_deposit_limits_error(&e.to_string())
            {
                return Err(Error::DepositLimitRefused(plain.to_string()));
            }
            return Err(e);
        }
    };
    Ok(json!({
        "signature": sig,
        "compute_units": cu,
        "pool": pool.to_string(),
        "mint": mint.to_string(),
        "master": master.to_string(),
        "limits_pda": limits_pda.to_string(),
        "authority": authority.pubkey().to_string(),
        "paused": paused,
        "max_deposit": max_deposit,
        "max_total": max_total,
    }))
}

#[cfg(test)]
mod tests;
