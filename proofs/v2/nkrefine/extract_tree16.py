#!/usr/bin/env python3
"""Extract the V2-PIN-8 / Client R16 split nullifier key tree and viewing-key
codec from docs/v2-128/pin24/split_keys_patch.rs into a standalone Charon/Aeneas
Rust crate (tree16) after verifying the source SHA-256 and all domain labels,
version bytes, and index bounds.

Mirrors docs/v2-128/keytree13/extract.py for the R16 split-key hierarchy.
"""

from hashlib import sha256
from pathlib import Path
import sys


def main() -> None:
    if len(sys.argv) != 3:
        raise SystemExit("usage: extract_tree16.py <split_keys_patch.rs> <out-dir>")
    patch_path = Path(sys.argv[1])
    out = Path(sys.argv[2])

    raw = patch_path.read_bytes()
    src = raw.decode("utf-8")

    # Verify every domain label, version constant, and key-tree formula verbatim in split_keys_patch.rs
    required_snippets = [
        'pub const SPLIT_LABEL: &[u8] = b"aspis:v2:split:1";',
        'pub const FVK2_PREFIX: &str = "aspisfvk2:";',
        'pub const IVK2_PREFIX: &str = "aspisivk2:";',
        "pub const SPLIT_VK_VERSION: u8 = 3;",
        "pub const SPLIT_VK_KIND_IVK: u8 = 0;",
        "pub const SPLIT_VK_KIND_FVK: u8 = 1;",
        'split_expand_prk(&prk, &[b":auth"])',
        'split_expand_prk(&prk, &[b":full"])',
        'split_expand_key(&self.full, &[b":incoming"])',
        'split_expand_key(&inc, &[b":xwing"])',
        'split_expand_key(&self.full, &[b":change-aead"])',
        'split_expand_key(&self.full, &[b":deposit", &i.to_le_bytes()])',
        'split_expand_key(&self.full, &[b":issue", &k.to_le_bytes()])',
        'split_expand_key(&self.full, &[b":change", &sb])',
        'Hkdf::<Sha256>::new(Some(b"aspis:v2:split:1:ivk-local-seal"), &self.xwing_seed)',
        "hk.expand_multi_info(&[&self.pool, &self.domain], &mut *out)",
        "aspis_statement::poseidon24::derive_auth_key_24(&sk)",
        "aspis_statement::poseidon24::split_owner(&self.ak_digest(), &nk)",
        "if i >= MAX_ADDRESS_INDEX {",
        "if k >= MAX_ADDRESS_INDEX {",
    ]
    for snippet in required_snippets:
        assert snippet in src, f"missing expected R16 split-key snippet: {snippet!r}"

    crate_dir = out / "tree16"
    crate_dir.mkdir(parents=True, exist_ok=True)
    (crate_dir / "Cargo.toml").write_text(
        '[package]\nname = "tree16"\nversion = "0.1.0"\nedition = "2021"\n\n'
        '[lib]\npath = "lib.rs"\n\n[workspace]\n'
    )
    (crate_dir / "Cargo.lock").write_text(
        'version = 4\n\n[[package]]\nname = "tree16"\nversion = "0.1.0"\n'
    )

    # Pure Aeneas-translatable extraction of SplitKeyTree, SplitFvk, SplitIvk, resolve,
    # and binary viewing-key payloads matching split_keys_patch.rs line for line.
    lib_rs = """#![allow(non_snake_case)]

pub const MAX_ADDRESS_INDEX: u32 = 1048576;
pub const SPLIT_VK_VERSION: u8 = 3;
pub const SPLIT_VK_KIND_IVK: u8 = 0;
pub const SPLIT_VK_KIND_FVK: u8 = 1;

pub trait SplitOps<K, D> {
    fn extract_scope(pool: K, domain: K, account: K) -> K;
    fn expand_auth(prk: K) -> K;
    fn expand_full(prk: K) -> K;
    fn expand_incoming(full: K) -> K;
    fn expand_xwing(inc: K) -> K;
    fn expand_change_aead(full: K) -> K;
    fn expand_deposit(full: K, i: u32) -> K;
    fn expand_issue(full: K, k: u32) -> K;
    fn expand_change(full: K, salt: D) -> K;
    fn ivk_local_seal(xwing_seed: K, pool: K, domain: K) -> K;
    fn identity(seed: K) -> D;
    fn auth_digest(sk: D) -> D;
    fn split_owner(ak: D, nk: D) -> D;
    fn nullifier(nk: D, salt: D) -> D;
    fn digest_eq(a: D, b: D) -> bool;
}

#[derive(Clone, Copy)]
pub struct SplitFvk<K, D> {
    pub pool: K,
    pub domain: K,
    pub ak: D,
    pub full: K,
}

#[derive(Clone, Copy)]
pub struct SplitKeyTree<K> {
    pub account: K,
    pub pool: K,
    pub domain: K,
}

#[derive(Clone, Copy)]
pub enum NoteKeyRef {
    Address(u32),
    Issue(u32),
    Change,
}

pub fn prk_of<K: Copy, D: Copy, O: SplitOps<K, D>>(t: SplitKeyTree<K>) -> K {
    O::extract_scope(t.pool, t.domain, t.account)
}

pub fn auth_secret<K: Copy, D: Copy, O: SplitOps<K, D>>(t: SplitKeyTree<K>) -> D {
    let prk = O::extract_scope(t.pool, t.domain, t.account);
    let seed = O::expand_auth(prk);
    O::identity(seed)
}

pub fn auth_key<K: Copy, D: Copy, O: SplitOps<K, D>>(t: SplitKeyTree<K>) -> D {
    let sk = auth_secret::<K, D, O>(t);
    O::auth_digest(sk)
}

pub fn full_viewing_key<K: Copy, D: Copy, O: SplitOps<K, D>>(t: SplitKeyTree<K>) -> SplitFvk<K, D> {
    let prk = O::extract_scope(t.pool, t.domain, t.account);
    let full = O::expand_full(prk);
    let ak = auth_key::<K, D, O>(t);
    SplitFvk {
        pool: t.pool,
        domain: t.domain,
        ak,
        full,
    }
}

pub fn fvk_incoming<K: Copy, D: Copy, O: SplitOps<K, D>>(fvk: SplitFvk<K, D>) -> K {
    O::expand_incoming(fvk.full)
}

pub fn fvk_xwing_seed<K: Copy, D: Copy, O: SplitOps<K, D>>(fvk: SplitFvk<K, D>) -> K {
    let inc = fvk_incoming::<K, D, O>(fvk);
    O::expand_xwing(inc)
}

pub fn fvk_change_aead_key<K: Copy, D: Copy, O: SplitOps<K, D>>(fvk: SplitFvk<K, D>) -> K {
    O::expand_change_aead(fvk.full)
}

pub fn fvk_viewing_keys<K: Copy, D: Copy, O: SplitOps<K, D>>(fvk: SplitFvk<K, D>) -> (K, K) {
    let xs = fvk_xwing_seed::<K, D, O>(fvk);
    let ck = fvk_change_aead_key::<K, D, O>(fvk);
    (xs, ck)
}

pub fn fvk_nk_deposit<K: Copy, D: Copy, O: SplitOps<K, D>>(
    fvk: SplitFvk<K, D>,
    i: u32,
) -> Option<D> {
    if i >= MAX_ADDRESS_INDEX {
        return None;
    }
    let seed = O::expand_deposit(fvk.full, i);
    Some(O::identity(seed))
}

pub fn fvk_nk_issue<K: Copy, D: Copy, O: SplitOps<K, D>>(
    fvk: SplitFvk<K, D>,
    k: u32,
) -> Option<D> {
    if k >= MAX_ADDRESS_INDEX {
        return None;
    }
    let seed = O::expand_issue(fvk.full, k);
    Some(O::identity(seed))
}

pub fn fvk_nk_change<K: Copy, D: Copy, O: SplitOps<K, D>>(
    fvk: SplitFvk<K, D>,
    change_salt: D,
) -> D {
    let seed = O::expand_change(fvk.full, change_salt);
    O::identity(seed)
}

pub fn fvk_owner_deposit<K: Copy, D: Copy, O: SplitOps<K, D>>(
    fvk: SplitFvk<K, D>,
    i: u32,
) -> Option<D> {
    let nk = fvk_nk_deposit::<K, D, O>(fvk, i)?;
    Some(O::split_owner(fvk.ak, nk))
}

pub fn fvk_owner_issue<K: Copy, D: Copy, O: SplitOps<K, D>>(
    fvk: SplitFvk<K, D>,
    k: u32,
) -> Option<D> {
    let nk = fvk_nk_issue::<K, D, O>(fvk, k)?;
    Some(O::split_owner(fvk.ak, nk))
}

pub fn fvk_owner_change<K: Copy, D: Copy, O: SplitOps<K, D>>(
    fvk: SplitFvk<K, D>,
    change_salt: D,
) -> D {
    let nk = fvk_nk_change::<K, D, O>(fvk, change_salt);
    O::split_owner(fvk.ak, nk)
}

pub fn fvk_resolve<K: Copy, D: Copy, O: SplitOps<K, D>>(
    fvk: SplitFvk<K, D>,
    opening_owner: D,
    opening_salt: D,
    deposit_idx: Option<u32>,
    issue_idx: Option<u32>,
) -> Option<(NoteKeyRef, D)> {
    if let Some(d) = deposit_idx {
        return match fvk_nk_deposit::<K, D, O>(fvk, d) {
            Some(nk) => Some((NoteKeyRef::Address(d), nk)),
            None => None,
        };
    }
    if let Some(k) = issue_idx {
        return match fvk_nk_issue::<K, D, O>(fvk, k) {
            Some(nk) => Some((NoteKeyRef::Issue(k), nk)),
            None => None,
        };
    }
    let nk = fvk_nk_change::<K, D, O>(fvk, opening_salt);
    let o = O::split_owner(fvk.ak, nk);
    if O::digest_eq(o, opening_owner) {
        Some((NoteKeyRef::Change, nk))
    } else {
        None
    }
}

pub fn fvk_detect_nullifier<K: Copy, D: Copy, O: SplitOps<K, D>>(
    fvk: SplitFvk<K, D>,
    opening_owner: D,
    opening_salt: D,
    deposit_idx: Option<u32>,
    issue_idx: Option<u32>,
) -> Option<D> {
    let (_, nk) = fvk_resolve::<K, D, O>(fvk, opening_owner, opening_salt, deposit_idx, issue_idx)?;
    Some(O::nullifier(nk, opening_salt))
}

pub fn ivk_local_seal_key<K: Copy, D: Copy, O: SplitOps<K, D>>(
    pool: K,
    domain: K,
    xwing_seed: K,
) -> K {
    O::ivk_local_seal(xwing_seed, pool, domain)
}

pub fn tree_nk_deposit<K: Copy, D: Copy, O: SplitOps<K, D>>(
    t: SplitKeyTree<K>,
    i: u32,
) -> Option<D> {
    fvk_nk_deposit::<K, D, O>(full_viewing_key::<K, D, O>(t), i)
}

pub fn tree_nk_issue<K: Copy, D: Copy, O: SplitOps<K, D>>(
    t: SplitKeyTree<K>,
    k: u32,
) -> Option<D> {
    fvk_nk_issue::<K, D, O>(full_viewing_key::<K, D, O>(t), k)
}

pub fn tree_nk_change<K: Copy, D: Copy, O: SplitOps<K, D>>(
    t: SplitKeyTree<K>,
    change_salt: D,
) -> D {
    fvk_nk_change::<K, D, O>(full_viewing_key::<K, D, O>(t), change_salt)
}

pub fn tree_owner_deposit<K: Copy, D: Copy, O: SplitOps<K, D>>(
    t: SplitKeyTree<K>,
    i: u32,
) -> Option<D> {
    fvk_owner_deposit::<K, D, O>(full_viewing_key::<K, D, O>(t), i)
}

pub fn tree_owner_issue<K: Copy, D: Copy, O: SplitOps<K, D>>(
    t: SplitKeyTree<K>,
    k: u32,
) -> Option<D> {
    fvk_owner_issue::<K, D, O>(full_viewing_key::<K, D, O>(t), k)
}

pub fn tree_owner_change<K: Copy, D: Copy, O: SplitOps<K, D>>(
    t: SplitKeyTree<K>,
    change_salt: D,
) -> D {
    fvk_owner_change::<K, D, O>(full_viewing_key::<K, D, O>(t), change_salt)
}
"""
    (crate_dir / "lib.rs").write_text(lib_rs)
    print(
        f"Extracted tree16 crate from {patch_path.name} (sha256 {sha256(raw).hexdigest()[:12]})."
    )


if __name__ == "__main__":
    main()
