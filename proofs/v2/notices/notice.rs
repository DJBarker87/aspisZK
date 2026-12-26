//! An invoice is public. Handles, page position and matches stay in encrypted wallet storage.
use crate::keys_v2::{KeyScheme, KeyTree};
use crate::local_payment_v2::{hex, unhex_fixed, Deployment24};
use aspis_pq_notes::{XWingCiphertext, XWingDecapsulationKey, XWingPublicKey};
use aspis_statement::pool_v1::f5w24_types::{PairForestTerminalRequest24, PaymentPublic24};
use aspis_statement::poseidon24::{decode_digest24_canonical, encode_digest24_canonical};
use chacha20poly1305::{
    aead::{AeadInOut, KeyInit},
    ChaCha20Poly1305, Key, Nonce, Tag,
};
use hkdf::Hkdf;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use zeroize::Zeroizing;

type Handle = [u8; 32];
type Commitment = [u8; 40];
const PACKET: usize = 1176;
const SLOTS: usize = 32;
const HANDLES: usize = 8;
const TARGETS: usize = 128;
pub const PAGE: usize = 24 + SLOTS * PACKET;

fn binding(pool: &Handle, domain: &Handle, address: &str) -> String {
    hex(&Sha256::new()
        .chain_update(b"aspis:v2:notice:1:invoice")
        .chain_update(pool)
        .chain_update(domain)
        .chain_update(address.as_bytes())
        .finalize())
}

pub fn issue(tree: &KeyTree, d: &Deployment24, state: &mut Value) -> Result<Value, String> {
    if tree.scheme() != KeyScheme::TreeV1 {
        return Err("a tree wallet is required".into());
    }
    let address = tree.address(0).map_err(|_| "address")?.encode();
    let mut handle = [0; 32];
    getrandom::fill(&mut handle).map_err(|_| "notice entropy")?;
    let pk = tree.notice_key(&handle).public_key();
    let token = format!(
        "an1.{}.{}.{}",
        binding(&d.master().to_bytes(), &d.domain, &address),
        hex(&handle),
        hex(pk.as_bytes())
    );
    let mut live = state["live"].as_array().cloned().unwrap_or_default();
    if live.len() >= HANDLES {
        live.remove(0);
        state["overflow"] = json!(true);
    }
    live.push(json!(hex(&handle)));
    state["live"] = json!(live);
    Ok(json!({"address":address, "notice":token, "overflow":state["overflow"] == true}))
}

fn derive(
    pool: &Handle,
    domain: &Handle,
    handle: &Handle,
    ct: &[u8],
    ss: &[u8],
) -> (Vec<u8>, Zeroizing<[u8; 44]>) {
    let aad = [b"aspis:v2:notice:1".as_slice(), pool, domain, handle, ct].concat();
    let mut km = Zeroizing::new([0u8; 44]);
    Hkdf::<Sha256>::new(Some(&Sha256::digest(&aad)), ss)
        .expand(b"aspis:v2:notice:1:aead", &mut *km)
        .expect("fixed HKDF length");
    (aad, km)
}

fn seal(
    token: &str,
    address: &str,
    pool: &Handle,
    domain: &Handle,
    mut cm: Commitment,
) -> Result<Vec<u8>, String> {
    if !token.is_ascii() || token.len() != 4 + 64 + 1 + 64 + 1 + 2432 {
        return Err("invalid notice invoice".into());
    }
    let parts: Vec<_> = token.split('.').collect();
    if parts.len() != 4 || parts[0] != "an1" || parts[1] != binding(pool, domain, address) {
        return Err("invoice does not match recipient or deployment".into());
    }
    let handle = unhex_fixed(parts[2])?;
    let pk = XWingPublicKey::from_bytes(unhex_fixed(parts[3])?).map_err(|_| "notice public key")?;
    let (ss, ct) = pk.encapsulate().map_err(|_| "notice encapsulation")?;
    let (aad, km) = derive(pool, domain, &handle, ct.as_bytes(), ss.as_bytes());
    let tag = ChaCha20Poly1305::new(Key::from_slice(&km[..32]))
        .encrypt_inout_detached(Nonce::from_slice(&km[32..]), &aad, cm.as_mut_slice().into())
        .map_err(|_| "notice encryption")?;
    Ok([ct.as_bytes().as_slice(), &cm, tag.as_slice()].concat())
}

pub fn prepare(
    token: &str,
    address: &str,
    req: &PairForestTerminalRequest24,
) -> Result<Vec<u8>, String> {
    let PaymentPublic24::PrivateTransfer(p) = &req.payment else {
        return Err("only private transfers accept notices".into());
    };
    seal(
        token,
        address,
        &p.pool,
        &p.deployment_domain,
        encode_digest24_canonical(&p.recipient_commitment),
    )
}

fn open(
    sk: &XWingDecapsulationKey,
    pool: &Handle,
    domain: &Handle,
    handle: &Handle,
    packet: &[u8],
) -> Option<Commitment> {
    if packet.len() != PACKET {
        return None;
    }
    let ct = XWingCiphertext::from_slice(&packet[..1120]).ok()?;
    let ss = sk.decapsulate(&ct);
    let (aad, km) = derive(pool, domain, handle, ct.as_bytes(), ss.as_bytes());
    let mut cm: Commitment = packet[1120..1160].try_into().ok()?;
    ChaCha20Poly1305::new(Key::from_slice(&km[..32]))
        .decrypt_inout_detached(
            Nonce::from_slice(&km[32..]),
            &aad,
            cm.as_mut_slice().into(),
            Tag::from_slice(&packet[1160..]),
        )
        .ok()?;
    decode_digest24_canonical(&cm).ok()?;
    Some(cm)
}

// None selects the ordinary scan. Even a valid page cannot certify completeness.
pub fn poll(
    tree: &KeyTree,
    d: &Deployment24,
    state: &mut Value,
    page: &[u8],
) -> Option<BTreeSet<Commitment>> {
    if tree.scheme() != KeyScheme::TreeV1 || page.len() != PAGE {
        return None;
    }
    let live = state["live"].as_array()?;
    if live.is_empty() || live.len() > HANDLES {
        return None;
    }
    let epoch = hex(&page[..16]);
    let total = u64::from_le_bytes(page[16..24].try_into().ok()?);
    let previous = state["total"].as_u64().unwrap_or(0);
    let mut gap = state["overflow"] == true
        || total < previous
        || total.saturating_sub(previous) > SLOTS as u64
        || (!state["epoch"].is_null() && state["epoch"] != epoch);
    let mut found = BTreeSet::new();
    for cm in state["targets"].as_array().into_iter().flatten() {
        found.insert(unhex_fixed(cm.as_str()?).ok()?);
    }
    let pool = d.master().to_bytes();
    for h in live {
        let handle = unhex_fixed(h.as_str()?).ok()?;
        let sk = tree.notice_key(&handle);
        for packet in page[24..]
            .chunks_exact(PACKET)
            .take(total.min(SLOTS as u64) as usize)
        {
            if let Some(cm) = open(&sk, &pool, &d.domain, &handle, packet) {
                found.insert(cm);
            }
        }
    }
    state["epoch"] = json!(epoch);
    state["total"] = json!(total);
    state["overflow"] = json!(false);
    if found.len() > TARGETS {
        found.clear();
        gap = true;
    }
    state["targets"] = json!(found.iter().map(|cm| hex(cm)).collect::<Vec<_>>());
    (!gap).then_some(found)
}

#[cfg(target_arch = "wasm32")]
mod browser {
    use super::*;
    use crate::local_payment_v2::{deployment24, unhex};
    use wasm_bindgen::prelude::*;

    #[wasm_bindgen]
    pub fn notice_invoice(master: &str, config: &str, saved: &str) -> Result<String, JsValue> {
        let tree = KeyTree::new(KeyScheme::TreeV1, &unhex_fixed(master)?);
        let d = deployment24(&serde_json::from_str(config).map_err(|_| "config")?)?;
        let mut state = serde_json::from_str(saved).map_err(|_| "mailbox state")?;
        let invoice = issue(&tree, &d, &mut state)?;
        Ok(json!({"invoice":invoice, "state":state}).to_string())
    }

    #[wasm_bindgen]
    pub fn notice_packet(token: &str, address: &str, request: &str) -> Result<Vec<u8>, JsValue> {
        let req = PairForestTerminalRequest24::decode(&unhex(request)?).map_err(|_| "request")?;
        Ok(prepare(token, address, &req)?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn authenticated_context_and_freshness() {
        let tree = KeyTree::new(KeyScheme::TreeV1, &[9; 32]);
        let handle = [3; 32];
        let sk = tree.notice_key(&handle);
        assert_ne!(sk.to_seed_bytes(), tree.viewing_keys().0.to_seed_bytes());
        assert_ne!(
            sk.to_seed_bytes(),
            tree.notice_key(&[4; 32]).to_seed_bytes()
        );
        let (pool, domain) = ([1; 32], [2; 32]);
        let token = format!(
            "an1.{}.{}.{}",
            binding(&pool, &domain, "a"),
            hex(&handle),
            hex(sk.public_key().as_bytes())
        );
        let send = || seal(&token, "a", &pool, &domain, [0; 40]).unwrap();
        let mut p = send();
        assert_eq!(p.len(), PACKET);
        assert_ne!(p, send());
        assert!(seal(&token, "b", &pool, &domain, [0; 40]).is_err());
        assert_eq!(open(&sk, &pool, &domain, &handle, &p), Some([0; 40]));
        for (a, b, h) in [
            (domain, domain, handle),
            (pool, pool, handle),
            (pool, domain, pool),
        ] {
            assert!(open(&sk, &a, &b, &h, &p).is_none());
        }
        for i in [0, 1119, 1120, 1175] {
            p[i] ^= 1;
            assert!(open(&sk, &pool, &domain, &handle, &p).is_none());
            p[i] ^= 1;
        }
        assert!(open(&sk, &pool, &domain, &handle, &p[..1175]).is_none());
    }

    #[test]
    fn pending_across_empty_pages_restart_and_limits() {
        let tree = KeyTree::new(KeyScheme::TreeV1, &[9; 32]);
        let key = "11111111111111111111111111111111";
        let d = crate::local_payment_v2::deployment24(&json!({
            "pool": key, "registry":key, "verifier":key, "upload":key
        }))
        .unwrap();
        let mut state = json!({});
        let invoice = issue(&tree, &d, &mut state).unwrap();
        let cm = [0; 40];
        let packet = seal(
            invoice["notice"].as_str().unwrap(),
            invoice["address"].as_str().unwrap(),
            &d.master().to_bytes(),
            &d.domain,
            cm,
        )
        .unwrap();
        let mut page = vec![0; PAGE];
        page[16] = 1;
        page[24..24 + PACKET].copy_from_slice(&packet);
        assert_eq!(
            poll(&tree, &d, &mut state, &page).unwrap(),
            BTreeSet::from([cm])
        );
        page[24..].fill(0);
        assert_eq!(
            poll(&tree, &d, &mut state, &page).unwrap(),
            BTreeSet::from([cm])
        );
        assert!(poll(&tree, &d, &mut state, &page[..PAGE - 1]).is_none());
        page[0] = 1;
        assert!(poll(&tree, &d, &mut state, &page).is_none());
        assert_eq!(
            poll(&tree, &d, &mut state, &page).unwrap(),
            BTreeSet::from([cm])
        );
        for _ in 0..HANDLES {
            issue(&tree, &d, &mut state).unwrap();
        }
        assert_eq!(state["live"].as_array().unwrap().len(), HANDLES);
        assert!(poll(&tree, &d, &mut state, &page).is_none());
        state["targets"] = json!((0..=TARGETS)
            .map(|i| hex(&[i as u8; 40]))
            .collect::<Vec<_>>());
        assert!(poll(&tree, &d, &mut state, &page).is_none());
        assert_eq!(state["targets"], json!([]));
    }
}
