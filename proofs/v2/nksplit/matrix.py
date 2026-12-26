"""Private, native LiteSVM harness only. No test switches enter the SBF tree."""
from overlay import once
from hashlib import sha256
from struct import pack
import hmac

# The input is a published test vector. No runtime key files.
def fixture_keys():
    label = b"aspis:v2:split:1"
    prk = hmac.digest(label + bytes(64), bytes(32), "sha256")
    def child(k, suffix):
        return hmac.digest(k, label + suffix + b"\x01", "sha256")
    def digest(seed):
        words = []
        for i in range(2):
            b = sha256(b"aspis:v2:identity-nullifier-key:w24:v1"+pack("<I", i)+seed).digest()
            words.extend(int.from_bytes(b[j:j+4],"little") & 0x7fffffff for j in range(0,32,4))
        assert max(words) < 0x7fffffff
        return "["+",".join(f"M31({w})" for w in words[:10])+"]"
    full = child(prk,b":full")
    return digest(child(prk,b":auth")), [digest(child(full,b":deposit"+pack("<I",i))) for i in range(3)]


HOST = """
// The negative controls use an independent host relation differing in one equality.
pub static TEST: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);
pub fn mode() -> usize { TEST.load(core::sync::atomic::Ordering::Relaxed) }
pub fn cell() -> Option<(usize,usize,usize)> {
    match mode() {
        4 => Some((3,0,14)), 5 => Some((3,0,15)), 6 => Some((3,0,0)),
        7 => Some((3,12,10)), 8 => Some((0,0,23)), 9 => Some((0,0,0)),
        10 => Some((0,0,20)), 11 => Some((0,12,10)), _ => None,
    }
}
pub fn test_owner(trace: &mut Trace24, sk: &Digest24, nk: &Digest24) -> Digest24 {
    let mut pre = [M31::ZERO; 24];
    pre[14] = crate::poseidon24::AUTH_DOMAIN;
    pre[15] = M31(10);
    let mut a = [M31::ZERO; POSEIDON24_RATE];
    a[..10].copy_from_slice(sk);
    if let Some((3,r,c)) = cell() {
        let x = if r == 0 { &mut pre[c] } else { &mut a[c] };
        *x = x.add(M31::ONE);
    }
    let mut ak = write_permutation_24(trace, 3, pre, a);
    if mode() == 1 { ak[0] = ak[0].add(M31::ONE); }
    let mut pre = [M31::ZERO; 24];
    pre[10..20].copy_from_slice(&ak[..10]);
    pre[23] = crate::poseidon24::OWNER_TWEAK;
    let mut a = [M31::ZERO; POSEIDON24_RATE];
    a[..10].copy_from_slice(nk);
    if mode() == 2 { a[0] = a[0].add(M31::ONE); }
    if let Some((0,r,c)) = cell() {
        let x = if r == 0 { &mut pre[c] } else { &mut a[c] };
        *x = x.add(M31::ONE);
    }
    let mut out = write_permutation_24(trace, 0, pre, a);
    if mode() == 3 { out[0] = out[0].add(M31::ONE); }
    out[..10].try_into().unwrap()
}
"""

NEG = """
        if mode() != 0 {
            let protected = [master_key, ckpt0_key, lane_key, page_key, marker_key,
                             vault_key, PAYOUT, DEST, PROOF_KEY];
            let snapshot = |vm: &LiteSVM| protected.map(|k| vm.get_account(&addr(k)));
            let before = snapshot(&s);
            s.expire_blockhash();
            let e = send_signed_tx(&mut s, &[carrier_ix, pool_ix], &[signer()], STRICT_LIMIT)
                .expect_err("invalid split proof accepted").to_string();
            ensure!(e.contains(&format!("{} invoke [2]", VERIFIER))
                && e.contains(&format!("{} failed: invalid instruction data", VERIFIER)), "{e}");
            ensure!(before == snapshot(&s), "protected state changed");
            println!("split negative {} {case_name} rejected by verifier, unchanged", mode());
            continue;
        }
        let mut bytes = stmt.encode_public_bytes().unwrap();
        for col in trace.state.iter().chain(trace.aux.iter()) {
            for x in col { bytes.extend_from_slice(&x.0.to_le_bytes()); }
        }
        fs::write(cache_dir.join(format!("{case_name}.input")), bytes)?;
"""


def install(root):
    pool = root / "crates/aspis-statement/src/pool_v1"
    trace = pool / "f5w24_trace.rs"
    s = trace.read_text() + HOST
    s = once(s, "    let owner: Digest24 = out[..10].try_into().unwrap();",
        """    let owner: Digest24 = if mode() == 0 { out[..10].try_into().unwrap() }
        else { test_owner(trace, &input.auth_secret, &input.nullifier_key) };""")
    trace.write_text(s)
    p = pool / "f5w24_copy.rs"
    s = p.read_text()
    link = "link_weight_24(link.wk, link.wl, append_index, variant)"
    assert s.count(link) == 4
    s = s.replace(link, """(match super::f5w24_trace::mode() {
            1 => idx != 138, 2 => idx != 5, 3 => idx != 4, _ => true,
        }) && """ + link)
    # The audit-only scalar loop iterates links by value.
    s = s.replace("idx != 138, 2 => idx != 5, 3 => idx != 4",
                  "link.tag != 0x4400008a, 2 => link.tag != 0x44000005, 3 => link.tag != 0x44000004")
    p.write_text(s)
    t = pool / "f5w24_terminal.rs"
    anchor = "    let nodes = sum_high(sel, &[4..25, 33..57]);"
    t.write_text(once(t.read_text(), anchor, """
    if let Some((b,r,c)) = super::f5w24_trace::cell() {
        add_preweighted(packed, 2*r+c, &[QM31::ZERO.sub(sel.high[b].mul(sel.low[r]))]);
    }
""" + anchor))
    bins = root / "stage/proofs/emission/r1-cost-probe/src/bin"
    sk, nks = fixture_keys()
    for kind in ("lifecycle_matrix","worst_cu"):
        path = bins / f"v2_pin6_{kind}.rs"
        s = path.read_text()
        start = s.index("        let path = std::env::var_os(\"SIM_SIGNER\")")
        end = s.index("\n    })",start)
        s = s[:start] + "        solana_keypair::Keypair::new_from_array([0x51; 32])" + s[end:]
        s += "\nconst SK: [M31;10] = "+sk+";\n"
        s = once(s, "let input_w = PairInputNoteWitness24 {", "let input_w = PairInputNoteWitness24 { auth_secret: SK,")
        s += "use aspis_statement::poseidon24::{hash_fields_24, AUTH_DOMAIN, split_owner};\n"
        s = once(s, "let owner = derive_owner_key_24(&nk);", """let owner = split_owner(&hash_fields_24(AUTH_DOMAIN, &SK), &nk);""")
        if kind == "lifecycle_matrix":
            s += "use aspis_statement::pool_v1::f5w24_trace::{mode, TEST, test_owner, Trace24};\n"
            s = once(s, "let dep_auth = Keypair::new();", "let dep_auth = Keypair::new_from_array([0x52;32]);")
            s = once(s, "let shared_nk = rng.digest24();", "let vector = ["+",".join(nks)+"];")
            s = once(s, "if idx < 2 { shared_nk } else { rng.digest24() }", "vector[idx.saturating_sub(1)]")
            s = once(s, "        let expected_leaf_index = lane_leaves", """        let owner = if mode() == 0 { owner }
            else { test_owner(&mut Trace24::zero(), &SK, &nk) };
        let expected_leaf_index = lane_leaves""")
            s = once(s, "        let note = &spend_notes[idx];", """        if mode() != 0 && fee == 0 { continue; }
        let note = &spend_notes[idx];""")
            s = once(s, "        let expiry = stmt.payment.expiry_slot();", NEG+"        let expiry = stmt.payment.expiry_slot();")
            # No new root after rejection. Keep the original checkpoint.
            s = once(s, "    let (ckpt1_key, _) =", """    if mode() != 0 {
        return Ok(PoolRunOutput { init_cu, deposit_cus, ckpt0_cu,
            ckpt1_cu: ckpt0_cu, payment_cases });
    }
    let (ckpt1_key, _) =""")
            s = once(s, "    let sol = run_genesis_pool(", """    if std::env::var_os("NK_NEG").is_some() {
        for i in 1..=11 {
            TEST.store(i, std::sync::atomic::Ordering::Relaxed);
            run_genesis_pool(&pool_elf, &verifier_elf, &noop_elf,
                &cache_dir.join(i.to_string()), false, 0x2026_1220_0002)?;
        }
        return Ok(());
    }
    let sol = run_genesis_pool(""")
        assert "read_keypair_file" not in s
        path.write_text(s)
