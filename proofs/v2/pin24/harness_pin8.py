#!/usr/bin/env python3
"""Adapt the PIN-7 native LiteSVM harness to V2-PIN-8 (split nullifier key + PIN-8 bindings).

Run AFTER pin24/overlay.py <harness> harness on a copy of the PIN-7 harness tree.
Never touches src8/src8n/src8pr (no test switches enter any SBF or Charon/Aeneas tree).
"""
from __future__ import annotations

from hashlib import sha256
from pathlib import Path
from struct import pack
import hmac
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import overlay as ov


def fixture_keys():
    """Published all-zero test vector for the aspis:v2:split:1 HKDF tree."""
    label = b"aspis:v2:split:1"
    prk = hmac.digest(label + bytes(64), bytes(32), "sha256")

    def child(k, suffix):
        return hmac.digest(k, label + suffix + b"\x01", "sha256")

    def digest(seed):
        words = []
        for i in range(2):
            b = sha256(b"aspis:v2:identity-nullifier-key:w24:v1" + pack("<I", i) + seed).digest()
            words.extend(int.from_bytes(b[j : j + 4], "little") & 0x7FFF_FFFF for j in range(0, 32, 4))
        assert max(words) < 0x7FFF_FFFF
        return "[" + ",".join(f"M31({w})" for w in words[:10]) + "]"

    full = child(prk, b":full")
    return digest(child(prk, b":auth")), [digest(child(full, b":deposit" + pack("<I", i))) for i in range(3)]


HOST_NEG_MODES = """
// Host-only negative controls for the 11 NKSPLIT single-check rejection tests.
pub static TEST: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);
pub fn mode() -> usize { TEST.load(core::sync::atomic::Ordering::Relaxed) }
pub fn cell() -> Option<(usize, usize, usize)> {
    match mode() {
        4 => Some((3, 0, 14)), 5 => Some((3, 0, 15)), 6 => Some((3, 0, 0)),
        7 => Some((3, 12, 10)), 8 => Some((0, 0, 23)), 9 => Some((0, 0, 0)),
        10 => Some((0, 0, 20)), 11 => Some((0, 12, 10)), _ => None,
    }
}
pub fn test_owner(trace: &mut Trace24, sk: &Digest24, nk: &Digest24) -> Digest24 {
    let mut pre = [M31::ZERO; 24];
    pre[14] = crate::poseidon24::AUTH_DOMAIN;
    pre[15] = M31(10);
    let mut a = [M31::ZERO; POSEIDON24_RATE];
    a[..10].copy_from_slice(sk);
    if let Some((3, r, c)) = cell() {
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
    if let Some((0, r, c)) = cell() {
        let x = if r == 0 { &mut pre[c] } else { &mut a[c] };
        *x = x.add(M31::ONE);
    }
    let mut out = write_permutation_24(trace, 0, pre, a);
    if mode() == 3 { out[0] = out[0].add(M31::ONE); }
    [
        out[0], out[1], out[2], out[3], out[4],
        out[5], out[6], out[7], out[8], out[9],
    ]
}
"""

MATRIX_NEG_BLOCK = """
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
        if std::env::var_os("DUMP_INPUTS").is_some() {
            let mut bytes = stmt.encode_public_bytes().unwrap();
            for col in trace.state.iter().chain(trace.aux.iter()) {
                for x in col { bytes.extend_from_slice(&x.0.to_le_bytes()); }
            }
            fs::write(cache_dir.join(format!("{case_name}.input")), bytes)?;
        }
"""


def replace_bindings(s: str, label: str) -> str:
    old_p = f"const PROFILE: [u8; 32] = {ov.fmt_u8_32(ov.PIN5_SALTED_PROFILE)};"
    old_r = f"const RELEASE: [u8; 32] = {ov.fmt_u8_32(ov.PIN5_SALTED_RELEASE)};"
    new_p = f"const PROFILE: [u8; 32] = {ov.fmt_u8_32(ov.PIN8_SALTED_PROFILE)};"
    new_r = f"const RELEASE: [u8; 32] = {ov.fmt_u8_32(ov.PIN8_SALTED_RELEASE)};"
    s = ov.once(s, old_p, new_p, f"{label} PROFILE")
    s = ov.once(s, old_r, new_r, f"{label} RELEASE")
    return s


def install(root: Path) -> None:
    pool = root / "crates/aspis-statement/src/pool_v1"

    # 1. Host-only negative switches in harness copy of f5w24_trace/copy/terminal
    trace = pool / "f5w24_trace.rs"
    s = trace.read_text() + HOST_NEG_MODES
    s = ov.once(
        s,
        "    let owner: Digest24 = [\n"
        "        out[0], out[1], out[2], out[3], out[4],\n"
        "        out[5], out[6], out[7], out[8], out[9],\n"
        "    ];",
        "    let owner: Digest24 = if mode() == 0 {\n"
        "        [out[0], out[1], out[2], out[3], out[4], out[5], out[6], out[7], out[8], out[9]]\n"
        "    } else {\n"
        "        test_owner(trace, &input.auth_secret, &input.nullifier_key)\n"
        "    };",
        "harness trace mode hook",
    )
    trace.write_text(s)

    copy = pool / "f5w24_copy.rs"
    s = copy.read_text()
    link = "link_weight_24(link.wk, link.wl, append_index, variant)"
    assert s.count(link) == 4
    s = s.replace(
        link,
        "(match super::f5w24_trace::mode() {\n"
        "            1 => link.tag != 0x4400008a, 2 => link.tag != 0x44000005, 3 => link.tag != 0x44000004, _ => true,\n"
        "        }) && " + link,
    )
    copy.write_text(s)

    term = pool / "f5w24_terminal.rs"
    anchor = "    let nodes = sum_high(sel, &[4..25, 33..57]);"
    term.write_text(
        ov.once(
            term.read_text(),
            anchor,
            "\n    if let Some((b, r, c)) = super::f5w24_trace::cell() {\n"
            "        add_preweighted(packed, 2*r+c, &[QM31::ZERO.sub(sel.high[b].mul(sel.low[r]))]);\n"
            "    }\n"
            + anchor,
            "harness terminal cell hook",
        )
    )

    bins = root / "stage/proofs/emission/r1-cost-probe/src/bin"
    sk, nks = fixture_keys()
    sk_decl = (
        "\nuse aspis_statement::poseidon24::{derive_auth_key_24, split_owner};\n"
        f"const SK: [M31; 10] = {sk};\n"
        "fn pin8_owner(nk: &Digest24) -> Digest24 { split_owner(&derive_auth_key_24(&SK), nk) }\n"
    )

    # 2. v2_pin6_lifecycle_matrix.rs (already has PIN-7 BUMP/REG/32 rejections!)
    p = bins / "v2_pin6_lifecycle_matrix.rs"
    s = replace_bindings(p.read_text(), "lifecycle_matrix")
    s += sk_decl + "use aspis_statement::pool_v1::f5w24_trace::{mode, TEST, test_owner, Trace24};\n"
    s = ov.once(s, "let input_w = PairInputNoteWitness24 {", "let input_w = PairInputNoteWitness24 {\n            auth_secret: SK,", "matrix input_w")
    s = ov.once(s, "let owner = derive_owner_key_24(&nk);", "let owner = if mode() == 0 { pin8_owner(&nk) } else { test_owner(&mut Trace24::zero(), &SK, &nk) };", "matrix owner")
    s = ov.once(s, "let shared_nk = rng.digest24();", "let vector = [" + ",".join(nks) + "];", "matrix vector")
    s = ov.once(s, "if idx < 2 { shared_nk } else { rng.digest24() }", "vector[idx.saturating_sub(1)]", "matrix nk vector")
    s = ov.once(s, "        let note = &spend_notes[idx];", "        if mode() != 0 && fee == 0 { continue; }\n        let note = &spend_notes[idx];", "matrix neg filter")
    s = ov.once(s, "        // V2-PIN-6 expiry cases", MATRIX_NEG_BLOCK + "        // V2-PIN-6 expiry cases", "matrix neg block")
    # Skip the 32 PIN-7 pool custody rejections during NK_NEG mode (they already ran in matrix mode).
    s = ov.once(s, "        if !native && has_custody {", "        if mode() == 0 && !native && has_custody {", "matrix skip custody in nk_neg")
    s = ov.once(s, "    if !native {", "    if mode() == 0 && !native {", "matrix skip init neg in nk_neg")
    s = ov.once(s, "        if !native && total_deposited_units == 0 {", "        if mode() == 0 && !native && total_deposited_units == 0 {", "matrix skip dep neg in nk_neg")
    s = ov.once(
        s,
        "    let (ckpt1_key, _) =",
        "    if mode() != 0 {\n"
        "        return Ok(PoolRunOutput { init_cu, deposit_cus, ckpt0_cu, ckpt1_cu: ckpt0_cu, payment_cases });\n"
        "    }\n"
        "    let (ckpt1_key, _) =",
        "matrix skip ckpt1 in nk_neg",
    )
    s = ov.once(
        s,
        "    let sol = run_genesis_pool(",
        "    if std::env::var_os(\"NK_NEG\").is_some() {\n"
        "        for i in 1..=11 {\n"
        "            TEST.store(i, std::sync::atomic::Ordering::Relaxed);\n"
        "            run_genesis_pool(&pool_elf, &verifier_elf, &noop_elf,\n"
        "                &cache_dir.join(i.to_string()), false, 0x2026_1220_0002)?;\n"
        "        }\n"
        "        return Ok(());\n"
        "    }\n"
        "    let sol = run_genesis_pool(",
        "matrix NK_NEG entry",
    )
    p.write_text(s)

    # 3. v2_pin6_worst_cu.rs
    p = bins / "v2_pin6_worst_cu.rs"
    s = replace_bindings(p.read_text(), "worst_cu") + sk_decl
    s = ov.once(s, "let owner = derive_owner_key_24(&nk);", "let owner = pin8_owner(&nk);", "worst owner")
    s = ov.once(s, "let input_w = PairInputNoteWitness24 {", "let input_w = PairInputNoteWitness24 {\n            auth_secret: SK,", "worst input_w")
    p.write_text(s)

    # 4. v2_pin6_record_negative.rs
    p = bins / "v2_pin6_record_negative.rs"
    s = replace_bindings(p.read_text(), "record_negative") + sk_decl
    s = ov.once(s, "let owner = derive_owner_key_24(&nk);", "let owner = pin8_owner(&nk);", "record_neg owner")
    s = ov.once(s, "let input_w = PairInputNoteWitness24 {", "let input_w = PairInputNoteWitness24 {\n            auth_secret: SK,", "record_neg input_w")
    p.write_text(s)

    # 5. v2_pin6_negative.rs (198 PIN-7 cases + PIN-7 profile/release binding isolation test = 199 cases!)
    p = bins / "v2_pin6_negative.rs"
    s = replace_bindings(p.read_text(), "negative") + sk_decl
    s += (
        f"const PIN7_PROFILE: [u8; 32] = {ov.fmt_u8_32(ov.PIN5_SALTED_PROFILE)};\n"
        f"const PIN7_RELEASE: [u8; 32] = {ov.fmt_u8_32(ov.PIN5_SALTED_RELEASE)};\n"
    )
    s = s.replace("derive_owner_key_24(&", "pin8_owner(&")
    s = s.replace("PairInputNoteWitness24 {\n            nullifier_key:", "PairInputNoteWitness24 {\n            auth_secret: SK,\n            nullifier_key:")
    old_forged_owner = (
        "    let owner: Digest24 = {\n"
        "        let st = write_sponge_fg(&mut trace, 0, DOMAIN_OWNER_KEY_FG, &input.nullifier_key);\n"
        "        core::array::from_fn(|i| st[i])\n"
        "    };\n"
        "    let inp = note_in_fg(&owner, &input.salt, input.value, base_pub.asset_id);\n"
        "    let in_cm: Digest24 = {\n"
        "        let st = write_sponge_fg(&mut trace, 1, DOMAIN_NOTE_FG, &inp);\n"
        "        core::array::from_fn(|i| st[i])\n"
        "    };\n"
        "    let _ = write_perm_fg(&mut trace, 3, [M31::ZERO; 24], [M31::ZERO; POSEIDON24_RATE]);"
    )
    new_forged_owner = (
        "    let ak_st = write_sponge_fg(&mut trace, 3, aspis_statement::poseidon24::AUTH_DOMAIN, &input.auth_secret);\n"
        "    let mut pre0 = [M31::ZERO; 24];\n"
        "    pre0[10..20].copy_from_slice(&ak_st[..10]);\n"
        "    pre0[23] = aspis_statement::poseidon24::OWNER_TWEAK;\n"
        "    let mut abs0 = [M31::ZERO; POSEIDON24_RATE];\n"
        "    abs0[..10].copy_from_slice(&input.nullifier_key);\n"
        "    let out0 = write_perm_fg(&mut trace, 0, pre0, abs0);\n"
        "    let owner: Digest24 = core::array::from_fn(|i| out0[i]);\n"
        "    let inp = note_in_fg(&owner, &input.salt, input.value, base_pub.asset_id);\n"
        "    let in_cm: Digest24 = {\n"
        "        let st = write_sponge_fg(&mut trace, 1, DOMAIN_NOTE_FG, &inp);\n"
        "        core::array::from_fn(|i| st[i])\n"
        "    };"
    )
    assert s.count(old_forged_owner) == 2, f"expected 2 forged owner blocks, got {s.count(old_forged_owner)}"
    s = s.replace(old_forged_owner, new_forged_owner)
    # Fix any hardcoded signer path in v2_pin6_negative if present
    if 'std::env::var_os("SIM_SIGNER")' in s:
        i = s.index('        let path = std::env::var_os("SIM_SIGNER")')
        j = s.index("\n    })", i)
        s = s[:i] + "        solana_keypair::Keypair::new_from_array([91; 32])" + s[j:]
    # Add PIN-7 -> PIN-8 profile/release isolation negative test right after PIN-4 test
    pin7_iso_test = """
            {
                let mut sc = s.clone();
                let (pin7_ent_key, pin7_ent_bump) = aspis_pool::registry::pool_v1_verifier_entry_v2_address(
                    &REGISTRY, &sol_master, &PIN7_PROFILE, &PIN7_RELEASE,
                );
                let pin7_ent_bytes = encode_verifier_registry_entry_v2(&VerifierRegistryEntryV2 {
                    bump: pin7_ent_bump,
                    programdata_bump: ver_pd_bump,
                    status: VerifierEntryStatusV1::Active,
                    statement_version: POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
                    pool: sol_master.to_bytes(),
                    verifier_program: VERIFIER.to_bytes(),
                    profile_binding: PIN7_PROFILE,
                    release_binding: PIN7_RELEASE,
                    loader_program: loader.to_bytes(),
                    programdata_address: ver_pd.to_bytes(),
                    executable_hash: [0x5a; 32],
                    expected_upgrade_authority: [0; 32],
                    activation_slot: 0,
                    retirement_slot: POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT,
                    policy_binding: POLICY,
                })
                .unwrap();
                sc.set_account(addr(pin7_ent_key), Account { lamports: 10_000_000, data: pin7_ent_bytes.to_vec(), owner: addr(REGISTRY), executable: false, rent_epoch: 0 }).unwrap();
                let ix_pin7_bind = build_fg_wd_ix(PaymentPublic24::Withdrawal(pub_w), PIN7_PROFILE, PIN7_RELEASE, pin7_ent_key);
                let err = log.record_neg_multi("asq2_pin7_profile_release_binding_rejected", &mut sc, &[&payer], &[w_carrier_ix.clone(), ix_pin7_bind], &fg_prot)?;
                ensure!(
                    err.contains(&format!("{} invoke [2]", VERIFIER)),
                    "asq2_pin7_profile_release_binding_rejected must reach real verifier adapter and reject: {err}"
                );
            }"""
    anchor_pin4 = '                    "asq2_b3_pin4_profile_release_binding_rejected must reach real verifier adapter and reject: {err}"\n                );\n            }'
    s = ov.once(s, anchor_pin4, anchor_pin4 + pin7_iso_test, "negative PIN-7 binding isolation test")
    p.write_text(s)

    # 6. v2_pin6_forged.rs
    p = bins / "v2_pin6_forged.rs"
    s = replace_bindings(p.read_text(), "forged") + sk_decl
    s = s.replace("derive_owner_key_24(&", "pin8_owner(&")
    s = re.sub(
        r"PairInputNoteWitness24\s*\{\s*nullifier_key:",
        "PairInputNoteWitness24 {\n                auth_secret: SK,\n                nullifier_key:",
        s,
    )
    if 'std::env::var_os("SIM_SIGNER")' in s:
        i = s.index('        let path = std::env::var_os("SIM_SIGNER")')
        j = s.index("\n    })", i)
        s = s[:i] + "        solana_keypair::Keypair::new_from_array([91; 32])" + s[j:]
    p.write_text(s)

    print("harness_pin8: patched 6 bins + host negative hooks")


if __name__ == "__main__":
    install(Path(sys.argv[1]))
