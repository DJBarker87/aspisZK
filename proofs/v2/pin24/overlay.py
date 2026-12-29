#!/usr/bin/env python3
"""V2-PIN-8 source overlay: port the NKSPLIT split nullifier key onto V2-PIN-7.

Applies cleanly to V2-PIN-7 reconstructed trees:
  - verifier-pool : src6  (Pool + Verifier + statement/probe crates, PIN-7 base)
  - sbf-n         : src6n (PIN-7 SBF-N tree)
  - prover        : src6pr (PIN-7 prover tree)
  - client-closure: R15+PIN-7 client tree closure crates (aspis-statement, aspis-r1-cost-probe, r1-cost-probe)
  - harness       : PIN-7 native LiteSVM harness tree

Circuit changes (exact NKSPLIT.md specification):
  - ak    = H(0x41530009, sk)                               (block 3)
  - owner = P(nk || ak || 0 || 0 || 0 || 0x41531007)[0:10]  (block 0)
  - nf    = H(0x41530002, nk || salt)                       (blocks 25, 26)
  - Copy link 139 (index 138, tag 0x4400008a): row 59 words 0..10 -> row 0 words 10..20
  - 215 active rows (809 inactive); S2 indices [0, 752] become active; D balance row 960
  - Transcript DOMAIN_TAG = b"v2-f5h-a2t-gaff-b21-q21-nk1"

Versioning:
  - Pool program (programs/aspis-pool/) is untouched (master v5, stored bump, expiry, settlement).
  - Verifier adapter (r1_pool_adapter_w24.rs) keeps all logic/entry points unchanged, updating
    only PROFILE_BINDING and RELEASE_BINDING to deterministic V2-PIN-8 SHA-256 digests.
  - PairInputNoteWitness24 adds `auth_secret: Digest24`.
"""
from __future__ import annotations

from hashlib import sha256
from pathlib import Path
import inspect
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from pin5 import sentinel_v2_pin5 as gen

# Deterministic V2-PIN-8 bindings (isolated from V2-PIN-1..7).
PIN8_UNSALTED_PROFILE = sha256(b"aspis:v2-pin8:nksplit:f5w24:unsalted:profile-binding:v8").digest()
PIN8_UNSALTED_RELEASE = sha256(b"aspis:v2-pin8:nksplit:f5w24:unsalted:release-binding:v8").digest()
PIN8_SALTED_PROFILE = sha256(b"aspis:v2-pin8:nksplit:f5w24:profile-binding:v8").digest()
PIN8_SALTED_RELEASE = sha256(b"aspis:v2-pin8:nksplit:f5w24:release-binding:v8").digest()
PIN8_DEPLOYMENT_DOMAIN = sha256(b"aspis:v2-pin8:nksplit:deployment-domain:v8").digest()

# PIN-5..7 bindings (exact text replaced in r1_pool_adapter_w24.rs).
PIN5_UNSALTED_PROFILE, PIN5_UNSALTED_RELEASE, PIN5_SALTED_PROFILE, PIN5_SALTED_RELEASE = gen.pin5_bindings()


def once(s: str, old: str, new: str, label: str = "pin8") -> str:
    return gen.rep_once(s, old, new, label)


def fmt_u8_32(b: bytes) -> str:
    assert len(b) == 32
    r1 = ", ".join(f"0x{x:02x}" for x in b[:16])
    r2 = ", ".join(f"0x{x:02x}" for x in b[16:])
    return f"[\n    {r1},\n    {r2},\n]"


def schedule():
    """Extend the pinned 138-link schedule with row 59 words 0..10 -> row 0 words 10..20."""
    src = inspect.getsource(gen.build_copy_schedule_24_pin5)
    src = once(
        src,
        "assert len(raw) == 138",
        "add(0, 0, 59, 1, 0, 3)\n    assert len(raw) == 139",
        "schedule link 139",
    )
    src = once(src, "active_count == 213", "active_count == 215", "schedule active count")
    ns = {}
    exec(src, ns)
    sc = ns[gen.build_copy_schedule_24_pin5.__name__]()
    old = gen.build_copy_schedule_24_pin5()
    assert sc["links"][:-1] == old["links"]
    assert sc["links"][-1] == (0x4400_0000 + 138, 0, 0, 59, 0, 1, 0, 0, 3)
    assert sc["gl_index"] == old["gl_index"] and sc["gpl_index"] == old["gpl_index"]

    def active(x, j):
        r = gen.s2_row(j)
        return (x["active_masks"][r // 16] >> (r % 16)) & 1

    assert [j for j in range(1024) if active(sc, j) != active(old, j)] == [0, 752]
    return sc


def patch_terminal(s: str) -> str:
    # Block 3 becomes the authentication hash H(AUTH_DOMAIN, sk);
    # Block 0 becomes P(nk || ak || 0 || 0 || 0 || OWNER_TWEAK)[0:10], with ak in lanes 10..20
    # copied from row 59 (link 139) and nk absorbed into lanes 0..10.
    s = once(s, "let first_common = sel.high[0]", "let first_common = sel.high[3]", "term first_common")
    s = once(s, "sel.high[3],\n            sel.high[32]", "QM31::ZERO,\n            sel.high[32]", "term zero_perm")
    s = once(s, "sel.high[3]\n                .add(sel.high[27])", "sel.high[27]", "term zero_absorb")
    s = once(
        s,
        "let node_init_sel = p_low0.mul(nodes);",
        "let owner_init = p_low0.mul(sel.high[0]);\n    let node_init_sel = p_low0.mul(nodes);",
        "term owner_init",
    )
    s = once(
        s,
        "full_init_sel.add(node_init_sel)",
        "full_init_sel.add(node_init_sel).add(owner_init)",
        "term full_init_sel",
    )
    s = once(s, "let domain = sel.high[0]", "let domain = sel.high[3]", "term domain")
    s = once(
        s,
        ".mul_m31(DOMAIN_OWNER_KEY)",
        ".mul_m31(crate::poseidon24::AUTH_DOMAIN)",
        "term auth_domain",
    )
    s = once(s, "let length = sel.high[0]", "let length = sel.high[3]", "term length")
    s = once(
        s,
        ".add(pair_leaf_init);",
        ".add(pair_leaf_init)\n        .add(owner_init.mul_m31(crate::poseidon24::OWNER_TWEAK));",
        "term owner_tweak",
    )
    s = once(
        s,
        "chunk_ten = sel.high[0].add(nodes)",
        "chunk_ten = sel.high[0].add(sel.high[3]).add(nodes)",
        "term chunk_ten",
    )
    return s


POSEIDON24_SPLIT = """
/// Domain separator for split-key authentication digest `ak = H(AUTH_DOMAIN, sk)` (V2-PIN-8).
pub const AUTH_DOMAIN: M31 = M31(0x4153_0009);
/// Compression tweak for split-key owner `owner = P(nk || ak || 0 || 0 || 0 || OWNER_TWEAK)[0..10]` (V2-PIN-8).
pub const OWNER_TWEAK: M31 = M31(0x4153_1007);

/// Derive the 10-limb authentication digest `ak = H(AUTH_DOMAIN, sk)` (Aeneas-translatable).
pub fn derive_auth_key_24(auth_secret: &Digest24) -> Digest24 {
    hash_fields_24(AUTH_DOMAIN, auth_secret)
}

/// Derive the 10-limb split-key owner `P(nk || ak || 0 || 0 || 0 || OWNER_TWEAK)[0..10]` (Aeneas-translatable).
pub fn split_owner(ak: &Digest24, nk: &Digest24) -> Digest24 {
    let mut state = [M31::ZERO; 24];
    state[..10].copy_from_slice(nk);
    state[10..20].copy_from_slice(ak);
    state[23] = OWNER_TWEAK;
    permute24(&mut state);
    [
        state[0], state[1], state[2], state[3], state[4],
        state[5], state[6], state[7], state[8], state[9],
    ]
}
"""

TRACE_SPLIT = """    if !crate::poseidon24::digest24_canonical(&input.auth_secret)
        || !crate::poseidon24::digest24_canonical(&input.nullifier_key)
    {
        return Err(());
    }
    let ak = write_sponge_24(trace, 3, crate::poseidon24::AUTH_DOMAIN, &input.auth_secret);
    let mut pre = [M31::ZERO; 24];
    pre[10..20].copy_from_slice(&ak);
    pre[23] = crate::poseidon24::OWNER_TWEAK;
    let mut absorb = [M31::ZERO; POSEIDON24_RATE];
    absorb[..10].copy_from_slice(&input.nullifier_key);
    let out = write_permutation_24(trace, 0, pre, absorb);
    let owner: Digest24 = [
        out[0], out[1], out[2], out[3], out[4],
        out[5], out[6], out[7], out[8], out[9],
    ];
"""


def patch_adapter_bindings(root: Path) -> Path | None:
    p = root / "programs/r1-cost-probe/src/r1_pool_adapter_w24.rs"
    if not p.is_file():
        return None
    s = p.read_text()
    old_block = (
        "// V2-PIN-5 candidate Option B3 deployment bindings (isolated from V2-PIN-1..4).\n"
        '#[cfg(not(feature = "private-leaf-salts"))]\n'
        f"const PROFILE_BINDING: [u8; 32] = {fmt_u8_32(PIN5_UNSALTED_PROFILE)};\n"
        '#[cfg(not(feature = "private-leaf-salts"))]\n'
        f"const RELEASE_BINDING: [u8; 32] = {fmt_u8_32(PIN5_UNSALTED_RELEASE)};\n"
        '#[cfg(feature = "private-leaf-salts")]\n'
        f"const PROFILE_BINDING: [u8; 32] = {fmt_u8_32(PIN5_SALTED_PROFILE)};\n"
        '#[cfg(feature = "private-leaf-salts")]\n'
        f"const RELEASE_BINDING: [u8; 32] = {fmt_u8_32(PIN5_SALTED_RELEASE)};"
    )
    new_block = (
        "// V2-PIN-8 split nullifier key deployment bindings (isolated from V2-PIN-1..7).\n"
        '#[cfg(not(feature = "private-leaf-salts"))]\n'
        f"const PROFILE_BINDING: [u8; 32] = {fmt_u8_32(PIN8_UNSALTED_PROFILE)};\n"
        '#[cfg(not(feature = "private-leaf-salts"))]\n'
        f"const RELEASE_BINDING: [u8; 32] = {fmt_u8_32(PIN8_UNSALTED_RELEASE)};\n"
        '#[cfg(feature = "private-leaf-salts")]\n'
        f"const PROFILE_BINDING: [u8; 32] = {fmt_u8_32(PIN8_SALTED_PROFILE)};\n"
        '#[cfg(feature = "private-leaf-salts")]\n'
        f"const RELEASE_BINDING: [u8; 32] = {fmt_u8_32(PIN8_SALTED_RELEASE)};"
    )
    p.write_text(once(s, old_block, new_block, "r1_pool_adapter_w24 PIN-8 bindings"))
    return p


def patch_client_wallet_prover(root: Path) -> Path | None:
    p = root / "crates/aspis-r1-cost-probe/src/f5w24_prover.rs"
    if not p.is_file():
        return None
    s = p.read_text()
    if "pub mod client_wallet {" not in s:
        return None
    s = once(
        s,
        "pub fn prepare_24(\n"
        "    anchor_leaves: &Forest, ckpt: &PairForestCheckpoint24, ckpt_seq: u64,\n"
        "    input_lane: usize, leaf_idx: usize, selected_second: bool,\n"
        "    nk: Digest24, in_val: u32, salt: Digest24,\n"
        "    master: [u8; 32], domain: [u8; 32], live_lane: &PairForestLaneState24,\n"
        ") -> Result<(PairInputNoteWitness24, PairLiveSnapshot24), ()> {",
        "pub fn prepare_24(\n"
        "    anchor_leaves: &Forest, ckpt: &PairForestCheckpoint24, ckpt_seq: u64,\n"
        "    input_lane: usize, leaf_idx: usize, selected_second: bool,\n"
        "    auth_secret: Digest24, nk: Digest24, in_val: u32, salt: Digest24,\n"
        "    master: [u8; 32], domain: [u8; 32], live_lane: &PairForestLaneState24,\n"
        ") -> Result<(PairInputNoteWitness24, PairLiveSnapshot24), ()> {",
        "client_wallet prepare_24 sig",
    )
    s = once(
        s,
        "    let input_w = PairInputNoteWitness24 {\n"
        "        nullifier_key: nk,",
        "    let input_w = PairInputNoteWitness24 {\n"
        "        auth_secret,\n"
        "        nullifier_key: nk,",
        "client_wallet prepare_24 literal",
    )
    s = once(
        s,
        "pub fn owner_matches(nk: &Digest24, owner: Digest24) -> bool {\n"
        "    derive_owner_key_24(nk) == owner\n"
        "}",
        "pub fn owner_matches(auth_secret: &Digest24, nk: &Digest24, owner: Digest24) -> bool {\n"
        "    let ak = derive_auth_key_24(auth_secret);\n"
        "    split_owner(&ak, nk) == owner\n"
        "}",
        "client_wallet owner_matches",
    )
    p.write_text(s)
    return p


def patch_examples(root: Path) -> list[Path]:
    ex_dir = root / "crates/aspis-r1-cost-probe/examples"
    changed = []
    if not ex_dir.is_dir():
        return changed
    for p in sorted(ex_dir.glob("*.rs")):
        s = p.read_text()
        if "PairInputNoteWitness24" not in s:
            continue
        t = s
        if "derive_owner_key_24(" in t:
            t = t.replace(
                "derive_owner_key_24",
                "derive_auth_key_24, split_owner",
            )
            t = re.sub(
                r"derive_auth_key_24, split_owner\(&([a-zA-Z0-9_]+)\)",
                r"split_owner(&derive_auth_key_24(&\1), &\1)",
                t,
            )
        t = re.sub(
            r"PairInputNoteWitness24\s*\{\s*nullifier_key:\s*([a-zA-Z0-9_.]+),",
            r"PairInputNoteWitness24 {\n        auth_secret: \1,\n        nullifier_key: \1,",
            t,
        )
        if t != s:
            p.write_text(t)
            changed.append(p)
    return changed


def apply(root: Path, mode: str) -> list[Path]:
    assert mode in ("verifier-pool", "sbf-n", "prover", "client-closure", "harness")
    st = root / "crates/aspis-statement/src"
    pool = st / "pool_v1"
    probe = root / "crates/aspis-r1-cost-probe/src"

    changed: list[Path] = []

    copy = pool / "f5w24_copy.rs"
    assert copy.read_text() == gen.render_f5w24_copy_rs_pin5(gen.build_copy_schedule_24_pin5()), (
        "f5w24_copy.rs does not match PIN-5..7 baseline"
    )
    sc = schedule()
    body = gen.render_f5w24_copy_rs_pin5(sc)
    copy.write_text(
        body.replace("138-link", "139-link")
        .replace("= 213,", "= 215,")
        .replace("`V2-PIN-5` Option B3", "V2-PIN-8 split owner")
    )
    changed.append(copy)

    gen.patch_weights(root, sc["active_masks"])
    changed.append(probe / "f5w24_weights.rs")

    term = pool / "f5w24_terminal.rs"
    term.write_text(patch_terminal(term.read_text()))
    changed.append(term)

    pos = st / "poseidon24.rs"
    pos.write_text(pos.read_text() + POSEIDON24_SPLIT)
    changed.append(pos)

    fmt = probe / "f5w24_format.rs"
    fmt.write_text(once(fmt.read_text(), "b21-q21-fg5", "b21-q21-nk1", "DOMAIN_TAG"))
    changed.append(fmt)

    # Witness + trace + rank
    types = pool / "f5w24_types.rs"
    sig = "pub struct PairInputNoteWitness24 {"
    types.write_text(once(types.read_text(), sig, sig + "\n    pub auth_secret: Digest24,", "PairInputNoteWitness24"))
    changed.append(types)

    trace = pool / "f5w24_trace.rs"
    ts = trace.read_text()
    start = ts.index("    let owner = write_sponge_24(trace, 0,")
    end = ts.index("    if input.selected_second", start)
    ts = ts[:start] + TRACE_SPLIT + ts[ts.index("    let inp =", start) : ts.index("    // Block 3", start)] + ts[end:]
    trace.write_text(ts)
    changed.append(trace)

    rank = probe / "f5w24_rank.rs"
    if rank.is_file():
        rs = rank.read_text().replace("1,622 and 426", "1,618 and 430")
        if "count(), 213" in rs:
            rs = once(rs, "count(), 213", "count(), 215", "rank active count (host)")
        else:
            rs = once(rs, "na == 213", "na == 215", "rank active count (prover)")
        rank.write_text(rs)
        changed.append(rank)

    # Adapter bindings (for verifier-pool, sbf-n, client-closure, harness)
    if mode in ("verifier-pool", "sbf-n", "client-closure", "harness"):
        ad = patch_adapter_bindings(root)
        if ad is not None:
            changed.append(ad)

    # Client-wallet prover helpers (when present)
    if mode in ("client-closure", "prover"):
        cw = patch_client_wallet_prover(root)
        if cw is not None:
            changed.append(cw)
        changed.extend(patch_examples(root))

    for path in changed:
        print(sha256(path.read_bytes()).hexdigest(), "", path.relative_to(root).as_posix())
    return changed


if __name__ == "__main__":
    if len(sys.argv) != 3:
        print("usage: overlay.py TREE {verifier-pool,sbf-n,prover,client-closure,harness}", file=sys.stderr)
        raise SystemExit(2)
    apply(Path(sys.argv[1]), sys.argv[2])
