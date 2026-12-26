"""Apply once to a private PIN-6 N verifier, PIN-6 harness or R13 client tree."""
from hashlib import sha256
from pathlib import Path
import inspect
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from pin5 import sentinel_v2_pin5 as gen


def once(s, a, b):
    return gen.rep_once(s, a, b, "split key")


def schedule():
    # Extend the pinned allocator before it assigns slots and compresses selectors.
    src = inspect.getsource(gen.build_copy_schedule_24_pin5)
    src = once(src, "assert len(raw) == 138", """add(0, 0, 59, 1, 0, 3)
    assert len(raw) == 139""")
    src = once(src, "active_count == 213", "active_count == 215")
    ns = {}
    exec(src, ns)
    sc = ns[gen.build_copy_schedule_24_pin5.__name__]()
    old = gen.build_copy_schedule_24_pin5()
    assert sc["links"][:-1] == old["links"]
    assert sc["links"][-1][1:] == (0, 0, 59, 0, 1, 0, 0, 3)
    assert sc["gl_index"] == old["gl_index"] and sc["gpl_index"] == old["gpl_index"]
    def active(x, j):
        r = gen.s2_row(j)
        return (x["active_masks"][r // 16] >> (r % 16)) & 1
    assert [j for j in range(1024) if active(sc,j) != active(old,j)] == [0,752]
    return sc


def terminal(s):
    # Initial lanes 0..9 and 20..23 include both blocks. Lanes 10..19
    # belong to the copy constraint at block 0, to the sponge at block 3.
    s = once(s, "let first_common = sel.high[0]", "let first_common = sel.high[3]")
    s = once(s, "sel.high[3],\n            sel.high[32]", "QM31::ZERO,\n            sel.high[32]")
    s = once(s, "sel.high[3]\n                .add(sel.high[27])", "sel.high[27]")
    s = once(s, "let node_init_sel = p_low0.mul(nodes);",
             """let owner_init = p_low0.mul(sel.high[0]);
    let node_init_sel = p_low0.mul(nodes);""")
    s = once(s, "full_init_sel.add(node_init_sel)", "full_init_sel.add(node_init_sel).add(owner_init)")
    s = once(s, "let domain = sel.high[0]", "let domain = sel.high[3]")
    s = once(s, ".mul_m31(DOMAIN_OWNER_KEY)", ".mul_m31(crate::poseidon24::AUTH_DOMAIN)")
    s = once(s, "let length = sel.high[0]", "let length = sel.high[3]")
    s = once(s, ".add(pair_leaf_init);", """.add(pair_leaf_init)
        .add(owner_init.mul_m31(crate::poseidon24::OWNER_TWEAK));""")
    return once(s, "chunk_ten = sel.high[0].add(nodes)", "chunk_ten = sel.high[0].add(sel.high[3]).add(nodes)")


OWNER = """
pub const AUTH_DOMAIN: M31 = M31(0x4153_0009);
pub const OWNER_TWEAK: M31 = M31(0x4153_1007);

pub fn split_owner(ak: &Digest24, nk: &Digest24) -> Digest24 {
    let mut state = [M31::ZERO; 24];
    state[..10].copy_from_slice(nk);
    state[10..20].copy_from_slice(ak);
    state[23] = OWNER_TWEAK;
    permute24(&mut state);
    state[..10].try_into().unwrap()
}
"""
TRACE = """    if !crate::poseidon24::digest24_canonical(&input.auth_secret)
        || !crate::poseidon24::digest24_canonical(&input.nullifier_key) { return Err(()); }
    let ak = write_sponge_24(trace, 3, crate::poseidon24::AUTH_DOMAIN, &input.auth_secret);
    let mut pre = [M31::ZERO; 24];
    pre[10..20].copy_from_slice(&ak);
    pre[23] = crate::poseidon24::OWNER_TWEAK;
    let mut absorb = [M31::ZERO; POSEIDON24_RATE];
    absorb[..10].copy_from_slice(&input.nullifier_key);
    let out = write_permutation_24(trace, 0, pre, absorb);
    let owner: Digest24 = out[..10].try_into().unwrap();
"""


def apply(root, mode):
    assert mode in ("sbf", "harness", "client")
    st = root / "crates/aspis-statement/src"
    pool = st / "pool_v1"
    probe = root / "crates/aspis-r1-cost-probe/src"
    copy = pool / "f5w24_copy.rs"
    assert copy.read_text() == gen.render_f5w24_copy_rs_pin5(gen.build_copy_schedule_24_pin5())
    sc = schedule()
    body = gen.render_f5w24_copy_rs_pin5(sc)
    copy.write_text(body.replace("138-link","139-link").replace("= 213,", "= 215,")
                    .replace("`V2-PIN-5` Option B3", "split owner"))
    gen.patch_weights(root, sc["active_masks"])
    t = pool / "f5w24_terminal.rs"
    t.write_text(terminal(t.read_text()))
    p = st / "poseidon24.rs"
    p.write_text(p.read_text() + OWNER)
    f = probe / "f5w24_format.rs"
    f.write_text(once(f.read_text(), "b21-q21-fg5", "b21-q21-nk1"))
    if mode != "sbf":
        types = pool / "f5w24_types.rs"
        sig = "pub struct PairInputNoteWitness24 {"
        types.write_text(once(types.read_text(), sig, sig + "\n    pub auth_secret: Digest24,"))
        trace = pool / "f5w24_trace.rs"
        s = trace.read_text()
        start = s.index("    let owner = write_sponge_24(trace, 0,")
        end = s.index("    if input.selected_second", start)
        s = s[:start] + TRACE + s[s.index("    let inp =",start):s.index("    // Block 3",start)] + s[end:]
        trace.write_text(s)
        r = probe / "f5w24_rank.rs"
        s = r.read_text().replace("1,622 and 426", "1,618 and 430")
        old = "count(), 213" if mode == "harness" else "na == 213"
        r.write_text(once(s, old, old.replace("213","215")))
    if mode == "client":
        from browser import install
        install(root)
    if mode == "harness":
        from matrix import install
        install(root)
    for path in (copy, t, probe / "f5w24_weights.rs", f, p):
        print(sha256(path.read_bytes()).hexdigest(), path.relative_to(root))


if __name__ == "__main__":
    apply(Path(sys.argv[1]), sys.argv[2])
