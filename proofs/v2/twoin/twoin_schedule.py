#!/usr/bin/env python3
"""Two-input copy schedule for the V2-PIN-6 width-24 AIR (feasibility study, nothing deployed).

Reads the pinned 138-link schedule from `f5w24_copy.rs` in a prepared V2-PIN-6 source
tree, regenerates every derived table (GL, GPL, TAG, active masks) to check that the
generator below reproduces the pinned arrays exactly, then builds the schedule of a
two-input, two-output spend on a 128-block (2,048-row) trace and renders Rust sources
for the compute-unit benchmark.

usage: twoin_schedule.py SRC_TREE OUT_DIR
  SRC_TREE  prepared V2-PIN-6 tree (contains crates/aspis-statement/src/pool_v1/f5w24_copy.rs)
  OUT_DIR   receives copy_base.rs, copy_twoin.rs and schedule.json
"""
import json, re, sys
from pathlib import Path

LINK_RE = re.compile(
    r"CopyLink24 \{ tag: (\d+), wk: (\d+), wl: (\d+), p_row: (\d+), p_slot: (\d+), p_pat: (\d+), "
    r"p_gl: (\d+), p_gpl: (\d+), c_row: (\d+), c_slot: (\d+), c_pat: (\d+), c_gl: (\d+), c_gpl: (\d+) \}")
KEYS = ["tag", "wk", "wl", "p_row", "p_slot", "p_pat", "p_gl", "p_gpl", "c_row", "c_slot", "c_pat", "c_gl", "c_gpl"]
TAG_BASE = 0x4400_0000


def parse_links(text):
    return [dict(zip(KEYS, map(int, m.groups()))) for m in LINK_RE.finditer(text)]


def parse_arr(text, name):
    m = re.search(r"const %s: \[[^;]+; ?[^\]]*\] = \[([^\]]*)\];" % name, text)
    return [int(x) for x in m.group(1).split(",") if x.strip()]


def derive(links, nblocks):
    """Derived tables in the order used by f5w24_copy.rs."""
    gl_pairs = [set() for _ in range(4)]
    gpl_triples = [set() for _ in range(4)]
    for k in links:
        for g, row, pat in ((k["p_slot"], k["p_row"], k["p_pat"]), (2 + k["c_slot"], k["c_row"], k["c_pat"])):
            gl_pairs[g].add(row & 15)
            gpl_triples[g].add((pat, row & 15))
    gl_pairs = [sorted(s) for s in gl_pairs]
    gpl_triples = [sorted(s) for s in gpl_triples]
    gl_index, gl_groups, gl_locals, gl_offsets = {}, [], [], [0]
    for g in range(4):
        for loc in gl_pairs[g]:
            gl_index[(g, loc)] = len(gl_locals)
            gl_groups.append(g)
            gl_locals.append(loc)
        gl_offsets.append(len(gl_locals))
    gpl_index, gpl_pats, gpl_locs, gpl_offsets = {}, [], [], [0]
    for g in range(4):
        for pat, loc in gpl_triples[g]:
            gpl_index[(g, pat, loc)] = len(gpl_pats)
            gpl_pats.append(pat)
            gpl_locs.append(loc)
        gpl_offsets.append(len(gpl_pats))
    out = []
    tag_terms = {}
    for k in links:
        k = dict(k)
        pg, cg = k["p_slot"], 2 + k["c_slot"]
        k["p_gl"] = gl_index[(pg, k["p_row"] & 15)]
        k["c_gl"] = gl_index[(cg, k["c_row"] & 15)]
        k["p_gpl"] = gpl_index[(pg, k["p_pat"], k["p_row"] & 15)]
        k["c_gpl"] = gpl_index[(cg, k["c_pat"], k["c_row"] & 15)]
        out.append(k)
        tag_terms.setdefault(k["p_gl"], []).append((k["p_row"] >> 4, k["tag"]))
        tag_terms.setdefault(k["c_gl"], []).append((k["c_row"] >> 4, k["tag"]))
    tag_offsets, tag_blocks, tag_vals = [0], [], []
    for c in range(len(gl_locals)):
        for blk, tag in tag_terms.get(c, []):
            tag_blocks.append(blk)
            tag_vals.append(tag)
        tag_offsets.append(len(tag_blocks))
    masks = [0] * nblocks
    prod, cons = {}, {}
    for k in out:
        prod[k["p_row"]] = prod.get(k["p_row"], 0) + 1
        cons[k["c_row"]] = cons.get(k["c_row"], 0) + 1
    for row in set(prod) | set(cons):
        masks[row >> 4] |= 1 << (row & 15)
    return dict(links=out, gl_locals=gl_locals, gl_offsets=gl_offsets, gpl_pats=gpl_pats, gpl_locs=gpl_locs,
                gpl_offsets=gpl_offsets, tag_offsets=tag_offsets, tag_blocks=tag_blocks, tag_vals=tag_vals,
                masks=masks, n_gl=len(gl_locals), n_gpl=len(gpl_pats),
                max_prod=max(prod.values()), max_cons=max(cons.values()),
                active_rows=sum(bin(m).count("1") for m in masks))


# --- block plan -----------------------------------------------------------------------------
# Pinned 64-block layout (old) -> two-input 128-block layout (new). Input A and the outputs keep
# their roles; input B gets its own commitment, path, super-root and nullifier blocks and its own
# path-auxiliary blocks. The owner key block 0 is shared (one spending key per payment).
def block_maps():
    A = {0: 0, 1: 1, 2: 2}
    A.update({4 + i: 3 + i for i in range(21)})          # pair path levels 0..20: 4..24 -> 3..23
    A.update({54: 24, 55: 25, 56: 26})                   # super-root levels 21..23
    A.update({25: 27, 26: 28})                           # nullifier sponge
    A.update({29: 57, 32: 58, 27: 59, 28: 60, 30: 61, 31: 62, 33: 63})
    A.update({34 + i: 64 + i for i in range(20)})        # append path
    A.update({57 + i: 84 + i for i in range(6)})         # path auxiliary rows of input A
    A[63] = 96                                           # value and occupancy block
    B = {1: 29, 2: 30}
    B.update({4 + i: 31 + i for i in range(21)})
    B.update({54: 52, 55: 53, 56: 54})
    B.update({25: 55, 26: 56})
    B.update({57 + i: 90 + i for i in range(6)})
    B[63] = 97                                           # value row and occupancy of input B
    return A, B


def build_twoin(old_links):
    A, B = block_maps()
    mapA = lambda r: A[r >> 4] * 16 + (r & 15)
    mapB = lambda r: B[r >> 4] * 16 + (r & 15)
    L = [dict(k) for k in old_links]
    for k in L:  # re-home every pinned link into the new block numbering
        k["p_row"], k["c_row"] = mapA(k["p_row"]), mapA(k["c_row"])
    by_tag = {k["tag"]: i for i, k in enumerate(old_links)}
    T = lambda i: old_links[i]
    new = []

    def clone(i, p_from_B=True, c_from_B=True, p_row=None, c_row=None):
        k = dict(T(i))
        k["p_row"] = p_row if p_row is not None else (mapB(k["p_row"]) if p_from_B else mapA(k["p_row"]))
        k["c_row"] = c_row if c_row is not None else (mapB(k["c_row"]) if c_from_B else mapA(k["c_row"]))
        new.append(k)
        return k

    VB, S = 97 * 16 + 0, 97 * 16 + 2    # value of input B, sum row A+B
    # sponge carries of input B (commit 29->30, nullifier 55->56)
    clone(0); clone(1)
    # owner output / key reused from block 0; salts and value from B's own commitment blocks
    clone(4, p_from_B=False)                      # owner -> commit B
    clone(5, p_from_B=False)                      # key -> nullifier B
    clone(6); clone(7)                            # salt head/tail commit B -> nullifier B
    clone(8, c_row=VB)                            # value of B -> its value row
    # conservation: A + B enters the pinned chain through the sum row S
    k = dict(L[11]); k["tag"] = 0; k["p_row"] = S; k["p_slot"] = 0; k["p_pat"] = 8; L[11] = dict(L[11], p_row=S, p_pat=8, p_slot=0)
    vA = dict(T(11)); vA["p_row"] = mapA(vA["p_row"]); vA["c_row"] = S; vA["c_slot"] = 0; vA["c_pat"] = 6; new.append(vA)
    vB = dict(T(11)); vB["p_row"] = VB; vB["c_row"] = S; vB["c_slot"] = 1; vB["c_pat"] = 7; new.append(vB)
    # occupancy of input B (second commitment and selected side)
    clone(15, c_row=97 * 16 + 9)
    clone(16, p_row=mapB(old_links[16]["p_row"]), c_row=97 * 16 + 9)
    # membership: 24 levels x 3 links
    for i in range(60, 132):
        clone(i)
    allk = L + new
    # assign consecutive tags and fresh slots for the appended links
    pc, cc = {}, {}
    for k in L:
        pc[k["p_row"]] = max(pc.get(k["p_row"], 0), k["p_slot"] + 1)
        cc[k["c_row"]] = max(cc.get(k["c_row"], 0), k["c_slot"] + 1)
    nxt = TAG_BASE + len(old_links)
    for k in new:
        if k["p_row"] in pc and k["p_row"] != S and k["p_row"] != VB:
            k["p_slot"] = pc[k["p_row"]]
        if k["c_row"] in cc and k["c_row"] not in (S,):
            k["c_slot"] = cc[k["c_row"]]
        pc[k["p_row"]] = max(pc.get(k["p_row"], 0), k["p_slot"] + 1)
        cc[k["c_row"]] = max(cc.get(k["c_row"], 0), k["c_slot"] + 1)
        k["tag"] = nxt
        nxt += 1
    for i, k in enumerate(L):
        k["tag"] = TAG_BASE + i
    # S has two consumers (slots 0 and 1) and one producer; keep the chain link on slot 0
    return L + new


def fmt_arr(name, typ, vals, per=24):
    return "const %s: [%s; %d] = [%s];" % (name, typ, len(vals), ", ".join(map(str, vals)))


def render(text, d, nblocks, nco):
    """Substitute the derived tables into the pinned f5w24_copy.rs text."""
    links = d["links"]
    body = "pub const COPY_LINKS_24: [CopyLink24; COPY_LINKS_24_COUNT] = [\n" + "\n".join(
        "    CopyLink24 { tag: %d, wk: %d, wl: %d, p_row: %d, p_slot: %d, p_pat: %d, p_gl: %d, p_gpl: %d, "
        "c_row: %d, c_slot: %d, c_pat: %d, c_gl: %d, c_gpl: %d }," % tuple(k[x] for x in KEYS) for k in links) + "\n];"
    text = re.sub(r"pub const COPY_LINKS_24: \[CopyLink24; COPY_LINKS_24_COUNT\] = \[.*?\n\];", lambda m: body, text, flags=re.S)
    text = re.sub(r"pub const COPY_LINKS_24_COUNT: usize = \d+;", "pub const COPY_LINKS_24_COUNT: usize = %d;" % len(links), text)
    text = re.sub(r"pub const COPY_ACTIVE_ROWS_24_COUNT: usize = \d+;", "pub const COPY_ACTIVE_ROWS_24_COUNT: usize = %d;" % d["active_rows"], text)
    text = re.sub(r"pub const ACTIVE_ROW_MASKS_24: \[u16; 64\] = \[[^\]]*\];",
                  "pub const ACTIVE_ROW_MASKS_24: [u16; %d] = [%s];" % (nblocks, ", ".join(map(str, d["masks"]))), text)
    text = re.sub(r"const N_GL: usize = \d+;", "const N_GL: usize = %d;" % d["n_gl"], text)
    text = re.sub(r"const N_GPL: usize = \d+;", "const N_GPL: usize = %d;" % d["n_gpl"], text)
    text = re.sub(r"const N_SCRATCH: usize = \d+;", "const N_SCRATCH: usize = %d;" % (d["n_gl"] + d["n_gpl"]), text)
    for name, typ, key in (("GL_LOCALS", "u8", "gl_locals"), ("GL_OFFSETS", "usize", "gl_offsets"),
                           ("GPL_PATS", "u8", "gpl_pats"), ("GPL_LOCALS", "u8", "gpl_locs"),
                           ("GPL_OFFSETS", "usize", "gpl_offsets"), ("TAG_OFFSETS", "u16", "tag_offsets"),
                           ("TAG_BLOCKS", "u8", "tag_blocks"), ("TAG_VALS", "u32", "tag_vals")):
        text = re.sub(r"const %s: \[[^;]+; ?[^\]]*\] = \[[^\]]*\];" % name, lambda m: fmt_arr(name, typ, d[key]), text, count=1)
    return text


def selectors_and_active(text, d, nblocks):
    """Selector tensor over `nblocks` blocks, and an `active()` rebuilt from the active masks."""
    nbits = nblocks.bit_length() - 1
    text = text.replace("pub high: [QM31; 64],", "pub high: [QM31; %d]," % nblocks)
    text = text.replace("pub fn boxed_at_point(point: &[QM31; 10]) -> Box<Self> {\n        let high = Self::expand::<64>(&point[..6]);\n        let low = Self::expand::<16>(&point[6..]);",
                        "pub fn boxed_at_point(point: &[QM31; %d]) -> Box<Self> {\n        let high = Self::expand::<%d>(&point[..%d]);\n        let low = Self::expand::<16>(&point[%d..]);" % (nbits + 4, nblocks, nbits, nbits))
    groups = {}
    for b, m in enumerate(d["masks"]):
        if m:
            groups.setdefault(m, []).append(b)
    lines = ["    pub fn active(&self) -> QM31 {", "        let mut dot = DenseDot::new();"]
    for m, blocks in groups.items():
        lows = " + ".join("0") if False else None
        hi = "self.high[%d]" % blocks[0] + "".join(".add(self.high[%d])" % b for b in blocks[1:])
        bits = [i for i in range(16) if (m >> i) & 1]
        lo = "self.low[%d]" % bits[0] + "".join(".add(self.low[%d])" % i for i in bits[1:])
        lines.append("        dot.push(%s, %s);" % (hi, lo))
    lines += ["        dot.finish()", "    }"]
    text = re.sub(r"    pub fn active\(&self\) -> QM31 \{.*?\n    \}\n\}", "\n".join(lines) + "\n}", text, count=1, flags=re.S)
    return text


def to_bench_module(text):
    return (text.replace("use super::f5_field::*;", "use aspis_statement::pool_v1::f5_field::*;")
                .replace("use crate::poseidon24::POSEIDON24_WIDTH;", "use aspis_statement::poseidon24::POSEIDON24_WIDTH;"))


def main():
    src, out = Path(sys.argv[1]), Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    text = (src / "crates/aspis-statement/src/pool_v1/f5w24_copy.rs").read_text()
    old = parse_links(text)
    assert len(old) == 138
    d0 = derive(old, 64)
    # the generator must reproduce every pinned table exactly
    for k0, k1 in zip(old, d0["links"]):
        assert k0 == k1, (k0, k1)
    for name, key in (("GL_LOCALS", "gl_locals"), ("GL_OFFSETS", "gl_offsets"), ("GPL_PATS", "gpl_pats"),
                      ("GPL_LOCALS", "gpl_locs"), ("GPL_OFFSETS", "gpl_offsets"), ("TAG_OFFSETS", "tag_offsets"),
                      ("TAG_BLOCKS", "tag_blocks"), ("TAG_VALS", "tag_vals"), ("ACTIVE_ROW_MASKS_24", "masks")):
        assert parse_arr(text, name) == d0[key], name
    assert d0["active_rows"] == 213 and d0["n_gl"] == 29 and d0["n_gpl"] == 45
    print("pinned schedule reproduced: 138 links, %d active rows, N_GL=%d, N_GPL=%d, tag terms=%d, max producers/consumers per row %d/%d"
          % (d0["active_rows"], d0["n_gl"], d0["n_gpl"], len(d0["tag_blocks"]), d0["max_prod"], d0["max_cons"]))
    links = build_twoin(old)
    d1 = derive(links, 128)
    assert d1["max_prod"] <= 2 and d1["max_cons"] <= 2, (d1["max_prod"], d1["max_cons"])
    print("two-input schedule: %d links, %d active rows, N_GL=%d, N_GPL=%d, tag terms=%d, max producers/consumers per row %d/%d"
          % (len(links), d1["active_rows"], d1["n_gl"], d1["n_gpl"], len(d1["tag_blocks"]), d1["max_prod"], d1["max_cons"]))
    used = sorted({(r >> 4) for k in links for r in (k["p_row"], k["c_row"])})
    print("blocks touched by a link: %d of 128 (highest %d)" % (len(used), used[-1]))
    (out / "copy_base.rs").write_text(to_bench_module(text))
    t2 = selectors_and_active(render(text, d1, 128, 138), d1, 128)
    (out / "copy_twoin.rs").write_text(to_bench_module(t2))
    (out / "schedule.json").write_text(json.dumps(dict(
        pinned=dict(links=138, active_rows=d0["active_rows"], n_gl=d0["n_gl"], n_gpl=d0["n_gpl"], tag_terms=len(d0["tag_blocks"])),
        twoin=dict(links=len(links), active_rows=d1["active_rows"], n_gl=d1["n_gl"], n_gpl=d1["n_gpl"], tag_terms=len(d1["tag_blocks"]),
                   blocks_with_links=len(used), trace_rows=2048)), indent=2) + "\n")


if __name__ == "__main__":
    main()
