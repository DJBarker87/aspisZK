"""Reconstruct the linked PIN-5 withdrawal from the ordered extract6 recording."""
import argparse
import csv
import hashlib
import mmap
from pathlib import Path
import struct
import sys

if not __debug__:
    raise RuntimeError("run with assertions enabled")
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "prover-refine5"))
import transfer6 as t
from extract6.generate import queries

rd, tw, P = t.rd, t.tw, t.P
N = 1 << 21
sha = rd.sha256
le = lambda x: struct.pack("<I", x)


def free(r, c):
    b, i = divmod(r, 16)
    if c >= 24:
        return not (b < 57 and 2 <= i <= 5)
    if b < 57:
        return i >= 13
    if b < 63:
        return c >= [0, 11, 20, 0][i % 4]
    return c >= [11, 11, 11, 11, 11, 11, 19, 16, 11, 13, 12, 4, 11, 0, 11, 0][i]


def draws(records, pub, c1, c2):
    it = iter(records)

    def ask(k):
        actual, d = next(it)
        assert k == actual and sha(k) == d
        return d

    prefix = b"UNPROVED:V2:F5W24:"
    seed_pub = bytes([1])*32 + pub + b"\x02"
    stmt = ask(pub)
    nonce = ask(prefix + b"fixture-mask-nonce" + seed_pub)
    ctx = b"\x01" + stmt + nonce + struct.pack("<QQ", 16176607819465603950, 7232783193508744014)
    binding = ask(prefix + b"PRIVATE-ATTEMPT" + pub + b"\x02" + ctx)
    entropy = ask(prefix + b"fixture-field-entropy" + seed_pub)
    secret = ask(prefix + b"fixture-leaf-seed" + seed_pub)
    assert all(x != bytes(32) for x in (nonce, entropy, secret))
    state = b"aspis:state-only:"
    mask = ask(state + b"private-mask-seed:v1" + binding + ctx + entropy)
    words = []
    for i in range(2669):
        d = ask(state + b"private-mask-expand:v1" + mask + struct.pack("<Q", i))
        words.extend(v & P for v in rd.read_words(d))
    assert all(v < P for v in words[:21345])
    ask(state + b"pool-v1:source-seed:v1" + binding + ctx + entropy)
    desc = (b"profile=pool-v1-tag73;generators=H26,G27,D28;factorD=0;rows=1024;"
            b"c1=16;selected=28;theta=29;queries=16;first-cap=203")

    def salt(tag):
        a = ask(state + b"pool-v1:private-attempt-binding:v1" + binding + ctx + desc)
        return ask(state + b"private-leaf-salt:v1" + a + nonce + bytes([tag]) + le(0) + secret)

    noise, helper = salt(126), salt(127)
    cols = [[c1[tw._s2_row(r)][c] for r in range(1024)] for c in range(27)]
    count = 0
    for c, col in enumerate(cols):
        for r in range(1023):
            if free(r, c):
                d = ask(prefix + b"TRACE-NOISE" + noise + struct.pack("<Q", count))
                w = next(v & P for v in rd.read_words(d) if v & P != P)
                assert w == col[r]
                count += 1
        assert sum(x for r, x in enumerate(col) if tw.pin3_inactive(r)) % P == 0
    assert count == 8246
    for j, domain in enumerate((prefix + b"MASK-D", b"UNPROVED:V2:F5H:H1-PAD", b"UNPROVED:V2:F5H:H2-PAD")):
        key = ask(domain + helper + ctx)
        col = []
        for r in range(1024):
            d = ask(key + le(r))
            assert rd.digest_to_int(d) < (1 << 256) // P**5 * P**5
            col.append(rd.reduce_f5(d))
        # D balances the first spare inactive coefficient. Both helpers balance the last inactive row.
        fix = next(tw._s2_row(k) for k in range(1024)
                   if not ((64 <= k < 320 or 960 <= k) and k % 16 < 14)
                   and tw.pin3_inactive(tw._s2_row(k))) if j == 0 else 1023
        col[fix] = rd.f_sub(col[fix], tw.f_sum([x for r, x in enumerate(col) if tw.pin3_inactive(r)]))
        for r, v in enumerate(col):
            k = tw._s2_row(r)
            if j == 0:
                assert v == tuple(c1[k][27:])
            elif tw.pin3_inactive(r):
                assert v == tuple(c2[k][5*(j-1):5*j])
    root = salt(125)
    salts = [ask(prefix + b"LEAF-SALTS" + root + ctx + bytes([tag])) for tag in (113, 241, 114)]
    assert next(it, None) is None
    print("Seed expansion", len(records), "calls, 21345 legacy words, 8246 base draws, 3072 quintic draws")
    print("Occupancy, selected second, input and output lane 22", cols[0][1017], cols[1][1017],
          cols[22][64], cols[22][528])
    assert [cols[0][1017], cols[1][1017], cols[22][64], cols[22][528]] == [1, 1, 1, 0]
    assert cols[23][64] == cols[23][528] == 0x41531006
    return salts, cols


class Heap:
    """Address the codec's groups of 256 leaves and the 8192 subtree roots."""
    def __init__(self, raw, start, width, group):
        self.raw, self.start = raw, start
        self.stride, self.group = width + 142, group
        self.span = group * self.stride + group // 256 * 255 * 102
        self.end = start + N // group * self.span + (N // 256 - 1) * 102

    def record(self, off):
        n, = struct.unpack_from("<I", self.raw, off)
        k = self.raw[off+4:off+4+n]
        d = self.raw[off+4+n:off+36+n]
        assert sha(k) == d
        return k, d

    def leaf(self, i):
        g, j = divmod(i, self.group)
        return self.record(self.start + g*self.span + j*self.stride + 72)[0]

    def node(self, level, index):
        if level <= 8:
            group, block = divmod(index << level, self.group)
            off = self.start + group*self.span + self.group*self.stride
            pos = block // 256 * 255 + 256 - (512 >> level) + index % (256 >> level)
        else:
            off = self.start + N // self.group*self.span
            pos = N // 256 - (2*N >> level) + index
        k, d = self.record(off + 102*pos)
        assert k[:2] == b"\x52\x02" and len(k) == 66
        return k, d

    def pad(self, locations, capacity):
        active = set(locations)
        missing = []
        for level in range(21):
            for j in sorted({x ^ 1 for x in active} - active):
                k, _ = self.node(level+1, j//2)
                offset = 2+32*(j%2)
                missing.append(k[offset:offset+32])
            active = {x//2 for x in active}
        assert len(missing) <= capacity
        print("Sibling digests", len(missing), "capacity", capacity)
        return b"".join(missing).ljust(32*capacity, b"\0")


def wire(raw, entry, f, salts):
    assert len(raw) == int(entry["raw_bytes"]) and hashlib.sha256(raw).hexdigest() == entry["raw_sha256"]
    packed = (ROOT/"extract6/withdrawal.roq").read_bytes()
    off = pos = 0
    heaps, events = [], []
    for width, group, salt in zip([512, 160, 160], [1024, 1024, 256], salts, strict=True):
        n, = struct.unpack_from("<I", packed, pos)
        pos += 4
        assert raw[off:off+n] == packed[pos:pos+n]
        events.extend(queries(raw[off:off+n]))
        off += n
        tree = Heap(raw, off, width, group)
        assert tree.record(off)[0] == salt + le(0)
        pos += n + 256*(width+142)
        assert tree.node(21, 0)[1] == packed[pos:pos+32]
        pos += 32
        off = tree.end
        heaps.append(tree)
    assert raw[off:] == packed[pos:]
    events.extend(queries(raw[off:]))
    # Index first occurrences, since the prover replays the padded prefix.
    expected = [(q["key"], q["digest"]) for q in f["trans_qs"]]
    wanted = set(expected)
    transcript = list(dict.fromkeys(q for q in events if q in wanted))
    assert transcript == expected and len(transcript) == 190
    keys = {r: transcript[i][0] for r, i in f["row_abs_idx"].items()}
    indices = []
    for i in f["row_squeeze_idx"][34]:
        for w in rd.read_words(transcript[i][1]):
            if w % N not in indices and len(indices) < 21:
                indices.append(w % N)
    assert indices == f["ord"]
    out = bytearray(b"ASPIS5F5\x02" + bytes(7) + heaps[0].node(21, 0)[1])
    for r in range(28):
        out.extend(keys[r][34:])
    for r in range(30, 35):
        out.extend(keys[r][38:])
    assert len(out) == 12952
    for i in indices:
        a, b, c = [h.leaf(j)[2:] for h, j in zip(heaps, (i, i, i//4), strict=True)]
        out.extend(a[:512] + b[:160] + a[512:] + b[160:] + c)
    for h, scale, cap in zip(heaps, (1, 1, 4), (347, 347, 307), strict=True):
        out.extend(h.pad([i//scale for i in indices], cap))
    assert len(out) == 64472
    replay = rd.replay_fixture(f["stem"], {f["stem"]+".statement.bin": f["pub_bytes"],
        f["stem"]+".proof.bin": bytes(out)+bytes(900)}, recompute_hints=True)
    tail, state, result = t.suffix(replay)
    assert tail[:480] == b"".join(keys[r][38:] for r in range(50, 56))
    assert state == f["final_state"] and result == f["final_steps"][-1]
    out.extend(tail)
    assert out == f["proof_bytes"]
    print("Full recording", len(raw), entry["raw_sha256"])
    print("Reconstructed wire", len(out), sha(out).hex())


def load():
    with (ROOT/"extract6/logs.tsv").open() as src:
        m = next(r for r in csv.DictReader(src, delimiter="\t") if r["payment"] == "withdrawal")
    f = rd.replay_fixture(rd.WITHDRAWAL_STEM, rd.load_verified_fixtures())
    log = t.projection(m, f)
    coeff = []
    for i, (tag, width) in enumerate([(113, 32), (241, 10)]):
        start = next(j for j, (k, _) in enumerate(log) if k[:2] == bytes([16, tag]) and len(k) == 16*width+34)
        coeff.append(t.coefficients(t.authenticated(log, start, f["merkle_trees"][i]["root"]), tag, width))
    packed = (ROOT/"extract6/withdrawal.roq").read_bytes()
    n, = struct.unpack_from("<I", packed)
    salts, cols = draws(list(queries(packed[4:4+n])), f["pub_bytes"], *coeff)
    return m, f, salts, cols, coeff


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("recording", type=Path)
    args = parser.parse_args()
    entry, fixture, salts, cols, coeff = load()
    with args.recording.open("rb") as src, mmap.mmap(src.fileno(), 0, access=mmap.ACCESS_READ) as raw:
        wire(raw, entry, fixture, salts)
    tw.compute_terminal_witness(fixture)
    t.check_cube(fixture, *coeff)
