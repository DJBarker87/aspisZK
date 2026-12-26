"""Read-only PIN-5 layout study and synthetic full-viewing-key vectors."""
import hashlib
import hmac
from fractions import Fraction as R
from math import comb, log2
from pathlib import Path
from statistics import median
from struct import pack, unpack
import sys
from time import perf_counter

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
from f5w24_statement import P, PLONKY3_KAT_24, py_permute_24
from pin5 import zk128_pin5 as pin
from pin5.sentinel_v2_pin5 import build_copy_schedule_24_pin5

AUTH, OWNER = 0x41530009, 0x41531007
NF, NOTE, DEPOSIT, CHANGE, RECIPIENT = 0x41530002, 0x41530003, 0x41530006, 0x41530007, 0x41530008
LABEL = b"aspis:v2:split:1"


def sponge(domain, fields):
    st = [0]*14 + [domain, len(fields)] + [0]*8
    for offset in range(0, len(fields), 14):
        for j, word in enumerate(fields[offset:offset+14]):
            st[j] = (st[j] + word) % P
        st = py_permute_24(st)
    return st


def encode(words):
    assert len(words) == 10 and all(0 <= w < P for w in words)
    return pack("<10I", *words)


def expand(prk, info):
    return hmac.digest(prk, LABEL + info + b"\x01", "sha256")


def identity(seed):
    words = []
    for i in range(2**32):
        data = b"aspis:v2:identity-nullifier-key:w24:v1" + pack("<I", i) + seed
        block = unpack("<8I", hashlib.sha256(data).digest())
        words.extend(w & P for w in block if w & P != P)
        if len(words) >= 10:
            return words[:10]
    raise ValueError("identity stream exhausted")


def derive(master, pool_domain):
    prk = hmac.digest(LABEL + pool_domain, master, "sha256")
    sk = identity(expand(prk, b":auth"))
    full = expand(prk, b":full")
    return sk, (sponge(AUTH, sk)[:10], full)


def owner(ak, nk):
    return py_permute_24(nk + ak + [0, 0, 0, OWNER])[:10]


def observe(fvk, label, salt):
    ak, full = fvk
    nk = identity(expand(full, label))
    return owner(ak, nk), sponge(NF, nk + salt)[:10]


def output(state, role):
    t = state.copy()
    t[0] = (t[0] + role) % P
    t = py_permute_24(t)
    return t[10:14] + t[:6]


def fixture():
    assert py_permute_24(list(range(24))) == PLONKY3_KAT_24
    sk, fvk = derive(bytes(32), bytes(64))
    other, other_fvk = derive(bytes(32), bytes(63) + b"\x01")
    ak, root = fvk
    salt = sponge(DEPOSIT, [2, 11])[:10]
    label = b":deposit" + pack("<I", 1)
    addr, nf = observe(fvk, label, salt)
    nk = identity(expand(root, label))
    assert owner(sponge(AUTH, sk)[:10], nk) == addr
    assert all(owner(sponge(AUTH, s)[:10], nk) != addr for s in [nk, ak, other])
    assert observe(other_fvk, label, salt) != (addr, nf)
    assert observe(fvk, b":issue" + pack("<I", 1), salt)[0] != addr
    state = sponge(NF, nk + salt)
    change = output(state, CHANGE)
    assert output(state, RECIPIENT) != change
    chg_label = b":change" + encode(change)
    chg, nf2 = observe(fvk, chg_label, change)
    original = sponge(NOTE, addr + salt + [100, 1])[:10]
    child = sponge(NOTE, chg + change + [60, 1])[:10]
    assert original != child and nf != nf2 and chg != addr
    markers = {encode(state[:10])}
    assert encode(nf) in markers and encode(nf2) not in markers
    markers.add(encode(sponge(NF, identity(expand(root, chg_label)) + change)[:10]))
    assert encode(nf2) in markers
    print("public fixture SHA256", hashlib.sha256(b"".join(map(encode, [original, nf, child, nf2]))).hexdigest())

    def bench(name, fn):
        times = []
        for _ in range(3):
            start = perf_counter()
            result = [fn(i) for i in range(500)]
            times.append(perf_counter() - start)
            assert len({tuple(d) for d in result}) == 500
        print(name, "median us per note", round(2000 * median(times), 3))

    salts = [sponge(DEPOSIT, [2, i])[:10] for i in range(500)]
    bench("cached nk", lambda i: sponge(NF, nk + salts[i])[:10])
    bench("owner + nf", lambda i: observe(fvk, b":deposit" + pack("<I", i), salts[i])[1])


def layout():
    sched = build_copy_schedule_24_pin5()
    assert sched["active_masks"] == pin.ACTIVE
    copy = "crates/aspis-statement/src/pool_v1/f5w24_copy.rs"
    digest = hashlib.sha256((HERE.parents[1] / copy).read_bytes()).hexdigest()
    assert digest + "  " + copy in (HERE / "pin5/pin5-sources.sha256").read_text().splitlines()
    links = sched["links"] + [(0x44000000 + 138, 0, 0, 59, 0, 1, 0, 0, 3)]
    patterns = [(0, 24), (0, 10), (1, 10), (10, 10), (10, 4), (0, 6)]
    patterns += [(i, 1) for i in (0, 1, 2, 6, 10, 22)]
    active, used, gl, gpl = set(), set(), set(), set()
    assert len({link[0] for link in links}) == len(links)
    for tag, wk, wl, p, ps, pp, q, qs, qp in links:
        assert patterns[pp][1] == patterns[qp][1]
        for side, row, slot, pat in [(0, p, ps, pp), (1, q, qs, qp)]:
            assert slot in (0, 1) and (side, row, slot) not in used
            used.add((side, row, slot))
            active.add(row)
            start, n = patterns[pat]
            assert all(not pin.free(row, col) for col in range(start, start+n))
            g = 2*side + slot
            gl.add((g, row % 16))
            gpl.add((g, pat, row % 16))
    assert len(active) == 215 and len(used) == 278
    assert gl == set(sched["gl_index"]) and gpl == set(sched["gpl_index"])
    assert all(sum(l[1:3] == (k, i) for l in links) == 1 for i in range(20) for k in (3, 4))
    enabled = [20 + sum(l[1] in (0, kind) for l in links) for kind in (1, 2)]
    assert enabled == [118, 112]
    print("enabled transfer, withdrawal", *enabled)
    inactive = [int(pin.row(j) not in active) for j in pin.J]
    assert sum(inactive) == 809 and inactive[-1]
    assert all(inactive[j] for j in pin.J if pin.selected(j))
    changed = [j for j in pin.J if inactive[j] != pin.I[j]]
    assert changed == [0, 752]
    print("S2 changed indices", changed)
    print("S2 mask count", len({tuple(inactive[j:j+16]) for j in range(0, 1024, 16)}))
    print("D balance row", next(pin.row(j) for j in pin.S if inactive[j]))
    assert pin.wire() == 245


def bounds():
    w, n, d = 2**96, 2**20, 2**20
    t = w + 2**48
    kem = R(n*(t+d), 2**180) + R(t+n+d, 2**256)
    prf = R(n*t, 2**256) + R(comb(n, 2), 2**192) + R(comb(t+n, 2), 2**256)
    aead = R(n*t, 2**256) + R(8*88*d, 2**106)
    tree = R(t, 2**256) + R(1, 2**192) + R(comb(t+2, 2), 2**256)
    copy = 118*24 + (2*139+1) + (2*118-1)
    assert copy == 3346
    for label, term in [
        ("two key derivation hops", 2*tree),
        ("notice hybrid", 2*(2*kem + prf + aead)),
        ("handle collision", R(comb(n, 2), 2**256)),
        ("handle guess", R(w*n, 2**256)),
        ("ideal seed hit", R(w*2**21, 2**256)),
        ("ideal digest collision", R(comb(w, 2), P**10)),
    ]:
        print(label, "negative log2", round(-log2(term), 6), "log2(W/loss)", round(log2(w/term), 6))
    print("copy per candidate negative log2", round(-log2((copy * pin.a)**2), 6))


if __name__ == "__main__":
    layout()
    bounds()
    fixture()
