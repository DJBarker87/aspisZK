"""Pinned V2-PIN-5 / Option B3 fixture loader and exact model-verifier trace builder.

Reads both linked fixtures from git commit 04c6181ea224057e652a7abdb7fd77b83e4b8309
(docs/v2-128/pin4/chain-fixtures.tsv), checks every byte length and SHA-256 digest,
and replays the exact V2.Campaign.Pin3.accepts (D1) verifier to extract all
witnesses, transcripts, Merkle layers, openings, and field checkpoints needed to
generate Lean proof modules.
"""

from __future__ import annotations

import ast
import hashlib
import re
import struct
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
V2_ROOT = HERE.parent
CHAIN_COMMIT = "04c6181ea224057e652a7abdb7fd77b83e4b8309"
TRANSFER_STEM = "step2_transfer_A_to_R_C1"
WITHDRAWAL_STEM = "step3_withdrawal_C1_to_C2"

P = (1 << 31) - 1
INV4 = pow(4, P - 2, P)  # 536870912
HEADER = (
    b"UNPROVED:R1:PRIVATE-SALTED:SEMANTIC:FEE:V2"
    b"v2-f5h-a2t-gaff-b21-q21-fg5\x00"
    + struct.pack("<I", 2037)
)
RESEED = b"UNPROVED:V2:F5G:PRIVATE-SALTED:P3\x02"
assert len(HEADER) == 74


def sha256(b: bytes) -> bytes:
    return hashlib.sha256(b).digest()


def git_show(rel_path: str) -> bytes:
    return subprocess.check_output(
        ["git", "show", f"{CHAIN_COMMIT}:docs/v2-128/pin4/{rel_path}"],
        cwd=HERE,
    )


def load_verified_fixtures() -> dict[str, bytes]:
    manifest = (HERE / "chain-fixtures.tsv").read_text().splitlines()
    files: dict[str, bytes] = {}
    for row in manifest[1:]:
        path, length_s, digest = row.split()
        fpath = V2_ROOT / path
        data = fpath.read_bytes()
        if len(data) != int(length_s) or hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"Fixture integrity check failed for {path}")
        files[fpath.name] = data
    if len(files) != 31:
        raise ValueError(f"Expected 31 fixture files, found {len(files)}")
    return files


# ---- Base field M, quintic F5, decic G10 ----

def m_inv(a: int) -> int:
    a %= P
    if a == 0:
        raise ZeroDivisionError("zero in M31")
    return pow(a, P - 2, P)


F0 = (0, 0, 0, 0, 0)
F1 = (1, 0, 0, 0, 0)


def f_of_m(x: int) -> tuple[int, ...]:
    return (x % P, 0, 0, 0, 0)


def f_add(a, b):
    return tuple((a[i] + b[i]) % P for i in range(5))


def f_sub(a, b):
    return tuple((a[i] - b[i]) % P for i in range(5))


def f_mul(a, b):
    d = [0] * 9
    for i in range(5):
        for j in range(5):
            d[i + j] = (d[i + j] + a[i] * b[j]) % P
    return (
        (d[0] + 6 * d[5]) % P,
        (d[1] + d[5] + 6 * d[6]) % P,
        (d[2] + d[6] + 6 * d[7]) % P,
        (d[3] + d[7] + 6 * d[8]) % P,
        (d[4] + d[8]) % P,
    )


def f_inv(a):
    assert a != F0

    def poly_divmod(u, v):
        u = list(u)
        while u and u[-1] == 0:
            u.pop()
        if len(u) < len(v):
            return [], u
        q = [0] * (len(u) - len(v) + 1)
        inv_lc = m_inv(v[-1])
        while len(u) >= len(v):
            c = (u[-1] * inv_lc) % P
            off = len(u) - len(v)
            q[off] = c
            for i in range(len(v)):
                u[off + i] = (u[off + i] - c * v[i]) % P
            while u and u[-1] == 0:
                u.pop()
        return q, u

    def poly_sub_mul(s0, q, s1):
        res = list(s0)
        if len(q) + len(s1) > len(res):
            res += [0] * (len(q) + len(s1) - len(res))
        for i, ci in enumerate(q):
            for j, cj in enumerate(s1):
                res[i + j] = (res[i + j] - ci * cj) % P
        while res and res[-1] == 0:
            res.pop()
        return res

    r0 = [(-6) % P, (-1) % P, 0, 0, 0, 1]
    r1 = list(a)
    while r1 and r1[-1] == 0:
        r1.pop()
    t0, t1 = [], [1]
    while r1:
        q, r2 = poly_divmod(r0, r1)
        r0, r1 = r1, r2
        t0, t1 = t1, poly_sub_mul(t0, q, t1)
    assert len(r0) == 1
    inv_c = m_inv(r0[0])
    res = [(c * inv_c) % P for c in t0] + [0] * 5
    out = tuple(res[:5])
    assert f_mul(a, out) == F1
    return out


G0 = (F0, F0)
G1 = (F1, F0)


def g_of_f(x):
    return (x, F0)


def g_add(a, b):
    return (f_add(a[0], b[0]), f_add(a[1], b[1]))


def g_sub(a, b):
    return (f_sub(a[0], b[0]), f_sub(a[1], b[1]))


def g_mul(a, b):
    return (
        f_sub(f_mul(a[0], b[0]), f_mul(a[1], b[1])),
        f_add(f_mul(a[0], b[1]), f_mul(a[1], b[0])),
    )


def g_mul_f(s, a):
    return (f_mul(s, a[0]), f_mul(s, a[1]))


def g_mul_m(s, a):
    return g_mul_f(f_of_m(s), a)


def g_div_m(a, s):
    return g_mul_m(m_inv(s), a)


def f_eval(coeffs, x):
    acc = F0
    for c in reversed(coeffs):
        acc = f_add(c, f_mul(x, acc))
    return acc


def g_eval(coeffs, x):
    acc = G0
    for c in reversed(coeffs):
        acc = g_add(c, g_mul(x, acc))
    return acc


def digest_to_int(d: bytes) -> int:
    return int.from_bytes(d, "little")


def reduce_f5(d: bytes):
    v = digest_to_int(d) % (P ** 5)
    out = []
    for _ in range(5):
        out.append(v % P)
        v //= P
    return tuple(out)


def read_words(b: bytes) -> list[int]:
    assert len(b) % 4 == 0
    return list(struct.unpack(f"<{len(b) // 4}I", b))


def read_f5(b: bytes, off: int):
    w = read_words(b[off : off + 20])
    assert all(x < P for x in w)
    return tuple(w)


def read_g10(b: bytes, off: int):
    return (read_f5(b, off), read_f5(b, off + 20))


def encode_g10(g) -> bytes:
    ws = list(g[0]) + list(g[1])
    return struct.pack("<10I", *ws)


# ---- Circle group ----

GEN = (2, 1268011823)


def cmul(p1, p2):
    return (
        (p1[0] * p2[0] - p1[1] * p2[1]) % P,
        (p1[0] * p2[1] + p1[1] * p2[0]) % P,
    )


def cpow(n: int):
    r = (1, 0)
    b = GEN
    while n:
        if n & 1:
            r = cmul(r, b)
        b = cmul(b, b)
        n >>= 1
    return r


def rev_bits(k: int, u: int) -> int:
    r = 0
    for _ in range(k):
        r = (r << 1) | (u & 1)
        u >>= 1
    return r


def factored_exp(u: int) -> int:
    return 128 + 512 * rev_bits(21, u)


def factored_pt(u: int):
    return cpow(factored_exp(u))


def dbl_m(x: int) -> int:
    return (2 * x * x - 1) % P


# ---- Shapes and stages (matching P5/Grammar.lean and P9/Wire.lean) ----

ROW_LIST = [*range(28), *range(30, 36), *range(49, 56)]


def row_shape(r: int) -> tuple[bytes, int]:
    if r == 4:
        return (b"\x01", 32)
    if r == 16:
        return (b"\x02", 20)
    if 17 <= r <= 26:
        return (b"\x02", 540)
    if r == 27:
        return (b"\x03", 2400)
    if r == 30:
        return (b"", 1800)
    if r == 31:
        return (b"", 40)
    if r == 32:
        return (b"", 240)
    if r == 33:
        return (b"", 272)
    if r == 34:
        return (b"", 2560)
    if r == 35:
        return (b"", 0)
    if 49 <= r <= 55:
        return (b"", 80)
    return (b"\x00", 0)


def record_offset(r: int) -> int:
    return (
        48
        + 5 * r
        + (32 if r > 4 else 0)
        + (20 if r > 16 else 0)
        + 540 * max(0, r - 17)
    )


def parse_public(pub: bytes) -> dict:
    assert len(pub) == 2037 and pub[:8] == b"ASF24V01"
    tr = pub[8:16] == b"ASP24PT1"
    assert tr or pub[8:16] == b"ASP24WD1"
    pool = list(pub[16:48])
    domain = list(pub[48:80])
    anchor_seq = int.from_bytes(pub[80:88], "little")
    asset = read_words(pub[88:92])[0]
    anchor = read_words(pub[92:132])
    nullifier = read_words(pub[132:172])
    if tr:
        recipient = read_words(pub[172:212])
        amount = 0
        destination = [0] * 32
    else:
        recipient = [0] * 10
        amount = read_words(pub[172:176])[0]
        destination = list(pub[176:208])
        assert pub[208:212] == bytes(4)
    change = read_words(pub[212:252])
    fee = read_words(pub[252:256])[0]
    payout = list(pub[256:288])
    delivery = list(pub[288:320])
    assert pub[320:324] == bytes(4)
    assert pub[324] == (nullifier[0] & 7)
    assert int.from_bytes(pub[325:333], "little") == anchor_seq
    seq_num = int.from_bytes(pub[333:341], "little")
    append_idx = int.from_bytes(pub[341:349], "little")
    current = read_words(pub[349:389])
    frontier = [read_words(pub[389 + 40 * j : 429 + 40 * j]) for j in range(20)]
    nxt = int.from_bytes(pub[1189:1197], "little")
    next_root = read_words(pub[1197:1237])
    after = [read_words(pub[1237 + 40 * j : 1277 + 40 * j]) for j in range(20)]
    return dict(
        transfer=tr,
        pool=pool,
        domain=domain,
        anchor_seq=anchor_seq,
        asset=asset,
        anchor=anchor,
        nullifier=nullifier,
        recipient=recipient,
        amount=amount,
        destination=destination,
        change=change,
        fee=fee,
        payout=payout,
        delivery=delivery,
        seq_num=seq_num,
        append_idx=append_idx,
        current=current,
        frontier=frontier,
        next=nxt,
        next_root=next_root,
        after=after,
    )


def key_sig(k: bytes) -> tuple:
    n = len(k)
    b = lambda i: k[i] if i < n else 0
    return (n, b(0), b(1), b(2), b(3), b(32), b(33), b(34), b(35), b(88))


def is_merkle_shape(k: bytes) -> bool:
    if not k:
        return False
    n, b0 = len(k), k[0]
    return (n == 66 and b0 == 0x52) or ((n == 194 or n == 546) and b0 == 0x10)


def replay_fixture(stem: str, files: dict[str, bytes], *, recompute_hints=False) -> dict:
    pub = files[f"{stem}.statement.bin"]
    x = files[f"{stem}.proof.bin"]
    s = parse_public(pub)
    assert len(x) == 65372 and x[:16] == b"ASPIS5F5\x02" + bytes(7)

    # Transcript queries (chronological) with rich metadata
    trans_qs: list[dict] = []

    def ask_trans(key: bytes, kind: str, meta: dict | None = None) -> bytes:
        d = sha256(key)
        idx = len(trans_qs)
        trans_qs.append(dict(idx=idx, key=key, digest=d, kind=kind, meta=meta or {}))
        return d

    # Initial absorption (stage .copy 0)
    init_key = HEADER + pub + x[16:48]
    state = ask_trans(init_key, "init", dict(root_bytes=x[16:48]))

    # Track per-row data
    frames: dict[int, bytes] = {}
    row_abs_idx: dict[int, int] = {}
    row_squeeze_idx: dict[int, list[int]] = {}
    row_adv_idx: dict[int, list[int]] = {}
    row_reseed_idx: int | None = None

    copy_c, eq_c, sem_polys_raw, sem_r = [], [], [], []
    ood, g_coeff, cert_raw, final_r = [], [], [], []
    theta = mu = eta = sem_total = answers = kappa = inactive_claim = None
    first_raw = alpha0 = second_raw = alpha1 = final_vec = None
    rho = final_batch = None
    indices: list[int] = []
    scan_digests: list[bytes] = []
    claims_bytes = b""
    first_out = second_out = ordered_query_claim = None
    left_vals, right_vals, lane_cols, fold_lanes, geom_data = [], [], [], [], []

    for r in ROW_LIST:
        tag, n = row_shape(r)
        if r == 49:
            # Compute claims_bytes before absorbing row 49
            ans_batch = []
            for j in range(7):
                acc = g_of_f(answers[j][0])
                for c in range(29):
                    acc = g_add(acc, g_mul(g_coeff[c], g_of_f(answers[j][c + 1])))
                ans_batch.append(acc)
            first_claim = g_eval([inactive_claim] + ans_batch, g_of_f(kappa))
            first_poly = [
                first_raw[0], first_raw[1], first_raw[2], first_raw[3],
                g_sub(g_div_m(first_claim, 4), first_raw[0]),
                first_raw[4], first_raw[5],
            ]
            first_out = g_eval(first_poly, alpha0)
            second_poly = [
                second_raw[0], second_raw[1], second_raw[2], second_raw[3],
                g_sub(g_div_m(first_out, 4), second_raw[0]),
                second_raw[4], second_raw[5],
            ]
            second_out = g_eval(second_poly, alpha1)

            for j, u in enumerate(indices):
                off = 12952 + 928 * j
                odata = x[off : off + 928]
                cols_j = []
                raw_b = []
                for lane in range(4):
                    bw = read_words(odata[128 * lane : 128 * lane + 108])
                    mf = read_f5(odata, 128 * lane + 108)
                    h0 = read_f5(odata, 512 + 40 * lane)
                    h1 = read_f5(odata, 512 + 40 * lane + 20)
                    cols = [f_of_m(w) for w in bw] + [h0, h1, mf]
                    cols_j.append(cols)
                    acc = g_of_f(cols[0])
                    for c in range(29):
                        acc = g_add(acc, g_mul(g_coeff[c], g_of_f(cols[c + 1])))
                    raw_b.append(acc)
                lane_cols.append(cols_j)

                xu, yu = factored_pt(u)
                v_idx = u // 4
                a_pt = factored_pt(4 * v_idx)
                c_pt = factored_pt(4 * v_idx + 3)
                lx = dbl_m(a_pt[0])
                ly = dbl_m(c_pt[0])
                lz = dbl_m(lx)
                zn = dbl_m(lz)
                if recompute_hints:
                    hints_j = [m_inv(v) for v in (xu, yu, lx, ly, lz)]
                else:
                    hints_j = read_words(x[64952 + 20 * j : 64952 + 20 * (j + 1)])
                for k, dv in enumerate([xu, yu, lx, ly, lz]):
                    assert (hints_j[k] * dv) % P == 1
                geom_data.append(
                    dict(
                        u=u, v=v_idx, lane=u % 4,
                        xu=xu, yu=yu, a_pt=a_pt, c_pt=c_pt,
                        lx=lx, ly=ly, lz=lz, znode=zn,
                        hints=hints_j,
                    )
                )

                u0 = g_div_m(g_add(g_add(raw_b[0], raw_b[1]), g_add(raw_b[2], raw_b[3])), 4)
                u1 = g_div_m(g_add(g_sub(g_sub(raw_b[0], raw_b[1]), raw_b[2]), raw_b[3]), (4 * yu) % P)
                u2 = g_div_m(g_sub(g_sub(g_add(raw_b[0], raw_b[1]), raw_b[2]), raw_b[3]), (4 * xu) % P)
                u3 = g_div_m(g_sub(g_add(g_sub(raw_b[0], raw_b[1]), raw_b[2]), raw_b[3]), (4 * xu * yu) % P)
                mix_u = g_eval([u0, u1, u2, u3], alpha0)
                fl = [read_g10(odata, 736 + 40 * lane) for lane in range(4)]
                fold_lanes.append(fl)
                assert g_sub(mix_u, fl[u % 4]) == G0
                left_vals.append(G0)

                d01 = g_mul_m(hints_j[2], g_sub(fl[0], fl[1]))
                d32 = g_mul_m(hints_j[3], g_sub(fl[3], fl[2]))
                v0 = g_mul_m(INV4, g_add(g_add(fl[0], fl[1]), g_add(fl[2], fl[3])))
                v1 = g_mul_m(INV4, g_add(d01, d32))
                v2 = g_mul_m((INV4 * hints_j[4]) % P, g_sub(g_add(fl[0], fl[1]), g_add(fl[2], fl[3])))
                v3 = g_mul_m((INV4 * hints_j[4]) % P, g_sub(d01, d32))
                rv = g_eval([v0, v1, v2, v3], alpha1)
                right_vals.append(rv)

            ordered_query_claim = g_eval(right_vals, g_of_f(rho))
            claims_bytes = encode_g10(second_out) + encode_g10(ordered_query_claim)

        # Slice frame body
        if r <= 27:
            off = record_offset(r)
            hdr = tag + struct.pack("<I", n)
            assert x[off : off + 5] == hdr
            body = x[off + 5 : off + 5 + n]
        elif r == 30:
            body = x[8040 : 8040 + n]
        elif r == 31:
            body = x[9840 : 9840 + n]
        elif r == 32:
            body = x[9880 : 9880 + n]
        elif r == 33:
            body = x[10120 : 10120 + n]
        elif r == 34:
            body = x[10392 : 10392 + n]
        elif r == 35:
            body = b""
        elif r == 49:
            body = claims_bytes
        else:
            off = 64472 + 80 * (r - 50)
            body = x[off : off + n]
        assert len(body) == n

        hdr = tag + struct.pack("<I", n)
        frame = bytes([0, (160 + r) & 0xFF]) + hdr + body
        frames[r] = frame

        # Record parsed payload
        if r == 16:
            sem_total = read_f5(body, 0)
        elif 17 <= r <= 26:
            sem_polys_raw.append([read_f5(body, 20 * k) for k in range(27)])
        elif r == 27:
            answers = [[read_f5(body, 20 * (30 * j + c)) for c in range(30)] for j in range(4)]
        elif r == 30:
            answers += [[read_f5(body, 20 * (30 * j + c)) for c in range(30)] for j in range(3)]
        elif r == 31:
            inactive_claim = read_g10(body, 0)
        elif r == 32:
            first_raw = [read_g10(body, 40 * k) for k in range(6)]
        elif r == 33:
            second_raw = [read_g10(body, 32 + 40 * k) for k in range(6)]
        elif r == 34:
            final_vec = [read_g10(body, 40 * k) for k in range(64)]
        elif 50 <= r <= 55:
            cert_raw.append((read_g10(body, 0), read_g10(body, 40)))

        # Absorb
        abs_key = state + frame
        absorbed = ask_trans(abs_key, "absorb", dict(row=r))
        row_abs_idx[r] = len(trans_qs) - 1
        row_squeeze_idx[r] = []
        row_adv_idx[r] = []

        # Squeeze + Advance
        if r == 34:
            cur_s = absorbed
            for blk in range(3):
                sq = ask_trans(cur_s + b"\x01", "squeeze", dict(row=r, blk=blk))
                row_squeeze_idx[r].append(len(trans_qs) - 1)
                scan_digests.append(sq)
                for w in read_words(sq):
                    u = w & ((1 << 21) - 1)
                    if len(indices) < 21 and u not in indices:
                        indices.append(u)
                cur_s = ask_trans(cur_s + b"\x02", "advance", dict(row=r, blk=blk))
                row_adv_idx[r].append(len(trans_qs) - 1)
            assert len(indices) == 21
            assert len(set(u // 4 for u in indices)) == 21, "Line2 collision!"
            state = cur_s
        elif r == 27:
            for i in range(3):
                sq = ask_trans(absorbed + bytes([1, i, 0]), "squeeze", dict(row=r, i=i, n=0))
                row_squeeze_idx[r].append(len(trans_qs) - 1)
                val = reduce_f5(sq)
                assert val[1] != 0, "OOD c1 == 0"
                ood.append(val)
            adv = ask_trans(absorbed + bytes([2, 0, 0, 0]), "advance", dict(row=r))
            row_adv_idx[r].append(len(trans_qs) - 1)
            state = ask_trans(RESEED + adv, "reseed", dict(row=r))
            row_reseed_idx = len(trans_qs) - 1
        elif r == 30:
            for i in range(29):
                d0 = ask_trans(absorbed + bytes([1, i + 1, 0]), "squeeze", dict(row=r, i=i, j=0))
                row_squeeze_idx[r].append(len(trans_qs) - 1)
                d1 = ask_trans(absorbed + bytes([1, i + 1, 1]), "squeeze", dict(row=r, i=i, j=1))
                row_squeeze_idx[r].append(len(trans_qs) - 1)
                g_coeff.append((reduce_f5(d0), reduce_f5(d1)))
            state = ask_trans(absorbed + b"\x02", "advance", dict(row=r))
            row_adv_idx[r].append(len(trans_qs) - 1)
        elif r in (32, 33):
            d0 = ask_trans(absorbed + bytes([1, 0]), "squeeze", dict(row=r, j=0))
            row_squeeze_idx[r].append(len(trans_qs) - 1)
            d1 = ask_trans(absorbed + bytes([1, 1]), "squeeze", dict(row=r, j=1))
            row_squeeze_idx[r].append(len(trans_qs) - 1)
            gval = (reduce_f5(d0), reduce_f5(d1))
            if r == 32:
                alpha0 = gval
            else:
                alpha1 = gval
            state = ask_trans(absorbed + b"\x02", "advance", dict(row=r))
            row_adv_idx[r].append(len(trans_qs) - 1)
        else:
            sq = ask_trans(absorbed + b"\x01", "squeeze", dict(row=r))
            row_squeeze_idx[r].append(len(trans_qs) - 1)
            val = reduce_f5(sq)
            if r <= 3:
                copy_c.append(val)
            elif r == 4:
                theta = val
            elif 5 <= r <= 14:
                eq_c.append(val)
            elif r == 15:
                mu = val
            elif r == 16:
                eta = val
            elif 17 <= r <= 26:
                sem_r.append(val)
            elif r == 31:
                kappa = val
            elif r == 35:
                rho = val
            elif r == 49:
                final_batch = val
            else:
                final_r.append(val)
            state = ask_trans(absorbed + b"\x02", "advance", dict(row=r))
            row_adv_idx[r].append(len(trans_qs) - 1)

    assert len(trans_qs) == 190
    assert ood[0] != ood[1] and ood[0] != ood[2] and ood[1] != ood[2]

    # Build the 3 Merkle trees + unique Merkle queries
    merkle_trees = []
    merkle_qs: list[tuple[bytes, bytes, str, tuple]] = []  # (key, digest, kind, info)
    merkle_seen: set[bytes] = set()
    sib_start = 12952 + 21 * 928
    tree_specs = [
        ("c1", 347, 16, [u for u in indices]),
        ("c2", 347, 73, [u for u in indices]),
        ("v", 307, 10120, [u // 4 for u in indices]),
    ]
    for t_idx, (tname, cap, root_off, locs) in enumerate(tree_specs):
        layers: dict[int, dict[int, bytes]] = {0: {}}
        leaves_bytes: list[bytes] = []
        for j, loc in enumerate(locs):
            off = 12952 + 928 * j
            odata = x[off : off + 928]
            leaf = (
                b"\x10\x71" + odata[:512] + odata[672:704],
                b"\x10\xf1" + odata[512:672] + odata[704:736],
                b"\x10\x72" + odata[736:],
            )[t_idx]
            leaves_bytes.append(leaf)
            ld = sha256(leaf)
            layers[0][loc] = ld
            if leaf not in merkle_seen:
                merkle_seen.add(leaf)
                merkle_qs.append((leaf, ld, "leaf", (tname, j)))

        sib_area = x[sib_start : sib_start + 32 * cap]
        sib_pos = 0
        sib_list: list[bytes] = []
        parents_info: list[tuple[int, int, bytes, bytes, bytes]] = []
        for lvl in range(21):
            active = sorted(set(loc >> lvl for loc in locs))
            active_set = set(active)
            need = sorted(set((i ^ 1) for i in active) - active_set)
            for si in need:
                sd = sib_area[sib_pos : sib_pos + 32]
                sib_pos += 32
                layers[lvl][si] = sd
                sib_list.append(sd)
            next_layer: dict[int, bytes] = {}
            for pi in sorted(set(loc >> (lvl + 1) for loc in locs)):
                dL = layers[lvl][2 * pi]
                dR = layers[lvl][2 * pi + 1]
                bk = b"\x52\x02" + dL + dR
                bd = sha256(bk)
                next_layer[pi] = bd
                parents_info.append((lvl, pi, dL, dR, bd))
                if bk not in merkle_seen:
                    merkle_seen.add(bk)
                    merkle_qs.append((bk, bd, "branch", (tname, lvl, pi, dL, dR)))
            layers[lvl + 1] = next_layer
        assert layers[21][0] == x[root_off : root_off + 32]
        assert sib_area[sib_pos:] == bytes(32 * cap - sib_pos)
        merkle_trees.append(
            dict(
                name=tname,
                start=sib_start,
                cap=cap,
                root=x[root_off : root_off + 32],
                locs=locs,
                leaves=leaves_bytes,
                layers=layers,
                siblings=sib_list,
                parents=parents_info,
            )
        )
        sib_start += 32 * cap

    assert sib_start == 64472

    # Check 6-round final sumcheck checkpoint values
    f_cur = g_add(second_out, g_mul_f(final_batch, ordered_query_claim))
    final_steps = [f_cur]
    for i in range(6):
        c0, c2 = cert_raw[i]
        c1 = g_sub(f_cur, g_add(g_add(c0, c0), c2))
        f_cur = g_eval([c0, c1, c2], g_of_f(final_r[i]))
        final_steps.append(f_cur)

    # Check 10-round semantic sumcheck checkpoint values
    s_cur = sem_total
    sem_steps = [s_cur]
    for i in range(10):
        raw = sem_polys_raw[i]
        rem = F0
        for c in raw[1:]:
            rem = f_add(rem, c)
        c1 = f_sub(s_cur, f_add(f_add(raw[0], raw[0]), rem))
        s_cur = f_eval([raw[0], c1] + raw[1:], sem_r[i])
        sem_steps.append(s_cur)

    return dict(
        stem=stem,
        pub_bytes=pub,
        proof_bytes=x,
        pub=s,
        trans_qs=trans_qs,
        merkle_qs=merkle_qs,
        merkle_trees=merkle_trees,
        frames=frames,
        row_abs_idx=row_abs_idx,
        row_squeeze_idx=row_squeeze_idx,
        row_adv_idx=row_adv_idx,
        row_reseed_idx=row_reseed_idx,
        claims_bytes=claims_bytes,
        ord=indices,
        scan_digests=scan_digests,
        coins=dict(
            copy=copy_c, theta=theta, equality=eq_c, mu=mu, eta=eta,
            masked=sem_r, ood=ood, affineBatch=g_coeff, kappa=kappa,
            fold0=alpha0, fold1=alpha1, residual=rho, finalBatch=final_batch,
            finalRounds=final_r,
        ),
        sem_total=sem_total,
        sem_polys_raw=sem_polys_raw,
        sem_steps=sem_steps,
        answers=answers,
        inactive_claim=inactive_claim,
        first_raw=first_raw,
        second_raw=second_raw,
        first_out=first_out,
        second_out=second_out,
        ordered_query_claim=ordered_query_claim,
        final_vec=final_vec,
        cert_raw=cert_raw,
        final_steps=final_steps,
        right_vals=right_vals,
        lane_cols=lane_cols,
        fold_lanes=fold_lanes,
        geom_data=geom_data,
        final_state=state,
    )


def load_both() -> tuple[dict, dict]:
    files = load_verified_fixtures()
    t = replay_fixture(TRANSFER_STEM, files)
    w = replay_fixture(WITHDRAWAL_STEM, files)
    # Verify global disjointness and separation across all 2,535 queries
    all_trans = t["trans_qs"] + w["trans_qs"]
    assert len(all_trans) == 380
    sigs = [key_sig(q["key"]) for q in all_trans]
    assert len(set(sigs)) == 380, "keySig collision in transcript!"
    dig32 = [digest_to_int(q["digest"]) & 0xFFFFFFFF for q in all_trans]
    assert len(set(dig32)) == 380, "dig32 collision in transcript!"
    assert all(not is_merkle_shape(q["key"]) for q in all_trans)
    all_merkle = t["merkle_qs"] + w["merkle_qs"]
    assert len(all_merkle) == 2137
    assert all(is_merkle_shape(q[0]) for q in all_merkle)
    t_keys = {q["key"] for q in t["trans_qs"]} | {q[0] for q in t["merkle_qs"]}
    w_keys = {q["key"] for q in w["trans_qs"]} | {q[0] for q in w["merkle_qs"]}
    assert not (t_keys & w_keys), "Overlap between transfer and withdrawal queries!"
    return t, w


if __name__ == "__main__":
    t, w = load_both()
    print(
        f"OK: transfer={len(t['trans_qs'])}+{len(t['merkle_qs'])}, "
        f"withdrawal={len(w['trans_qs'])}+{len(w['merkle_qs'])}, "
        f"total={len(t['trans_qs'])+len(w['trans_qs'])+len(t['merkle_qs'])+len(w['merkle_qs'])}"
    )
    for name, d in [("T", t), ("W", w)]:
        print(
            f"  {name}: distinct line1={len(set(d['ord']))}, "
            f"distinct line2={len(set(u//4 for u in d['ord']))}, "
            f"ood c1={[o[1] for o in d['coins']['ood']]}"
        )
