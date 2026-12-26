"""Finite checks on the linked PIN-5 transfer. Run without Python -O."""
import csv
import hashlib
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("assertions must be enabled")
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from extract6.generate import projection, replay_data as rd
import terminal_witness as tw

P = rd.P
add, mul, sub = rd.f_add, rd.f_mul, rd.f_sub


def authenticated(log, offset, root):
    """Walk all 21 levels from the public root to each of the first 256 leaves."""
    tree = log[offset:offset+524]
    by_hash = {answer: key for key, answer in tree}
    for q in range(256):
        h = root
        for k in reversed(range(21)):
            node = by_hash[h]
            assert len(node) == 66 and node[:2] == b'\x52\x02'
            i = 2 + 32 * ((q >> k) & 1)
            h = node[i:i+32]
        assert h == tree[q][1]
        yield by_hash[h]


def coefficients(leaves, tag, width):
    """Inverse of the first two encoders in extract6/codec.rs."""
    a = []
    for q, leaf in enumerate(leaves):
        assert leaf[:2] == bytes([16, tag]) and len(leaf) == 16*width + 34
        values = rd.read_words(leaf[2:-32])
        assert all(x < P for x in values)
        x, y = rd.factored_pt(q)
        factors = [rd.m_inv(4*f) for f in (1, y, x, x*y)]
        channels = [[] for _ in range(4)]
        for j in range(width):
            u, v, w, z = values[j::width]
            for k, val in enumerate([u+v+w+z, u+z-v-w, u+v-w-z, u+w-v-z]):
                channels[k].append(val*factors[k] % P)
        a.append(sum(channels, []))
    for k in range(8):
        step = 1 << k
        for j in range(0, 256, 2*step):
            t = rd.factored_pt(j)[0]
            for _ in range(k+1):
                t = rd.dbl_m(t)
            inv = rd.m_inv(2*t)
            for i in range(j, j+step):
                left, right = a[i], a[i+step]
                a[i] = [(x+y)*(1 << 30) % P for x, y in zip(left, right)]
                a[i+step] = [(x-y)*inv % P for x, y in zip(left, right)]
    return [row[j:j+width] for row in a for j in range(0, 4*width, width)]


def check_cube(fixture, c1, c2):
    rows = []
    for i in range(1024):
        j = tw._s2_row(i)
        rows.append([rd.f_of_m(v) for v in c1[j][:27]] +
                    [tuple(c2[j][:5]), tuple(c2[j][5:]), tuple(c1[j][27:])])
    tables = weights(fixture['coins'])
    # Rows use the S2 permutation. The weight tables index the stored coefficients.
    for k, table in enumerate(tables):
        claim = [rd.F0]*30
        for i, w in enumerate(table):
            if w != rd.F0:
                row = rows[tw._s2_row(i)]
                claim = [add(a, mul(w, v)) for a, v in zip(claim, row, strict=True)]
        if k == 0:
            mix = [rd.G1] + fixture['coins']['affineBatch']
            assert dot(mix, list(map(rd.g_of_f, claim))) == fixture['inactive_claim']
            assert claim == [rd.F0]*30
        else:
            assert claim == fixture['answers'][k-1], k
    print("Matched 210 opening values, checked 30 zero inactive sums and their batch")
    mask = []
    for i in range(10):
        start = 64+32*i if i < 8 else 960+32*(i-8)
        poly = [tuple(c1[start+j+2*(j//14)][27:]) for j in range(28)]
        mask.append(add(poly[0], tw.f_sum(poly)))
    assert tw.f_mul_m(512, tw.f_sum(mask)) == fixture["sem_total"]
    for h in (27, 28):
        for inactive in (True, False):
            assert tw.f_sum([r[h] for i, r in enumerate(rows)
                             if tw.pin3_inactive(i) == inactive]) == rd.F0
    mu = fixture["coins"]["mu"]
    mu2 = mul(mu, mu)
    total = rd.F0
    for i, row in enumerate(rows):
        x = [rd.f_of_m((i >> k) & 1) for k in reversed(range(10))]
        weight = add(mu, mu2) if tw.pin3_inactive(i) else mu
        helper = mul(weight, add(row[27], mul(mu2, row[28])))
        # Set the mask evaluation to zero and eta to one to read the unmasked term.
        sample = dict(pub=fixture["pub"], coins=dict(fixture["coins"], masked=x, eta=rd.F1),
                      answers=[row, rows[(i+1) % 1024], rows[i ^ 12], [rd.F0]*30],
                      sem_steps={10: helper})
        result = tw.compute_terminal_witness(sample)
        assert result["constraints"] == [rd.F0]*33, i
        total = add(total, result["res"])
    assert total == rd.F0
    print("Boolean rows 1024, residuals 33792, four helper sums zero, mask total matches")
    print("Unmasked cube sum", total)


def padded_replay(fixture, buf):
    """Use the prefix alone to regenerate geometry and both row 49 claims."""
    stem = rd.TRANSFER_STEM
    data = {stem+'.proof.bin': buf + bytes(900), stem+'.statement.bin': fixture['pub_bytes']}
    replay = rd.replay_fixture(stem, data, recompute_hints=True)
    stop = replay['row_adv_idx'][49][0] + 1
    assert replay['trans_qs'][:stop] == fixture['trans_qs'][:stop]
    for field in ('ord', 'geom_data', 'claims_bytes', 'second_out', 'ordered_query_claim'):
        assert replay[field] == fixture[field]
    wrong = 0
    for q, geo in zip(replay['ord'], replay['geom_data'], strict=True):
        first = rd.factored_pt(q // 4 * 4)[0]
        z = rd.dbl_m(rd.dbl_m(first))
        assert geo['lz'] == z and geo['znode'] == rd.dbl_m(z)
        wrong += rd.dbl_m(rd.factored_pt(q)[0]) != z
    print("Padded prefix matches through row 49, transcript calls", stop)
    print("Mismatches with the previous line_z expression", wrong)
    print("Row 49 claims SHA-256", hashlib.sha256(replay['claims_bytes']).hexdigest())
    return replay


def basis(factors):
    table = [rd.F1]
    for v in factors:
        table += [mul(x, v) for x in table]
    return table


def mle(x):
    table = [rd.F1]
    for v in x:
        table = [mul(w, t) for w in table for t in (sub(rd.F1, v), v)]
    return [table[tw._s2_row(i)] for i in range(1024)]


def weights(c):
    """Eight raw weight tables from OpeningAndFoldRefine.rawWeightF."""
    x = c['masked']
    succ = list(x)
    flip = list(x)
    carry = rd.F1
    mask = [rd.F0]*1024
    for i in reversed(range(10)):
        if i in (6, 7):
            flip[i] = sub(rd.F1, x[i])
        prod = mul(x[i], carry)
        succ[i] = sub(add(x[i], carry), add(prod, prod))
        carry = prod
        start = 64+32*i if i < 8 else 960+32*(i-8)
        power = rd.F1
        for j in range(28):
            mask[start+j+2*(j//14)] = power
            power = mul(power, x[i])
    inactive = [rd.F1 if tw.pin3_inactive(tw._s2_row(i)) else rd.F0 for i in range(1024)]
    result = [inactive, mle(x), mle(succ), mle(flip), mask]
    for t in c['ood']:
        inv = rd.f_inv(add(rd.F1, mul(t, t)))
        u, v = mul(sub(rd.F1, mul(t, t)), inv), mul(add(t, t), inv)
        assert add(mul(u, u), mul(v, v)) == rd.F1 and add(rd.F1, u) != rd.F0
        assert mul(v, rd.f_inv(add(rd.F1, u))) == t
        factors = [v]
        for _ in range(9):
            factors.append(u)
            u = sub(tw.f_mul_m(2, mul(u, u)), rd.F1)
        result.append(basis(factors))
    return result


def dot(a, b):
    acc = rd.G0
    for x, y in zip(a, b, strict=True):
        acc = rd.g_add(acc, rd.g_mul(x, y))
    return acc


def suffix(replay):
    """Reconstruct the six certificate rounds and geometry from the padded input."""
    c = replay['coins']
    f = replay['final_vec']
    raw = [rd.f_eval(col, c['kappa']) for col in zip(*weights(c), strict=True)]
    def powers(a):
        return [rd.G1, rd.g_mul(rd.g_mul(a, a), a), rd.g_mul(a, a), a]
    dual = [rd.g_div_m(rd.g_mul(x, y), 16)
            for y in powers(c['fold1']) for x in powers(c['fold0'])]
    rel = [dot(dual, [rd.g_of_f(v) for v in raw[i:i+16]]) for i in range(0, 1024, 16)]
    tables = []
    hints = bytearray()
    for g in replay['geom_data']:
        z = g['znode']
        factors = []
        for _ in range(6):
            factors.append(rd.f_of_m(z))
            z = rd.dbl_m(z)
        tables.append(basis(factors))
        for value in g['hints']:
            hints.extend(value.to_bytes(4, 'little'))
    query = [rd.g_of_f(rd.f_eval(col, c['residual'])) for col in zip(*tables, strict=True)]
    assert dot(f, rel) == replay['second_out']
    assert dot(f, query) == replay['ordered_query_claim']
    u = [rd.g_add(a, rd.g_mul_f(c['finalBatch'], b)) for a, b in zip(rel, query, strict=True)]
    state = replay['trans_qs'][replay['row_adv_idx'][49][0]]['digest']
    cert = bytearray()
    for row in range(50, 56):
        df, du = ([rd.g_sub(v[j+1], v[j]) for j in range(0, len(v), 2)] for v in (f, u))
        body = rd.encode_g10(dot(f[::2], u[::2])) + rd.encode_g10(dot(df, du))
        cert.extend(body)
        absorbed = rd.sha256(state + bytes([0, 160+row]) + len(body).to_bytes(4, 'little') + body)
        r = rd.reduce_f5(rd.sha256(absorbed + bytes([1])))
        state = rd.sha256(absorbed + bytes([2]))
        f, u = ([rd.g_add(a, rd.g_mul_f(r, b)) for a, b in zip(v[::2], dv, strict=True)]
                for v, dv in ((f, df), (u, du)))
    assert len(cert) == 480 and len(hints) == 420
    return bytes(cert + hints), state, dot(f, u)


def main():
    fixture = rd.replay_fixture(rd.TRANSFER_STEM, rd.load_verified_fixtures())
    with (ROOT/'extract6/logs.tsv').open() as src:
        entry = next(r for r in csv.DictReader(src, delimiter='\t') if r["payment"] == "transfer")
    log = projection(entry, fixture)
    wanted = [(q["key"], q["digest"]) for q in fixture["trans_qs"]]
    keys = set(wanted)
    assert len(keys) == 190 and [p for p in log if p in keys] == wanted
    tw.compute_terminal_witness(fixture)
    print("Transfer SHA-256", entry["proof_sha256"])
    buf = fixture["proof_bytes"][:64472]
    print("Prefix SHA-256", hashlib.sha256(buf).hexdigest())
    print("Zero-padded SHA-256", hashlib.sha256(buf + bytes(900)).hexdigest())
    print("Row 35 state", fixture["trans_qs"][fixture["row_adv_idx"][35][0]]["digest"].hex())
    print("Row 35 rho", fixture["coins"]["residual"])
    replay = padded_replay(fixture, buf)
    tail, state, final = suffix(replay)
    assert buf + tail == fixture['proof_bytes']
    assert state == fixture['final_state'] and final == fixture['final_steps'][-1]
    print("Regenerated suffix SHA-256", hashlib.sha256(tail).hexdigest())
    trees = []
    for i, (tag, n) in enumerate([(0x71, 512), (0xf1, 160), (0x72, 160)]):
        start = next(k for k, (leaf, _) in enumerate(log)
                     if leaf[:2] == bytes([16, tag]) and len(leaf) == n+34)
        root = fixture["merkle_trees"][i]["root"]
        trees.append(list(authenticated(log, start, root)))
    print("Transcript queries 190, authenticated paths 768, OOD round trips 3")
    check_cube(fixture, coefficients(trees[0], 0x71, 32), coefficients(trees[1], 0xf1, 10))


if __name__ == "__main__":
    main()
