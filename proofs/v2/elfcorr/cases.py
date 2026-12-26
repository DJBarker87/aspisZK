"""Generate deterministic inputs and compare the two observations."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from random import Random
from struct import pack
import sys

P = 2**31 - 1
PREFIX = bytes(6) + b'\x52\x02'
rng = Random(6449)


def fields(count):
    edge = [0, 1, 2, 2**30, P-2, P-1]
    xs = {(0,)*5}
    for x in edge:
        xs.add((x,)*5)
        for i in range(5):
            xs.add(tuple(x if j == i else 0 for j in range(5)))
    for x in sorted(xs):
        yield pack('<5I', *x)
    for _ in range(count):
        yield pack('<5I', *(rng.randrange(P) for _ in range(5)))


def parents(indices, leaves, slots):
    # Work by parent index, with an independent sibling stream for each tree.
    front = [dict(zip(indices, row)) for row in leaves]
    streams = [bytearray() for _ in leaves]
    for _ in range(21):
        nxt = [{} for _ in leaves]
        for p in sorted({j//2 for j in front[0]}):
            for row, buf, out in zip(front, streams, nxt):
                pair = []
                for j in (2*p, 2*p+1):
                    if j not in row:
                        sibling = rng.randbytes(32)
                        buf.extend(sibling)
                        pair.append(sibling)
                    else:
                        pair.append(row[j])
                out[p] = sha256(PREFIX[6:] + b''.join(pair)).digest()
        front = nxt
    return ([row[0] for row in front],
            [buf.ljust(slots*32,b'\0') for buf in streams], len(streams[0]))


def trees(rounds):
    for k in (1, 2):
        slots = 307 if k == 1 else 347
        size = 2**19 if k == 1 else 2**21
        sets = [[0], [size-1], list(range(21)), [0, 1, 4, 9, 10, size-1]]
        sets += [sorted(rng.sample(range(size), 21)) for _ in range(rounds)]
        # All 21 prefixes are distinct after five bits, with every
        # shorter prefix occupied. This fills the slot exactly.
        sets.append([j*(size//32) for j in range(0,32,2)] +
                    [j*(size//32) for j in range(1,10,2)])
        for case, indices in enumerate(sets):
            indices.sort()
            leaves = [[rng.randbytes(32) for _ in indices] for _ in range(k)]
            roots, streams, used = parents(indices, leaves, slots)
            n = len(indices)
            ix = indices + [0]*(21-n)
            bufs = [b''.join(PREFIX+d for d in row+[bytes(32)]*(21-n)) for row in leaves]
            def record(count=n, ids=ix):
                return (bytes([k,count]) + pack('<21I', *ids) + b''.join(roots+bufs+streams))
            def flip(pos):
                data = bytearray(record())
                data[pos] ^= 1
                return data
            limit = slots*32
            if len(streams[0]) != limit:
                raise ValueError('oversized slot')
            if case >= 4:
                yield record(), 8
            if 5 <= case < len(sets)-1:
                continue
            for j in range(k):
                yield flip(86+32*j+case%32), 4
                yield flip(86+32*k+40*(case%n)+840*j+8), 4
                yield flip(86+872*k+limit*j+case%32), 4
                if used < limit:
                    # First padding word on sparse paths, final word on near-full slots.
                    pad = used if case < 4 else limit-1
                    yield flip(86+872*k+limit*j+pad), 0
            if case == 2:
                yield record(0), 0
                yield record(22), 0
                yield record(ids=ix[:-1]+[2**21]), 0
                yield record(ids=[1,0]+ix[2:]), 0
                yield record(ids=[0,0]+ix[2:]), 0
                if k == 1:
                    # Legal 21-bit indices which need more than 307 siblings.
                    yield record(ids=[i << 16 for i in range(21)]), 0


def generate(count, rounds):
    Path('field.bin').write_bytes(b''.join(fields(count)))
    with open('tree.bin','wb') as inputs, open('status.bin','wb') as expected:
        for data, status in trees(rounds):
            inputs.write(data)
            expected.write(bytes([data[0], status]))


def compare():
    for suffix in ('field', 'tree'):
        a, b = (Path(f'{side}.{suffix}').read_bytes() for side in ('vm', 'lean'))
        if a != b:
            off = next((i for i,(x,y) in enumerate(zip(a,b)) if x != y), min(len(a),len(b)))
            raise ValueError(f'{suffix} mismatch at byte {off}')
    status = Path('status.bin').read_bytes()
    pos = calls = 0
    counts = Counter()
    stream = Path('vm.sha').read_bytes()
    trace = []
    for i,(k,code) in enumerate(zip(status[::2],status[1::2])):
        if a[pos] != code:
            raise ValueError(f'case {i}: expected {code}, got {a[pos]}')
        counts[k, code] += 1
        pos += 85+840*k
        n = int.from_bytes(stream[calls:calls+4], 'little')
        calls += 4
        for j in range(n):
            item = stream[calls:calls+98]
            if sha256(item[:66]).digest() != item[66:]:
                raise ValueError('SHA response')
            trace.append(f'H {i} {j}')
            calls += 98
    if calls != len(stream) or pos != len(a):
        raise ValueError('output size')
    observed = Path('lean.trace').read_text().splitlines()
    if observed != trace:
        raise ValueError(f'ordered SHA calls differ ({len(observed)} vs {len(trace)})')
    print('field inputs', Path('field.bin').stat().st_size//20)
    print('trees, status, cases', sorted(counts.items()), 'SHA calls',len(trace))
    for name in ['field.bin','tree.bin','vm.field','vm.tree','vm.sha','lean.trace']:
        print(sha256(Path(name).read_bytes()).hexdigest(), name)


if __name__ == '__main__':
    if sys.argv[1:] == ['compare']:
        compare()
    else:
        generate(*map(int, sys.argv[1:]))
