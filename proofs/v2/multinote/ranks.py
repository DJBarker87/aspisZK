"""Specialise the PIN-5 minor tests to the generated layouts. Run under run.sh."""
from pathlib import Path
import hashlib
import struct
import subprocess
import sys

from overlay import HERE, schedule, sched

V2 = HERE.parent
sys.path.insert(0, str(V2 / "pin5"))
import zk128_pin5 as z

ROW = z.row


def adapt(text, replacements):
    for old, new in replacements:
        assert old in text, old
        text = text.replace(old, new)
    return text


def matrices(wide, queries):
    # Swap bits 9 and 10 after the PIN-5 permutation. The eleventh mask uses positions 1984..2015.
    src = (V2 / 'pin5/zk128_pin5.py').read_text()
    src = src[src.index('def weights('):src.index('PINS =')]
    gen = (V2 / 'p11_minor.py').read_text()
    gen = gen[gen.index('def trace('):gen.index('def pack(')]
    gen = gen.replace('range(21)', f'range({queries})')
    if wide:
        for old, new in [('range(10)', 'range(11)'), ('(6, 7)', '(7, 8)'), ('1024','2048'),
                         ('64 if k < 8 else 704', '192 if k < 4 else 320 if k < 8 else 704 if k < 10 else 1664')]:
            src, gen = adapt(src, [(old,new)]), adapt(gen, [(old,new)])
        src = adapt(src, [('basis(a, 9)', 'basis(a, 10)'), ('range(64)', 'range(128)'),
                          ('range(256)', 'range(512)')])
        gen = adapt(gen, [('den**512','den**1024'), ('range(9):\n            v','range(10):\n            v'),
                          ('101+i, 8','101+i, 9')])
    gen = gen.replace('i < 148', f'i < {len(z.J)//16 + 4*queries}')
    scope = dict(vars(z), z=z)
    exec(src, scope)
    z.weights, z.fold_rows = scope['weights'], scope['fold_rows']
    exec(gen, scope)
    return scope['matrices']()


def check(mode, old, queries):
    wide = mode != 'near'
    n = 2048 if wide else 1024
    links = schedule(old, mode)
    masks = sched.derive(links, n//16)['masks']
    z.J = range(n)
    def row(j):
        r = (j & 1024) + ROW(j % 1024)
        return (r & ~1536) | ((r & 512) << 1) | ((r & 1024) >> 1) if wide else r
    z.row = row
    z.selected = lambda j: (((192 <= j < 320 or 448 <= j < 576 or 1984 <= j < 2016) if wide else 64 <= j < 320) or 960 <= j < 1024) and j%16 < 14
    z.I = [1 - ((masks[z.row(j)//16] >> (z.row(j)%16)) & 1) for j in z.J]
    z.S = [j for j in z.J if not z.selected(j)]
    z.H = [j for j in z.J if z.I[j]]
    # Only wholly unused rows, with the last reserved for balancing.
    def spare(r):
        b, i = divmod(r, 16)
        if wide:
            return (b < 84 and i >= 13) or b >= 98
        if b == 62:
            return i not in (0, 1, 6, 9, 12)
        if b == 63:
            return i in (13,15)
        return b < 62 and (i == 15 or (b >= 26 and i >= 13))
    z.B = [j for j in z.J if spare(z.row(j)) and j != n-1]
    assert all(z.I[j] for j in z.J if z.selected(j) or j in z.B) and z.I[-1]
    print(mode, queries, len(z.B), len(z.H), len(z.S), flush=True)
    for label, rank, rows, cols in matrices(wide, queries):
        data = struct.pack('<II',len(rows),len(cols)) + b''.join(
            struct.pack(f'<{len(cols)}I', *(row[j] for j in cols)) for row in rows)
        actual, product = map(int, subprocess.check_output(['./rank'], input=data).split())
        rank += (queries-21)*dict(Mask=4,Trace=4,D=8,Helper=6)[label]
        if wide:
            rank += dict(Mask=0,Trace=0,D=128,Helper=64)[label]
        print(label, len(rows), len(cols), actual, rank, product, hashlib.sha256(data).hexdigest(), flush=True)
        assert actual == rank, label


if __name__ == '__main__':
    subprocess.run(['rustc','--edition=2021','-O','-C','overflow-checks=yes','-o','rank','-'],
                   input=z.ELIM.encode(),check=True)
    old = sched.parse_links(Path('src/crates/aspis-statement/src/pool_v1/f5w24_copy.rs').read_text())
    for mode, q in [('near',21),('pay',21),('merge',21),('pay',18),('pay',17)]:
        check(mode, old, q)
