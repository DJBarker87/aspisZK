"""Generate exact integer specialisations for the packed kernel checker."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import zk128 as z

P = z.P


def trace():
    # Coefficients in ascending order in M[X]/(X^5-X-6).
    class F(tuple):
        def __new__(cls, a):
            if isinstance(a, int):
                a = [a, 0, 0, 0, 0]
            return tuple.__new__(cls, (x % P for x in a))

        def __add__(self, b):
            return F(x+y for x, y in zip(self, F(b)))

        def __sub__(self, b):
            return F(x-y for x, y in zip(self, F(b)))

        def __mul__(self, b):
            c = [0]*9
            for i, x in enumerate(self):
                for j, y in enumerate(F(b)):
                    c[i+j] += x*y
            for i in range(8, 4, -1):
                c[i-4] += c[i]
                c[i-5] += 6*c[i]
            return F(c[:5])

        def __pow__(self, n):
            if n == 0:
                return F(1)
            x = self ** (n//2)
            return x*x*(self if n % 2 else 1)

    one = F(1)
    def field(i):
        return F(17 + (5*i+j)**2 for j in range(5))
    x = [field(i+3) for i in range(10)]
    succ, carry = x.copy(), one
    for k in reversed(range(10)):
        succ[k] = x[k]+carry-x[k]*carry*2
        carry = carry*x[k]
    flip = x.copy()
    for k in (6, 7):
        flip[k] = one-x[k]
    rows = []
    for point in (x, succ, flip):
        v = [one]
        for t in reversed(point):
            v = [y*(one-t) for y in v]+[y*t for y in v]
        rows.append([v[z.row(j)] for j in z.J])
    mask = [F(0)]*1024
    for k, t in enumerate(x):
        for h in range(28):
            mask[(64 if k < 8 else 704)+32*k+h+2*(h//14)] = t**h
    rows.append(mask)
    for i in range(3):
        t = field(i)
        den = one+t*t
        inv = den**(P**5-2)
        assert inv*den == one
        a, b = (one-t*t)*inv, t*inv*2
        v = [den**512]
        for _ in range(9):
            v += [u*a for u in v]
            a = a*a*2-one
        rows.append([y for u in v for y in (u, u*b)])
    return [[y[k] for y in row] for k in range(5) for row in rows]


def matrices():
    nodes = [z.basis(101+i, 8) for i in range(21)]
    leaves = [[v[j//4] if j % 4 == s else 0 for j in z.J] for v in nodes for s in range(4)]
    raw = [z.I, *z.weights(0)]
    indiv = raw+leaves
    yield 'Mask', 91, indiv, z.S
    for label, rank, a, b, cols in [('D',319,11,13,z.S), ('Helper',209,0,0,z.H)]:
        rows = indiv.copy()
        for i, v in enumerate(z.fold_rows(raw, nodes, (23,a), (31,b))):
            factor = 1 if i < 148 else pow(4 if i%2 == 0 else 16, -1, P)
            for k in range(2 if a else 1):
                rows.append([x[k]*factor % P for x in v])
        yield label, rank, rows, cols
    yield 'Trace', 119, [[(r[j]-z.I[j]*r[-1]) % P for j in z.J] for r in trace()+leaves], z.B


def pack(v):
    assert all(0 <= x < P for x in v)
    return hex(sum(x << (72*i) for i, x in enumerate(v)))


def generate(label, n, rows, cols, exe):
    data = struct.pack('<II', len(rows), len(cols)) + b''.join(
        struct.pack(f'<{len(cols)}I', *(v[j] for j in cols)) for v in rows)
    r, c, *inv = map(json.loads, subprocess.check_output([exe], input=data).splitlines())
    assert len(set(r)) == len(set(c)) == len(inv) == n and all(len(v) == n for v in inv)
    if label == 'Trace':
        # Preserve increasing row order and permute inverse columns accordingly.
        inv = [inv[r.index(j)] for j in range(n)]
        r = list(range(n))
    print(label, len(rows), len(cols), n, hashlib.sha256(data).hexdigest())
    a = [pack([rows[i][cols[j]] for j in c]) for i in r]
    b = [pack(v[::-1]) for v in inv]
    def table(name, values):
        return f'def {name} : Table := fun i => ([\n  ' + ',\n  '.join(values) + '] : List ℕ).getD i 0\n'
    imp, bands, proof = 'Certificate', '', 'by decide +kernel'
    if n > 91:
        imp = 'Chunk'
        for i in range(0, n, 8):
            m = min(8, n-i)
            bands += f'theorem slice{i} : band {n} lhs rhs {i} {m} = true := by decide +kernel\n'
            if i == 0:
                continue
            prev = 'slice0' if i == 8 else f'first{i}'
            bands += (f'theorem first{i+m} : band {n} lhs rhs 0 {i+m} = true :=\n'
                      f'  plus {n} lhs rhs {i} {m} {prev} slice{i}\n')
        proof = f'endBand {n} lhs rhs first{n}'
    return f'''import P11.{imp}

namespace V2.ZK.Packed.{label}
set_option maxRecDepth 4096
def rows : List ℕ := {r}
def columns : List ℕ := {c}
{table("lhs", a)}
{table("rhs", b)}
{bands}theorem nonzero : (matrix {n} lhs).det ≠ 0 :=
  certified {n} lhs rhs (by decide) (by decide) ({proof})

#print axioms nonzero
end V2.ZK.Packed.{label}
'''


if __name__ == '__main__':
    cli = argparse.ArgumentParser()
    cli.add_argument('directory', type=Path)
    cli.add_argument('--check', action='store_true')
    args = cli.parse_args()
    args.directory.mkdir(exist_ok=True, parents=True)
    exe = args.directory.resolve() / 'inverse'
    subprocess.run(['rustc', '+1.94.1', '--edition=2021', '-O', '-C', 'overflow-checks=yes',
                    'p11_inverse.rs', '-o', exe], check=True)
    for item in matrices():
        record = generate(*item, exe)
        path = args.directory / (item[0]+'.lean')
        if args.check:
            if path.read_text() != record:
                raise ValueError(path)
        else:
            path.write_text(record)
