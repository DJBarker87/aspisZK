"""Reconstruct per-PC visit counts from LiteSVM control flow and PIN-6 ELFs."""
from collections import Counter
import csv
from hashlib import sha256
import json
from pathlib import Path
import struct
import sys
from model import payments, HERE, COUNTS, check

NOOP = '79ece80b350da5e04b53288585a3b5ba662019227d52f443c716c4c0b94387c9'
TOKEN = '53e587eee80c786bcfba1450397d92179a0f01def776d19fb4ddf690d64431cc'
SHA = '0x11f49d86'
CREATE = '0x9377323c'
FIND = '0x48504a38'
INVOKE = '0xd7449092'
MEM = {'0x717cc4a3', '0x3770fb22', '0x5fdcde31', '0xb6fc1a11'}
OTHER = {'0xd56b5fe9', '0xa226d3eb', '0xbf7188f6', '0x85532d94', '0x5d2245e4'}


def text_section(buf):
    base = struct.unpack_from('<Q', buf, 40)[0]
    for i in range(struct.unpack_from('<H', buf, 60)[0]):
        flags, _, at, size = struct.unpack_from('<4Q', buf, base+64*i+8)
        if flags & 4:
            return list(struct.iter_unpack('<BBhi', buf[at:at+size]))
    raise ValueError('missing executable section')


def visits(trace, code, edges):
    incoming = Counter({trace['start']: 1})
    departures = Counter()
    for a, b, n in trace['jumps']:
        op, reg, offset, imm = code[a]
        assert op & 7 == 5 and n > 0 and -1 <= b < len(code)
        if op == 0x85:
            assert b == a + 1 + (imm if reg == 16 else 0)
        elif op not in (0x95, 0x8d):
            assert b == a+1+offset or (op != 5 and b == a+1)
        departures[a] += n
        incoming[b] += n
        edges[a, b] += n
    assert incoming[-1] == 1
    counts = [0]*len(code)
    for pc, (op, reg, _, _) in enumerate(code):
        n = incoming[pc]
        if op & 7 == 5:
            assert n == departures[pc]
        else:
            incoming[pc+1] += n
        if op:  # LDDW consumes the following slot without another VM step.
            counts[pc] = n
    assert sum(counts) == trace['total']
    calls = Counter()
    memory = 0
    for pc, key, _, _, size, _, n in trace['calls']:
        op, reg, _, imm = code[pc]
        assert op == 0x85 and reg == 0 and int(key, 16) == imm & 0xffffffff
        calls[key] += n
        if key in MEM:
            memory += max(10, size//250)*n
    assert set(calls) <= MEM | OTHER | {SHA, CREATE, FIND, INVOKE}
    assert sum(calls.values()) == sum(counts[i] for i, x in enumerate(code) if x[:2] == (133, 0))
    return counts, calls, memory


def audit(work):
    pins = list(csv.DictReader((HERE.parent/'pin18/pin18-elf.tsv').open(), delimiter='\t'))[:2]
    code = {}
    for pin in pins:
        buf = (work/'elf'/pin['artifact']).read_bytes()
        assert sha256(buf).hexdigest() == pin['sha256']
        code[pin['sha256']] = text_section(buf)
    pool, verifier = code
    edges = {pool: Counter(), verifier: Counter()}
    rows = []
    for name, bump, _ in payments():
        traces = json.loads((work/(name+'.json')).read_text())
        by_hash = Counter(t['elf'] for t in traces)
        assert by_hash[verifier] == 1 and set(by_hash) <= {pool, verifier, TOKEN, NOOP}
        assert by_hash[pool] == by_hash[NOOP] <= 1
        assert all(t['total'] == (306 if t['elf'] == NOOP else 105)
                   for t in traces if t['elf'] in (NOOP, TOKEN))
        def get(h):
            trace = next(t for t in traces if t['elf'] == h)
            return visits(trace, code[h], edges[h])
        v, vc, vm = get(verifier)
        p, pc, pm = get(pool) if by_hash[pool] else ([], Counter(), 0)
        parents = sum(v[i] for i in range(4492, 5944) if code[verifier][i][:2] == (133, 0))
        assert vc[SHA] == 245 + parents + v[6092] + 2*v[8683], (vc[SHA], parents)
        assert pc[SHA] == 4*by_hash[pool]
        assert v[8683] == v[8692] and v[8724] <= 1070
        odd = 2*(v[5619]+v[5780]) + v[4509]+v[4618]
        rows.append(dict(case=name, bump=bump, verifier=sum(v), vmem=vm, vpda=vc[CREATE],
                         ood=v[6092], blocks=v[8683], parents=parents, pool=sum(p), pmem=pm,
                         ppda=pc[CREATE], find=pc[FIND], invokes=pc[INVOKE], tokens=by_hash[TOKEN],
                         odd=odd, sort=sum(v[2119:2186])))
    # Include arms with zero visits, even in routines outside ASQ2.
    # Dynamic call/return targets are listed only when executed.
    for h, xs in code.items():
        for i, (op, reg, offset, imm) in enumerate(xs):
            if op & 7 != 5 or op in (0x95, 0x8d):
                continue
            if op == 0x85:
                edges[h][i, i+1+(imm if reg == 16 else 0)] += 0
            else:
                edges[h][i, i+1+offset] += 0
                if op != 5:
                    edges[h][i, i+1] += 0
    with (work/'branches.tsv').open('w') as f:
        print('program', 'pc', 'opcode', 'offset', 'immediate', 'successor', 'visits', sep='\t', file=f)
        for h, xs in code.items():
            for (i, target), n in sorted(edges[h].items()):
                op, _, offset, imm = xs[i]
                print(h[:8], i, hex(op), offset, imm, target, n, sep='\t', file=f)
    with (work/'counts.tsv').open('w') as f:
        writer = csv.DictWriter(f, rows[0], delimiter='\t', lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)
    if COUNTS.exists():
        assert COUNTS.read_bytes() == (work/'counts.tsv').read_bytes()
        check()


if __name__ == '__main__':
    audit(Path(sys.argv[1]))
