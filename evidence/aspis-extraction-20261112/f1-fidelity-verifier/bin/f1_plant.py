#!/usr/bin/env python3
"""F1: planted violations for the comparator (bin/f1_compare.py), each must be reported.
usage: f1_plant.py program <copy of a program run dir>    six plants (Lean result, Lean log, Lean return data
                                                          byte, Lean write order, Rust log, Rust lamports)
       f1_plant.py selftest <copy of selftest-lean.txt>   one changed curve verdict and one changed utf8 line
       f1_plant.py verify <copy of a verify run dir>       one Lean verdict, one Rust verdict, one Lean digest count
       f1_plant.py digests <copy of a digest file>         one changed output byte in the middle of the file"""
import json, os, sys

def program(d):
    os.chdir(d)
    j = json.loads(open('transfer-settle.lean.json').read()); j['result'] = 'Err(InvalidAccountData)'
    open('transfer-settle.lean.json', 'w').write(json.dumps(j) + '\n')
    s = open('transfer-cert-settle.lean.err').read()
    open('transfer-cert-settle.lean.err', 'w').write('\n'.join(l for l in s.splitlines() if 'F1REC\tlog' not in l) + '\n')
    out = []
    for l in open('withdrawal-settle.lean.err').read().splitlines():
        if l.startswith('F1REC\treturn\t') and len(l.split('\t')[2]) > 10:
            p = l.split('\t'); h = p[2]; p[2] = h[:20] + ('0' if h[20] != '0' else '1') + h[21:]; l = '\t'.join(p)
        out.append(l)
    open('withdrawal-settle.lean.err', 'w').write('\n'.join(out) + '\n')
    s = open('transfer-close.lean.err').read().splitlines()
    w = [l for l in s if l.startswith('F1REC\twrite')]; o = [l for l in s if not l.startswith('F1REC\twrite')]
    open('transfer-close.lean.err', 'w').write('\n'.join(o + [w[1], w[0], w[2]]) + '\n')
    s = open('withdrawal-node-settle.rust.stdout').read()
    open('withdrawal-node-settle.rust.stdout', 'w').write(s.replace('Merkle', 'Query'))
    j = json.loads(open('withdrawal-close.rust.json').read())
    for a in j['after']:
        if a['lamports'] == 300317160: a['lamports'] += 1
    open('withdrawal-close.rust.json', 'w').write(json.dumps(j) + '\n')

def selftest(f):
    ls = open(f).read().splitlines()
    for i, l in enumerate(ls):
        if l.startswith('curve\t7\t'): ls[i] = l[:-4] + ('false' if l.endswith('true') else 'true ').strip()
        if l.startswith('utf8\t11\t'): ls[i] = l + 'x'
    open(f, 'w').write('\n'.join(ls) + '\n')

def verify(d):
    for side, k in (('lean', 0), ('rust', 1)):
        p = os.path.join(d, 'verify-%s.jsonl' % side)
        rows = [json.loads(l) for l in open(p) if l.strip()]
        rows[5 + k]['result'] = 'Err(Transcript)'
        if side == 'lean' and 'digests' in rows[0]: rows[0]['digests'] += 1
        open(p, 'w').write(''.join(json.dumps(r) + '\n' for r in rows))

def digests(f):
    ls = open(f).read().splitlines(); i = len(ls) // 2
    a, b = ls[i].rsplit('\t', 1); ls[i] = a + '\t' + ('0' if b[0] != '0' else '1') + b[1:]
    open(f, 'w').write('\n'.join(ls) + '\n')

{'program': program, 'selftest': selftest, 'verify': verify, 'digests': digests}[sys.argv[1]](sys.argv[2])
