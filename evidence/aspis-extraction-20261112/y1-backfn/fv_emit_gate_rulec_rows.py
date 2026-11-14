#!/usr/bin/env python3
"""Gate (ix), rules C and D made binding (lead's decisions, 14 November): every call that rule C or rule D lists in an
on-chain emission must name a row of the program's own trust map. A tool record; nothing here is a proof.

Input: the gate's `.listed.tsv` (rule C and D rows), the emission's external template (the Rust name of each listed
callee is the bracketed name of its docstring), and the program's OWN trust maps, read from the soundness lead's
files on branch research (copies with hashes in rulec/inventory/), given with --map in lookup order:
  a map with a `rust_path` column (ASPIS-POOL-EXTERNALS-TRUST-MAP-20261114.tsv for the Pool,
  ASPIS-VERIFIER-SDK-TRUST-MAP-20261114.tsv for the verifier): matched on the exact Rust path;
  a map with an `external` column (ASPIS-EXTERNALS-TRUST-MAP-20261112-r2.tsv, the verifier's std items, written with
  `{impl}` for every impl block): matched after the same normalisation.
No program borrows another program's map. Both rule C and rule D entries are binding (lead, 14 November: rule D was
promoted once sol_log had a row): a listed callee whose Rust path matches no row of the given maps FAILS.
Output: one row per listed callee (rule, Lean callee, Rust path, sites, row, source, status), and a final line
`gate (ix-C rows) <label>: pass|FAIL (<n> listed callees without a row)`.
usage: fv_emit_gate_rulec_rows.py --listed X --funs-external F --map M [--map M2 ...] [--label L]"""
import argparse, re, sys
from collections import defaultdict


def rust_names(path):
    text = open(path, encoding='utf-8').read()
    out = {}
    for m in re.finditer(r'/--\s*\[', text):
        i = m.end() - 1
        depth, j = 0, i
        while j < len(text):
            depth += text[j] == '['
            depth -= text[j] == ']'
            if depth == 0:
                break
            j += 1
        rust = text[i + 1:j]
        end = text.find('-/', j)
        mm = re.compile(r'\s*(?:@\[(?:"(?:\\.|[^"\\])*"|[^\]"])*\]\s*)*(?:axiom|def|opaque)\s+([^\s(:{]+)').match(text, end + 2)
        if mm:
            out[mm.group(1)] = rust
    return out


def norm_impl(p):
    out, depth, i = '', 0, 0
    while i < len(p):
        c = p[i]
        if c == '{':
            if depth == 0:
                out += '{impl}'
            depth += 1
        elif c == '}':
            depth -= 1
        elif depth == 0:
            out += c
        i += 1
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--listed', required=True)
    ap.add_argument('--funs-external', required=True)
    ap.add_argument('--map', action='append', required=True)
    ap.add_argument('--label', default='')
    a = ap.parse_args()
    names = rust_names(a.funs_external)
    maps = []   # (file name, exact?, {key: row})
    for path in a.map:
        lines = open(path, encoding='utf-8').read().splitlines()
        head = lines[0].split('\t')
        exact = 'rust_path' in head
        kc = head.index('rust_path') if exact else head.index('external')
        rc = head.index('trust_row')
        m = {}
        for l in lines[1:]:
            f = l.split('\t')
            if len(f) > max(kc, rc) and f[rc] not in ('-', ''):
                m[f[kc] if exact else f[kc].split(' ')[0]] = f[rc]
        maps.append((path.rsplit('/', 1)[-1], exact, m))
    sites = defaultdict(list)
    for l in list(open(a.listed, encoding='utf-8'))[1:]:
        f = l.rstrip('\n').split('\t')
        sites[(f[0], f[3])].append('%s:%s' % (f[1], f[2]))
    print('rule\tLean callee\tRust path (external template docstring)\tsites\ttrust row\tsource\tstatus')
    missing = 0
    for (rule, callee), ss in sorted(sites.items()):
        rust = names.get(callee)
        row, src = None, None
        if rust is None:
            src = 'no docstring name in the external template'
        else:
            for fname, exact, m in maps:
                key = rust if exact else norm_impl(rust)
                if key in m:
                    row, src = m[key], '%s (%s)' % (fname, 'exact' if exact else key)
                    break
            else:
                src = 'not in the given maps'
        status = 'ok' if row else 'FAIL: no trust row'
        missing += row is None
        print('%s\t%s\t%s\t%d\t%s\t%s\t%s' % (rule, callee, rust or '-', len(ss), row or '-', src, status))
    print('gate (ix-C rows) %s: %s (%d listed callees without a row)' % (a.label, 'pass' if not missing else 'FAIL', missing))
    return 0


if __name__ == '__main__':
    sys.exit(main())
