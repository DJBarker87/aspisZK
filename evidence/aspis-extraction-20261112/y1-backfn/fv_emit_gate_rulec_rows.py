#!/usr/bin/env python3
"""Gate (ix), rule C made binding (lead's decision, 14 November): every call that rule C lists in an on-chain emission
must name a row of the trust inventory. A tool record; nothing here is a proof.

Input: the gate's `.listed.tsv` (rule C and D rows), the emission's external template (the Rust name of each listed
callee is the bracketed name of its docstring), and the inventory, read from the soundness lead's files on branch
research (copies with hashes in rulec/inventory/):
  --pool-map   ASPIS-POOL-EXTERNALS-TRUST-MAP-20261114.tsv  (rust_path -> trust_row, exact Rust path)
  --r2-map     ASPIS-EXTERNALS-TRUST-MAP-20261112-r2.tsv    (verifier std externals; `external` written with
               `{impl}` for every impl block: matched after the same normalisation)
  --functions  ASPIS-TRUST-ROWS-20261112.functions.tsv      (the functions the rows document names, with the line)
Lookup order: the pool map (exact), the r2 map (normalised), the functions table (exact). A rule C entry whose callee
matches none has no row: FAIL. Rule D entries are mapped the same way and reported, not judged.
Output: one row per listed callee (rule, Lean callee, Rust path, sites, row, source, status), and a final line
`gate (ix-C rows) <label>: pass|FAIL (<n> rule-C callees without a row)`.
usage: fv_emit_gate_rulec_rows.py --listed X --funs-external F --pool-map M --r2-map R --functions T [--label L]"""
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
    ap.add_argument('--pool-map', required=True)
    ap.add_argument('--r2-map', required=True)
    ap.add_argument('--functions', required=True)
    ap.add_argument('--label', default='')
    a = ap.parse_args()
    names = rust_names(a.funs_external)
    pool = {}
    for l in list(open(a.pool_map, encoding='utf-8'))[1:]:
        f = l.rstrip('\n').split('\t')
        if len(f) > 3:
            pool[f[0]] = f[3]
    r2 = {}
    for l in list(open(a.r2_map, encoding='utf-8'))[1:]:
        f = l.rstrip('\n').split('\t')
        if len(f) > 2 and f[2] not in ('-', ''):
            r2[f[0].split(' ')[0]] = f[2]
    fun = {}
    for l in list(open(a.functions, encoding='utf-8'))[1:]:
        f = l.rstrip('\n').split('\t')
        fun[f[0]] = f[1]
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
        elif rust in pool:
            row, src = pool[rust], 'ASPIS-POOL-EXTERNALS-TRUST-MAP-20261114.tsv (exact)'
        elif norm_impl(rust) in r2:
            row, src = r2[norm_impl(rust)], 'ASPIS-EXTERNALS-TRUST-MAP-20261112-r2.tsv (%s)' % norm_impl(rust)
        elif rust in fun:
            row, src = fun[rust], 'ASPIS-TRUST-ROWS-20261112.md (functions table)'
        else:
            src = 'not in the inventory'
        if rule == 'C':
            status = 'ok' if row else 'FAIL: no trust row'
            missing += row is None
        else:
            status = 'D (reported, not judged)' + ('' if row else ': no trust row')
        print('%s\t%s\t%s\t%d\t%s\t%s\t%s' % (rule, callee, rust or '-', len(ss), row or '-', src, status))
    print('gate (ix-C rows) %s: %s (%d rule-C callees without a row)' % (a.label, 'pass' if not missing else 'FAIL', missing))
    return 0


if __name__ == '__main__':
    sys.exit(main())
