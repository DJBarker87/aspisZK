#!/usr/bin/env python3
"""Lane R2F: which cross-program call items a program's emission holds, read from the LLBC and the raw Lean. A tool
record, not a proof. Lists (1) every LLBC function declaration (with or without a body) whose Rust path names a
cross-program call: a last segment beginning with `invoke` (the SDK calls, the runtime instance methods, the CPI read boundaries), the syscalls
`sol_invoke_signed_c` / `sol_invoke_signed_rust`, or a path segment containing `cpi`; (2) every call site in an LLBC
function body of such a declaration (by callee id); (3) every declaration of the raw external template and Funs.lean
whose Lean name holds `invoke`. With --expect-none the check passes iff all three lists are empty.
usage: fv_emit_no_cpi.py <out.llbc> <raw dir> [--expect-none]"""
import json, re, sys
from pathlib import Path
llbc, raw = sys.argv[1], Path(sys.argv[2])
none = '--expect-none' in sys.argv
tr = json.load(open(llbc))['translated']
def nm(name):
    out = []
    for e in name:
        if 'Ident' in e: out.append(e['Ident'][0])
        elif 'Impl' in e: out.append('{impl}')
        elif 'Monomorphized' in e: pass
        else: out.append('{%s}' % next(iter(e)))
    return '::'.join(out)
CPI = re.compile(r'(^|::)(invoke[a-z_0-9]*|sol_invoke_signed_c|sol_invoke_signed_rust)$|(^|::)[^:]*cpi[^:]*$', re.I)
fun = {f['def_id']: f for f in tr['fun_decls'] if f}
names = {i: nm(f['item_meta']['name']) for i, f in fun.items()}
decls = sorted((n, i) for i, n in names.items() if CPI.search(n))
print('LLBC function declarations: %d; naming a cross-program call: %d' % (len(fun), len(decls)))
for n, i in decls:
    print('  decl %s (%s)' % (n, 'body' if isinstance(fun[i].get('body'), dict) and fun[i]['body'] else 'no body'))
ids = {i for _, i in decls}
sites = []
for i, f in fun.items():
    if not isinstance(f.get('body'), dict):
        continue
    st = [f['body']]
    while st:
        v = st.pop()
        if isinstance(v, dict):
            fn = v.get('Fun')
            if isinstance(fn, dict) and fn.get('Regular') in ids:
                sites.append((names[i], names[fn['Regular']]))
            rg = v.get('Regular')
            if isinstance(rg, dict) and isinstance(rg.get('kind'), dict) and rg['kind'].get('Fun') in ids:
                sites.append((names[i], names[rg['kind']['Fun']]))
            st.extend(v.values())
        elif isinstance(v, list):
            st.extend(v)
for caller, callee in sorted(set(sites)):
    print('  call %s -> %s' % (caller, callee))
lean = []
for fname in ('FunsExternal_Template.lean', 'Funs.lean'):
    for l in (raw / fname).read_text().split('\n'):
        m = re.match(r'^(?:axiom|def|opaque)\s+(\S*invoke\S*)', l)
        if m:
            lean.append((fname, m.group(1)))
for f, n in lean:
    print('  lean %s: %s' % (f, n))
ok = (not decls and not sites and not lean) if none else True
print('cross-program call items: %d declarations, %d call sites, %d Lean declarations%s' % (
    len(decls), len(set(sites)), len(lean), ('; expected none: %s' % ('pass' if ok else 'FAIL')) if none else ''))
sys.exit(0 if ok else 1)
