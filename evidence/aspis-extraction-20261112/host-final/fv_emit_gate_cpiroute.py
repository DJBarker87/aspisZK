#!/usr/bin/env python3
"""Lane R2F gate (iv-c): the cross-program call route, the counterpart of gate (iv) for calls. A tool record, not a
proof. Together with gate (viii') (no account read after a call or write outside a boundary) it shows that the CPI
read boundaries are the only route by which an account is read after a call.
  Source side: every `invoke(`, `invoke_signed(`, `invoke_unchecked(` and `invoke_signed_unchecked(` of
    `solana_program::program` (written `program::...` or the full path) in the program's Aspis crates outside comments,
    with whether the deployed build compiles the line on the host target and on SBF (fv_emit_cfg.py, the program's
    resolved features). A compiled site passes only inside a CPI read boundary of the config (`cpi_read_boundaries`,
    by function name, in the boundary module) or inside one of the config's plain runtime methods (`cpi_runtime_methods`:
    `<impl type>::<method>`, the one-line SDK wrappers of the runtime traits); a site in test code or compiled out is
    listed with that reason; any other compiled site fails.
  LLBC side: every caller, in a function body of the program's LLBC, of `solana_program::program::invoke` or
    `invoke_signed` (and the unchecked forms) must be one of the plain runtime methods; every caller of a CPI read
    boundary must be a runtime method too (the boundaries themselves are opaque, without a body).
  Agreement: the plain-method callers found on the two sides are the same set.
    A compiled site that no LLBC function with a body holds (not reached from the program's root) is listed with that
    reason, as gate (iv) does.
usage: fv_emit_gate_cpiroute.py <tree> <run dir> <program config.json>"""
import json, re, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import fv_emit_cfg as C
tree, run, cfg = Path(sys.argv[1]), Path(sys.argv[2]), json.loads(Path(sys.argv[3]).read_text())
label = cfg['program']
bnd = {b.split('.')[-1] for b in cfg.get('cpi_read_boundaries', []) + cfg.get('return_data_boundaries', [])}
methods = set(cfg.get('cpi_runtime_methods', [])) | {'SolanaPairForestVerifierRuntimeV1::' + b.split('.')[-1] for b in cfg.get('return_data_boundaries', [])}
PAT = re.compile(r'(?:\bprogram::|solana_program::program::)(invoke|invoke_signed|invoke_unchecked|invoke_signed_unchecked)\s*\(')
hf = C.features(run / 'tree' / ('%s-host-pkgfeatures.txt' % label))
sf = C.features(run / 'tree' / ('%s-sbf-pkgfeatures.txt' % label))
# LLBC side
tr = json.load(open(run / label / 'charon' / 'out.llbc'))['translated']
def nm(name):
    out = []
    for e in name:
        if 'Ident' in e: out.append(e['Ident'][0])
        elif 'Impl' in e: out.append('{impl}')
        elif 'Monomorphized' in e: pass
        else: out.append('{%s}' % next(iter(e)))
    return '::'.join(out)
fun = {f['def_id']: f for f in tr['fun_decls'] if f}
names = {i: nm(f['item_meta']['name']) for i, f in fun.items()}
sdk = {i for i, n in names.items() if re.search(r'^solana_program::program::(invoke|invoke_signed|invoke_unchecked|invoke_signed_unchecked)$', n)}
bnd_ids = {i for i, n in names.items() if n.split('::')[-1] in bnd and '::account_write::' in n}
from fv_emit_lean import rel
def fun_span(f):
    sp = f['item_meta']['span']
    sp = sp.get('Untagged', sp) if isinstance(sp, dict) else sp
    if isinstance(sp, dict) and 'Value' in sp: sp = sp['Value'][1]
    sp = sp.get('data', sp) if isinstance(sp, dict) else {}
    files = {x['id']: (x['name'].get('Local') or x['name'].get('Virtual') or '') for x in tr['files'] if x}
    return rel(files.get(sp.get('file_id'), '')), (sp.get('beg') or {}).get('line') or 0, (sp.get('end') or {}).get('line') or 0
SPANS = [(fun_span(f), isinstance(f.get('body'), dict) and bool(f['body']), names[i]) for i, f in fun.items()]
ok = True
src_methods = set()
print('CPI read boundaries: %s; plain runtime methods: %s' % (', '.join(sorted(bnd)) or 'none', ', '.join(sorted(methods)) or 'none'))
for pkg, d in zip(cfg['packages'], cfg['crate_dirs']):
    fh, fs = C.compiled_files(tree, d, hf.get(pkg, set()), 'host'), C.compiled_files(tree, d, sf.get(pkg, set()), 'sbf')
    for p in sorted((tree / d / 'src').rglob('*.rs')):
        text = p.read_text(errors='replace')
        bl = C.blank(text).split('\n')
        ih, isb = C.inactive(text, hf.get(pkg, set()), 'host'), C.inactive(text, sf.get(pkg, set()), 'sbf')
        rp = str(p.relative_to(tree))
        for k, l in enumerate(bl):
            m = PAT.search(l)
            if not m:
                continue
            ln = k + 1
            on_h, on_s = C.compiled(ih, ln) and rp in fh, C.compiled(isb, ln) and rp in fs
            fn = impl = None
            for j in range(k, -1, -1):
                if fn is None:
                    mm = re.search(r'\bfn\s+([A-Za-z_][A-Za-z0-9_]*)', bl[j])
                    if mm: fn = mm.group(1); continue
                if fn is not None:
                    mi = re.match(r'\s*impl\b.*\bfor\s+([A-Za-z_][A-Za-z0-9_]*)', bl[j])
                    if mi: impl = mi.group(1); break
                    if re.match(r'^(pub(\(crate\))?\s+)?(fn|mod|struct|enum|trait)\b', bl[j]): break
            where = 'host %s, SBF %s' % ('compiled' if on_h else 'compiled out', 'compiled' if on_s else 'compiled out')
            qual = ('%s::%s' % (impl, fn)) if impl else fn
            held = sorted((b - a, n, body) for (f, a, b), body, n in SPANS if f == rp and a <= ln <= b)
            if not on_h and not on_s:
                v = 'compiled out at the deployed features'
            elif rp.endswith('account_write.rs') and fn in bnd:
                v = 'CPI read boundary %s (opaque by name)' % fn
            elif qual in methods:
                v = 'plain runtime method %s' % qual
                src_methods.add(qual)
            elif not held or not held[0][2]:
                v = 'not reached from the root (no function of the LLBC holds the line with a body)'
            else:
                v = 'FAIL: a cross-program call outside the boundaries and the plain runtime methods'
                ok = False
            print('  source %s:%d %s in %s (%s): %s' % (rp, ln, m.group(1), qual, where, v))
callers = {}
for i, f in fun.items():
    if not isinstance(f.get('body'), dict):
        continue
    st = [f['body']]
    while st:
        v = st.pop()
        if isinstance(v, dict):
            for c in (v.get('Fun', {}).get('Regular') if isinstance(v.get('Fun'), dict) else None,
                      v.get('Regular', {}).get('kind', {}).get('Fun') if isinstance(v.get('Regular'), dict) and isinstance(v['Regular'].get('kind'), dict) else None):
                if c in sdk or c in bnd_ids:
                    callers.setdefault(names[i], set()).add(names[c])
            st.extend(v.values())
        elif isinstance(v, list):
            st.extend(v)
# a runtime method in the LLBC is `<crate>::<module>::{impl}::<method>`; its impl type is read from the source span
def span_line(i):
    s = fun[i]['item_meta']['span']
    s = s.get('Untagged', s) if isinstance(s, dict) else s
    if isinstance(s, dict) and 'Value' in s: s = s['Value'][1]
    s = s.get('data', s) if isinstance(s, dict) else {}
    files = {f['id']: (f['name'].get('Local') or f['name'].get('Virtual') or '') for f in tr['files'] if f}
    return files.get(s.get('file_id'), ''), (s.get('beg') or {}).get('line')
llbc_methods = set()
for caller, callees in sorted(callers.items()):
    i = next(k for k, n in names.items() if n == caller)
    file, line = span_line(i)
    impl = None
    if file and line:
        try:
            lines = Path(file if file.startswith('/') else tree / file).read_text().split('\n')
            for j in range(line - 1, -1, -1):
                mi = re.match(r'\s*impl\b.*\bfor\s+([A-Za-z_][A-Za-z0-9_]*)', lines[j])
                if mi: impl = mi.group(1); break
                if re.match(r'^(pub(\(crate\))?\s+)?(fn|mod|struct|enum|trait)\b', lines[j]): break
        except OSError:
            pass
    qual = ('%s::%s' % (impl, caller.split('::')[-1])) if impl else caller
    good = qual in methods
    if good and any(names[k] in callees for k in sdk):
        llbc_methods.add(qual)
    if not good:
        ok = False
    print('  LLBC %s (%s) calls %s: %s' % (caller, qual, ', '.join(sorted(callees)), 'plain runtime method' if good else 'FAIL'))
agree = src_methods == llbc_methods
print('  agreement (source plain-method sites of the SDK calls %s; LLBC callers of the SDK calls %s): %s' % (sorted(src_methods), sorted(llbc_methods), 'agree' if agree else 'DISAGREE'))
ok &= agree
print('gate (iv-c) cross-program call route %s: %s' % (label, 'pass' if ok else 'FAIL'))
sys.exit(0 if ok else 1)
