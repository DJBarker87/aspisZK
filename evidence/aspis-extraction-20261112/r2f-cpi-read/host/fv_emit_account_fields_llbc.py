#!/usr/bin/env python3
"""Lane R2F, cross-check of gate (viii'): the account FIELD reads seen by type in the LLBC against those seen in the
emitted Lean text. A tool record, not a proof.

Gate (viii') (fv_emit_read_after_call.py) recognises a read of an account field in the emitted Lean by its text,
`v.owner`, `v.is_signer`, `v.is_writable`, `v.executable`, `v.lamports`, `v.data` on a local `v`. The text does not
carry types, so this script checks the scan against the LLBC, where every field projection names the type of the
place it projects from:

1. LLBC side. Every function with a body whose Rust path starts with one of the given crate prefixes is walked; every
   place projection `Field(_, k)` whose base place has the type `solana_account_info::AccountInfo` (resolved through
   Charon's hash-consed type table by context, as fv_emit_gate_types.py does) is recorded with the field's name.
2. Lean side. The raw Funs.lean is cut into declaration blocks (fv_emit_lean.blocks); a block's text is scanned with
   the gate's own FIELD pattern on local heads.
3. Matching by source file and first line (the rule of fv_emit_complete.py). For every LLBC function that projects
   AccountInfo fields: the set of those field names must be contained in the set the text scan finds in the emitted
   block(s) of that function (Aeneas may emit a function once or split into several blocks; every block of the same
   file and first line counts). A field the LLBC projects and the text scan does not see is a MISS and fails the check.
   An LLBC function that has no emitted block is listed (not emitted; nothing to scan).
4. Name uniqueness. Every structure of the given Types.lean files that has a field with one of the six names is
   listed. The text scan counts such projections on any type, so a structure other than AccountInfo with these names
   can only add reads (stricter); the list shows which ones exist.
Exit 0 iff no MISS.

usage: fv_emit_account_fields_llbc.py <out.llbc> <Funs.lean> <Types.lean> <crate prefix>[,<prefix>...]"""
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fv_emit_lean import blocks, rel
from fv_emit_read_after_call import FIELD, FIELDS

llbc_path, funs_path, types_path, prefixes = sys.argv[1], sys.argv[2], sys.argv[3], tuple(sys.argv[4].split(','))
raw = json.load(open(llbc_path))
tr = raw['translated']


def nm(name):
    out = []
    for e in name:
        if 'Ident' in e:
            out.append(e['Ident'][0])
        elif 'Impl' in e:
            out.append('{impl}')
        elif 'Monomorphized' in e:
            pass
        else:
            out.append('{%s}' % next(iter(e)))
    return '::'.join(out)


TY_KEYS = {'Adt', 'TypeVar', 'Literal', 'Never', 'Ref', 'RawPtr', 'TraitType', 'DynTrait', 'FnPtr', 'FnDef',
           'PtrMetadata', 'Array', 'Slice', 'Error'}
TY = {}


def collect(x):
    stack = [x]
    while stack:
        v = stack.pop()
        if isinstance(v, dict):
            for k, w in v.items():
                if k in ('HashConsedValue', 'Value') and isinstance(w, list) and len(w) == 2 and isinstance(w[0], int):
                    pl = w[1]
                    if isinstance(pl, dict) and len(pl) == 1 and next(iter(pl)) in TY_KEYS:
                        TY.setdefault(w[0], pl)
                stack.append(w)
        elif isinstance(v, list):
            stack.extend(v)


collect(raw)


def resolve_ty(t):
    for _ in range(64):
        if isinstance(t, dict) and len(t) == 1 and 'Deduplicated' in t:
            t = TY.get(t['Deduplicated'])
            continue
        if isinstance(t, dict) and len(t) == 1 and 'Value' in t and isinstance(t['Value'], list):
            t = t['Value'][1]
            continue
        return t
    return t


def adt_id(t):
    t = resolve_ty(t)
    if isinstance(t, dict) and 'Adt' in t and isinstance(t['Adt'], dict):
        i = t['Adt'].get('id')
        i = i.get('Adt') if isinstance(i, dict) else i
        return i if isinstance(i, int) else None
    return None


ai_ids, ai_fields = set(), {}
for t in tr['type_decls']:
    if not t:
        continue
    if nm(t['item_meta']['name']) == 'solana_account_info::AccountInfo':
        ai_ids.add(t['def_id'])
        fields = t['kind'].get('Struct') if isinstance(t['kind'], dict) else None
        ai_fields[t['def_id']] = [f.get('name') for f in (fields or [])]
if not ai_ids:
    print('AccountInfo type not found in the LLBC'); sys.exit(2)


def span_of(item):
    s = item['item_meta']['span']
    s = s.get('Untagged', s) if isinstance(s, dict) else s
    for _ in range(4):
        if isinstance(s, dict) and 'Value' in s and isinstance(s['Value'], list):
            s = s['Value'][1]
        if isinstance(s, dict) and 'Untagged' in s:
            s = s['Untagged']
    s = s.get('data', s) if isinstance(s, dict) else {}
    files = {f['id']: (f['name'].get('Local') or f['name'].get('Virtual') or '') for f in tr['files'] if f}
    return rel(files.get(s.get('file_id'), '')), (s.get('beg') or {}).get('line')


def field_reads(body):
    found = set()
    stack = [body]
    while stack:
        v = stack.pop()
        if isinstance(v, dict):
            p = v.get('Projection')
            if isinstance(p, list) and len(p) == 2 and isinstance(p[1], dict) and 'Field' in p[1]:
                base = p[0]
                i = adt_id(base.get('ty')) if isinstance(base, dict) else None
                if i in ai_ids:
                    k = p[1]['Field'][1]
                    names = ai_fields[i]
                    if isinstance(k, int) and k < len(names):
                        found.add(names[k])
            stack.extend(v.values())
        elif isinstance(v, list):
            stack.extend(v)
    return found


llbc_rows = []
for f in tr['fun_decls']:
    if not f or not isinstance(f.get('body'), dict):
        continue
    name = nm(f['item_meta']['name'])
    if not name.startswith(prefixes):
        continue
    fr = field_reads(f['body']) & set(FIELDS)
    if fr:
        file, line = span_of(f)
        llbc_rows.append((name, file, line, fr))

bl = blocks(funs_path)
by_src = {}
for b in bl:
    if b['kind'] in ('def', 'impl_def', 'abbrev') and b['file']:
        by_src.setdefault((rel(b['file']), b['a']), []).append(b)


def lean_fields(text):
    out = set()
    for m in FIELD.finditer(text):
        out.add(m.group(3))
    return out


miss = 0
print('AccountInfo type ids %s, fields %s' % (sorted(ai_ids), ai_fields[min(ai_ids)]))
print('LLBC functions (prefix %s) that project AccountInfo fields: %d' % (','.join(prefixes), len(llbc_rows)))
for name, file, line, fr in sorted(llbc_rows, key=lambda r: (r[1], r[2] or 0)):
    bs = by_src.get((file, line), [])
    if not bs:
        print('  not emitted  %s (%s:%s) fields %s' % (name, file, line, ','.join(sorted(fr))))
        continue
    lf = set()
    for b in bs:
        lf |= lean_fields(b['text'])
    missing = fr - lf
    if missing:
        miss += 1
        print('  MISS        %s (%s:%s) LLBC %s, text scan %s; not seen: %s' % (name, file, line, ','.join(sorted(fr)),
              ','.join(sorted(lf)) or '-', ','.join(sorted(missing))))
    else:
        print('  seen        %s (%s:%s) -> %s: %s' % (name, file, line, ', '.join(b['lean'] for b in bs), ','.join(sorted(fr))))
print('structures of %s with a field named %s:' % (types_path, '/'.join(FIELDS)))
cur = None
for l in open(types_path).read().split('\n'):
    m = re.match(r'^structure\s+(\S+)', l)
    if m:
        cur = m.group(1)
        continue
    fm = re.match(r'^\s+([A-Za-z_][A-Za-z0-9_]*)\s*:', l)
    if cur and fm and fm.group(1) in FIELDS:
        print('  %s.%s' % (cur, fm.group(1)))
    if l and not l[0].isspace():
        cur = cur if l.startswith('structure') else None
print('account field cross-check (LLBC by type against the text scan): %s (%d miss)' % ('pass' if miss == 0 else 'FAIL', miss))
sys.exit(0 if miss == 0 else 1)
