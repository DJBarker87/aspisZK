#!/usr/bin/env python3
"""Y2 inventory: the definitions of the translator's Lean library (Aeneas 0d21a9ec, backends/lean/Aeneas) that an
emission reaches and that take or yield a mutable borrow. A tool record; nothing here is a proof.

usage: y2_inventory.py <label> <out.llbc> <raw dir> <namespace> <library root (backends/lean)> <out dir> [<prefix>]

Two independent sources, both written out, then joined:
  LLBC side   every call from a body of the emission's own crates (names starting with <prefix>, default `aspis_`)
              to a function outside them whose Rust signature, read from the LLBC with hash-consed types resolved by
              context (types through the type table only), holds `&mut` or a mutable iterator type in an input or
              in the output. Recorded: callee Rust name, the callee signature instantiated with the call's generic
              types, the caller. Calls through a generic trait clause (kind Trait) are listed with the trait method.
  Lean side   every identifier of the raw Funs.lean that resolves (as Lean resolves it under `namespace <ns>` with
              `open Aeneas Aeneas.Std`) to a declaration of the library and not of the emission itself, then the
              closure of that set over the library's own declaration bodies (a library definition that calls
              another, an instance whose field is another definition). A reached library definition is flagged
                M1  its rust_fun / rust_trait_impl / rust_type pattern holds `mut` (`&'a mut`, IterMut, index_mut, ...);
                M2  its Lean result type holds a function arrow: the translator's form of a returned mutable borrow
                    (a backward function);
                M3  it is the library form of an LLBC call above: same method name and same receiver head type
                    (the first input with references removed: Slice, Array, Vec, IterMut, Range, ...).
              Library definitions that the Lean side reaches directly carry the emitted declarations that name them
              (with the Rust path from the doc comment).
Outputs in <out dir>/<label>/: llbc-mut-calls.tsv, lean-libref.tsv (every reached library declaration),
inventory.tsv (flagged rows), summary.txt. LLBC calls that match no library definition are listed in
llbc-mut-calls.tsv with the emission's external (FunsExternal) name when there is one, else UNMATCHED."""
import json, re, sys, collections
from pathlib import Path

label, LLBCP, RAW, NS, LIB, OUT = sys.argv[1:7]
PRE = sys.argv[7] if len(sys.argv) > 7 else 'aspis_'
OUT = Path(OUT) / label
OUT.mkdir(parents=True, exist_ok=True)

# ------------------------------------------------------------------------------------------------ LLBC side
doc = json.load(open(LLBCP))
tr = doc['translated']
TY_KEYS = {'Adt', 'TypeVar', 'Literal', 'Scalar', 'Bool', 'Char', 'Str', 'Float', 'Never', 'Ref', 'RawPtr', 'TraitType', 'DynTrait', 'FnPtr', 'FnDef', 'PtrMetadata', 'Array', 'Slice', 'Error'}
TY, OTHER = {}, {}
stack = [doc]
while stack:   # Charon 454586e9 hash-conses each kind in its own table with overlapping ids: keep types apart
    v = stack.pop()
    if isinstance(v, dict):
        for k, w in v.items():
            if k in ('HashConsedValue', 'Value') and isinstance(w, list) and len(w) == 2 and isinstance(w[0], int):
                pl = w[1]
                if isinstance(pl, dict) and len(pl) == 1 and next(iter(pl)) in TY_KEYS: TY.setdefault(w[0], pl)
                elif not (isinstance(pl, dict) and 'data' in pl and 'file_id' in pl.get('data', {})): OTHER.setdefault(w[0], pl)
            stack.append(w)
    elif isinstance(v, list): stack.extend(v)
del stack


def ty(x):
    """resolve a type node to its payload (one-key dict)"""
    while isinstance(x, dict):
        if len(x) == 1 and 'Deduplicated' in x: x = TY.get(x['Deduplicated'], {'Error': 'dedup?'}); continue
        if len(x) == 1 and 'Value' in x and isinstance(x['Value'], list): x = x['Value'][1]; continue
        if 'HashConsedValue' in x: x = x['HashConsedValue'][1]; continue
        return x
    return {'Error': str(x)}


def oth(x):
    while isinstance(x, dict):
        if len(x) == 1 and 'Deduplicated' in x: x = OTHER.get(x['Deduplicated'], {}); continue
        if len(x) == 1 and 'Value' in x and isinstance(x['Value'], list): x = x['Value'][1]; continue
        return x
    return x


def nm(name):
    out = []
    for e in name:
        if 'Ident' in e: out.append(e['Ident'][0])
        elif 'Impl' in e:
            im = e['Impl']
            if 'Ty' in im: out.append('{%s}' % rty(im['Ty'].get('skip_binder')))
            elif 'Trait' in im:
                t = impls.get(im['Trait'])
                if t:
                    it = t['impl_trait']; tys = (it.get('generics') or {}).get('types', [])
                    out.append('{impl %s for %s}' % (tname.get(it['id'], '?'), rty(tys[0]) if tys else '?'))
                else: out.append('{impl}')
            else: out.append('{impl}')
        elif 'Monomorphized' in e: pass
        else: out.append('{%s}' % next(iter(e)))
    return '::'.join(out)


LIT = {'Bool': 'bool', 'Char': 'char', 'Str': 'str'}
def rty(x, sub=None, depth=0):
    if depth > 12: return '..'
    t = ty(x); k = next(iter(t), 'Error'); v = t.get(k)
    r = lambda y: rty(y, sub, depth + 1)
    if k in ('Scalar', 'Bool', 'Char', 'Str', 'Float'):
        m = re.search(r'"(Usize|Isize|U8|U16|U32|U64|U128|I8|I16|I32|I64|I128)"', json.dumps(v))
        return m.group(1).lower() if m else k.lower()
    if k == 'Literal':
        if isinstance(v, str): return LIT.get(v, v.lower())
        s = json.dumps(v)
        m = re.search(r'"(Usize|Isize|U8|U16|U32|U64|U128|I8|I16|I32|I64|I128)"', s)
        return m.group(1).lower() if m else ('bool' if 'Bool' in s else s)
    if k == 'Ref': return '&' + ('mut ' if v[2] == 'Mut' else '') + r(v[1])
    if k == 'RawPtr': return '*' + ('mut ' if v[1] == 'Mut' else 'const ') + r(v[0])
    if k == 'Array': return '[%s; %s]' % (r(v[0]), cg(v[1]))
    if k == 'Slice': return '[%s]' % r(v[0] if isinstance(v, list) else v)
    if k == 'TypeVar':
        i = v.get('Free', v.get('Bound')) if isinstance(v, dict) else v
        i = i[-1] if isinstance(i, list) else i
        if sub is not None and isinstance(i, int) and i < len(sub) and isinstance(v, dict) and 'Free' in v: return sub[i]
        return 'T%s' % i
    if k == 'Adt':
        a = v.get('id'); g = v.get('generics') or {}
        args = [r(y) for y in g.get('types', [])] + [cg(c) for c in g.get('const_generics', [])]
        if a == 'Tuple' or (isinstance(a, dict) and 'Tuple' in a) or v.get('builtin') == 'Tuple': return '(' + ', '.join(args) + ')'
        if v.get('builtin'): n = str(v['builtin'])
        elif isinstance(a, int): n = tname_ty.get(a, '?')
        elif isinstance(a, dict) and 'Adt' in a: n = tname_ty.get(a['Adt'], '?')
        elif isinstance(a, dict) and 'Builtin' in a: n = str(a['Builtin'])
        else: n = str(a)
        return n.split('::')[-1] + ('<%s>' % ', '.join(args) if args else '')
    if k == 'TraitType': return '<assoc %s>' % (v[-1] if isinstance(v, list) else '?')
    return k


def cg(c):
    c = oth(c) if isinstance(c, dict) else c
    s = json.dumps(c)
    m = re.search(r'"Value":\s*(\d+)|"(?:Usize|U\w+)":\s*"?(\d+)', s)
    if m: return m.group(1) or m.group(2)
    m = re.search(r'"name":\s*"(\w+)"', s)
    return m.group(1) if m else 'N'


tname_ty = {t['def_id']: '::'.join(e['Ident'][0] for e in t['item_meta']['name'] if 'Ident' in e) for t in tr['type_decls'] if t}
tname = {t['def_id']: '::'.join(e['Ident'][0] for e in t['item_meta']['name'] if 'Ident' in e) for t in tr['trait_decls'] if t}
impls = {t['def_id']: t for t in tr['trait_impls'] if t}
fun = {f['def_id']: f for f in tr['fun_decls'] if f}
fname = {i: nm(f['item_meta']['name']) for i, f in fun.items()}
MUTN = re.compile(r'(^|::)(IterMut|ChunksMut|ChunksExactMut|RChunksMut|RChunksExactMut|RefMut)$')


def has_mut(x, depth=0):
    if depth > 40: return False
    t = ty(x); k = next(iter(t), 'Error'); v = t.get(k)
    if k == 'Ref': return v[2] == 'Mut' or has_mut(v[1], depth + 1)
    if k == 'RawPtr': return v[1] == 'Mut' or has_mut(v[0], depth + 1)
    if k == 'Array': return has_mut(v[0], depth + 1)
    if k == 'Slice': return has_mut(v[0] if isinstance(v, list) else v, depth + 1)
    if k == 'Adt':
        a = v.get('id')
        a = a.get('Adt') if isinstance(a, dict) else a
        if isinstance(a, int) and not v.get('builtin') and MUTN.search(tname_ty.get(a, '')): return True
        return any(has_mut(y, depth + 1) for y in (v.get('generics') or {}).get('types', []))
    return False


def head(x, sub):
    """receiver head: the first input with references removed; an ADT by its full path"""
    t = ty(x)
    while next(iter(t), '') == 'Ref': t = ty(t['Ref'][1])
    k = next(iter(t), '')
    if k == 'Adt' and not t['Adt'].get('builtin') and isinstance(t['Adt'].get('id'), int): return tname_ty.get(t['Adt']['id'], '?')
    if k == 'TypeVar' and sub is not None:
        v = t['TypeVar']; i = v.get('Free') if isinstance(v, dict) else None
        if isinstance(i, int) and i < len(sub): return re.split(r'[<(]', re.sub(r'^(&(mut )?)+', '', sub[i]), 1)[0]
    s = re.sub(r'^(&(mut )?)+', '', rty(x, sub))
    if s.startswith('['): return 'Array' if ';' in s else 'Slice'
    return re.split(r'[<(]', s, 1)[0] or '?'


def same_head(a, b):
    """an LLBC head (a::b::C) and a Lean head (a.b.C or C): same last component, and the same parent when both
    have one"""
    a = a.replace('::', '.').split('.'); b = b.replace('::', '.').split('.')
    if a[-1].lower() != b[-1].lower(): return False
    return len(a) < 2 or len(b) < 2 or a[-2] == b[-2]


calls = collections.defaultdict(lambda: {'callers': set(), 'inst': set(), 'sig': set(), 'head': set(), 'n': 0, 'kind': ''})
for i, f in fun.items():
    if not isinstance(f.get('body'), dict) or not fname[i].startswith(PRE): continue
    st = [f['body']]; seen = set()
    while st:
        v = st.pop()
        if isinstance(v, list): st.extend(v); continue
        if not isinstance(v, dict): continue
        r = v.get('Regular')
        if isinstance(r, dict) and isinstance(r.get('kind'), dict):
            kd = r['kind']; g = r.get('generics') or {}
            sub = [rty(y) for y in g.get('types', [])]
            if isinstance(kd.get('Fun'), int) and kd['Fun'] in fun:
                c = kd['Fun']; cn = fname[c]
                if not cn.startswith(PRE):
                    sig = fun[c].get('signature') or {}
                    ins, out = sig.get('inputs', []), sig.get('output')
                    if any(has_mut(y) for y in ins) or (out is not None and has_mut(out)):
                        e = calls[cn]; e['n'] += 1; e['kind'] = 'Fun'
                        e['callers'].add(fname[i])
                        e['inst'].add('<' + ', '.join(sub) + '>' if sub else '-')
                        e['sig'].add('(' + ', '.join(rty(y, sub) for y in ins) + ') -> ' + (rty(out, sub) if out is not None else '()'))
                        e['head'].add(head(ins[0], sub) if ins else '-')
            elif 'Trait' in kd:
                tref, mi = kd['Trait'][0], kd['Trait'][1]
                tr_ = oth(tref)
                tdr = oth((tr_ or {}).get('trait_decl_ref')) if isinstance(tr_, dict) else None
                sb = (tdr or {}).get('skip_binder', tdr) if isinstance(tdr, dict) else None
                tid = sb.get('id') if isinstance(sb, dict) else None
                td = next((t for t in tr['trait_decls'] if t and t['def_id'] == tid), None)
                mname = '?'
                if td and isinstance(mi, int) and mi < len(td.get('methods', [])): mname = td['methods'][mi]['skip_binder'].get('name', '?')
                elif isinstance(mi, str): mname = mi
                tys = [rty(y) for y in ((sb or {}).get('generics') or {}).get('types', [])]
                cn = '%s::%s [trait clause, Self = %s]' % (tname.get(tid, '?'), mname, tys[0] if tys else '?')
                e = calls[cn]; e['n'] += 1; e['kind'] = 'Trait'; e['callers'].add(fname[i]); e['inst'].add('<' + ', '.join(tys) + '>')
                e['head'].add(re.split(r'[<(]', re.sub(r'^(&(mut )?)+', '', tys[0]), 1)[0] if tys else '?')
                e['sig'].add('trait method')
        for k2, w in v.items():
            if k2 == 'Drop': continue
            if k2 == 'Deduplicated' and isinstance(w, int):   # a hash-consed non-type value (calls only): once per body
                p = OTHER.get(w)
                if w not in seen and isinstance(p, dict) and ('Regular' in p or 'func' in p): seen.add(w); st.append(p)
                continue
            if k2 in ('span', 'ty', 'types', 'inputs', 'output'): continue
            st.append(w)
del doc

# ------------------------------------------------------------------------------------------------ Lean side
DECL = re.compile(r'^(?P<mods>(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|public|meta)\s+)*)'
                  r'(?P<kw>def|abbrev|impl_def|opaque|axiom|structure|inductive|instance|theorem|class)\s+(?P<name>[^\s:({\[]+)')


def parse_lean(path, base_ns=()):
    """declarations of one Lean file: full name -> dict(file, line, kw, attrs, sig, body (text to next decl))"""
    L = Path(path).read_text().split('\n')
    out, nss, opens = {}, list(base_ns), set()
    stackk = []
    attrs, i = [], 0
    starts = []
    while i < len(L):
        l = L[i]; s = l.strip()
        m = re.match(r'^namespace\s+(\S+)', s)
        if m: nss.extend(m.group(1).split('.')); stackk.append(('ns', m.group(1))); i += 1; continue
        if re.match(r'^(?:@\[[^\]]*\]\s*)?(?:public\s+|noncomputable\s+|private\s+)*section\b', s) or s == 'section':
            stackk.append(('sec', '')); i += 1; continue
        m = re.match(r'^end(?:\s+(\S+))?\s*$', s)
        if m and stackk:
            k, n = stackk.pop()
            if k == 'ns': del nss[len(nss) - len(n.split('.')):]
            i += 1; continue
        if s.startswith('@['):   # attribute block, possibly over several lines
            buf = s; j = i
            while buf.count('[') > buf.count(']') and j + 1 < len(L): j += 1; buf += ' ' + L[j].strip()
            k = buf.rfind(']')
            attrs.append(buf[:k + 1]); rest = buf[k + 1:].strip(); i = j
            if not rest: i += 1; continue
            s = rest
        if re.match(r'^(?:(?:private|protected|noncomputable|partial|unsafe|public)\s+)*(def|abbrev|opaque|axiom|impl_def)\s*$', s) and i + 1 < len(L):
            s = s + ' ' + L[i + 1].strip()   # the keyword alone on its line, the name on the next
        m = DECL.match(s)
        if m:
            n = m.group('name')
            full = n[len('_root_.'):] if n.startswith('_root_.') else '.'.join(nss + [n])
            out[full] = dict(file=str(path), line=i + 1, kw=m.group('kw'), attrs=' '.join(attrs), ns='.'.join(nss))
            starts.append((i, full)); attrs = []
        elif s and not s.startswith('--') and not s.startswith('/-'):
            attrs = [] if not s.startswith('@[') else attrs
        i += 1
    for (a, n), (b, _) in zip(starts, starts[1:] + [(len(L), None)]):
        txt = '\n'.join(L[a:b])
        out[n]['body'] = txt
        depth, sig = 0, ''
        for ch_i, ch in enumerate(txt):
            if ch in '([{⦃': depth += 1
            elif ch in ')]}⦄': depth -= 1
            if depth == 0 and (txt.startswith(':=', ch_i) or txt.startswith(' where', ch_i) or txt.startswith('\n  |', ch_i)):
                sig = txt[:ch_i]; break
        out[n]['sig'] = ' '.join((sig or txt[:400]).split())
    return out


lib = {}
for p in sorted(Path(LIB, 'Aeneas').rglob('*.lean')):
    if '/Tactic/' in str(p) and 'Std' not in str(p): continue
    lib.update(parse_lean(p))
libnames = set(lib)
own = {}
for f in ('Types.lean', 'TypesExternal_Template.lean', 'FunsExternal_Template.lean', 'Funs.lean'):
    if Path(RAW, f).exists():
        d = parse_lean(Path(RAW, f))
        for k, v in d.items(): v['src'] = f
        own.update(d)
TOK = re.compile(r"(?<![\w.'])([A-Za-z_][\w']*(?:\.[A-Za-z_«][\w'»]*)*)")


def resolve_lib(tok, ctx_ns=''):
    cands = []
    parts = ctx_ns.split('.') if ctx_ns else []
    for k in range(len(parts), -1, -1):
        cands.append('.'.join(parts[:k] + [tok]))
    cands += ['Aeneas.Std.' + tok, 'Aeneas.' + tok, tok]
    for c in cands:
        if c in libnames: return c
    # a projection: x.field where x resolves (e.g. inst.next): try the longest resolvable prefix
    return None


def resolve_own(tok):
    for c in (NS + '.' + tok, tok):
        if c in own: return c
    return None


DOCRE = re.compile(r'^/-- (?:[A-Z][a-z]+(?: [a-z]+)*: )?\[(.*)\](?::.*|\s*-/)?$')
reach = collections.defaultdict(set)    # library name -> emitted declarations (rust paths)
refs = collections.Counter()
FL = Path(RAW, 'Funs.lean').read_text().split('\n')
cur = '?'
for l in FL:
    if l.startswith('/-- '):
        m = DOCRE.match(l); cur = m.group(1) if m else l[4:80]
        continue
    if l.lstrip().startswith('--'): continue
    for tok in TOK.findall(l):
        if resolve_own(tok): continue
        r = resolve_lib(tok)
        if r is None and '.' in tok:   # dot access on a local: drop the head
            continue
        if r: reach[r].add(cur); refs[r] += 1
direct = set(reach)
# closure over library bodies
closure, work = set(direct), list(direct)
via = collections.defaultdict(set)
while work:
    n = work.pop()
    d = lib.get(n)
    if not d or d['kw'] == 'theorem': continue
    for tok in set(TOK.findall(d['body'].split('\n', 1)[-1] if d['kw'] != 'impl_def' else d['body'])):
        r = resolve_lib(tok, d['ns'])
        if r and r != n and lib[r]['kw'] != 'theorem':
            via[r].add(n)
            if r not in closure: closure.add(r); work.append(r)

PAT = re.compile(r'rust_(fun|trait_impl|type|trait)\s*\(?\s*"([^"]*)"')


def flags(n):
    d = lib[n]; fl = []
    pats = [p for _, p in PAT.findall(d['attrs'])]
    if any(re.search(r"mut\b|Mut[A-Z]|IterMut|_mut", p) for p in pats) or re.search(r'MutA|IterMut|_mut\b|_mut_|index_mut', n): fl.append('M1')
    sig = d['sig']
    # result type: text after the last top-level ':' of the signature
    depth, last = 0, -1
    for k, ch in enumerate(sig):
        if ch in '([{⦃': depth += 1
        elif ch in ')]}⦄': depth -= 1
        elif ch == ':' and depth == 0 and not sig.startswith(':=', k): last = k
    res = sig[last + 1:] if last >= 0 else ''
    parts, depth, cur = [], 0, ''
    for ch in res:   # the codomain: the last top-level arrow component of the result type
        if ch in '([{⦃': depth += 1
        elif ch in ')]}⦄': depth -= 1
        if ch == '→' and depth == 0: parts.append(cur); cur = ''
        else: cur += ch
    cod = cur
    if d['kw'] in ('def', 'abbrev', 'opaque') and re.search(r'Result\b', cod) and re.search(r'→|->', cod): fl.append('M2')
    if d['kw'] in ('def', 'abbrev', 'opaque') and re.search(r'core\.ops\.function\.FnMut\b', sig): fl.append('M4')
    rt = lean_recv_type(n)
    m = re.search(r'Result\s*\((.*)\)\s*$', cod.strip()) or re.search(r'Result\s+(.*)$', cod.strip())
    if rt and m and d['kw'] in ('def', 'abbrev', 'opaque') and not re.search(r'^(core\.clone|core\.convert|core\.default)', n.replace('Aeneas.Std.', '')):
        comps = [c.strip().strip('()').strip() for c in re.split(r'×', m.group(1))]
        if any(c == rt for c in comps): fl.append('M5')
    return fl, pats


def lean_recv_type(n):
    sig = lib[n]['sig']
    for m in re.finditer(r'\((\w+|_)\s*:\s*([^()]*(?:\([^()]*\)[^()]*)*)\)', sig):
        t = ' '.join(m.group(2).split())
        h = t.split()[0] if t else ''
        if re.search(r'(Clone|Copy|PartialEq|PartialOrd|Ord|Eq|Iterator|IntoIterator|SliceIndex|FnMut|FnOnce|Fn|Default|Debug|From|Into|TryFrom|Index|IndexMut|Step|Zeroize|DoubleEndedIterator|Hash|Sized)$', h.split('.')[-1]): continue
        return t
    m = re.search(r'\)\s*:\s*([^→]*)→', sig)
    return ' '.join(m.group(1).split()) if m else None


def lean_head(n):
    """receiver head of a library definition: first explicit binder whose type is not a trait instance"""
    sig = lib[n]['sig']
    for m in re.finditer(r'\((\w+|_)\s*:\s*([^()]*(?:\([^()]*\)[^()]*)*)\)', sig):
        t = m.group(2).strip()
        h = t.split()[0] if t else ''
        if re.search(r'(Clone|Copy|PartialEq|PartialOrd|Ord|Eq|Iterator|IntoIterator|SliceIndex|FnMut|FnOnce|Fn|Default|Debug|From|Into|TryFrom|Index|IndexMut|Step|Zeroize|DoubleEndedIterator|Hash|Sized)$', h.split('.')[-1]) and lib.get(h if h in lib else 'Aeneas.Std.' + h, {}).get('kw') in ('structure', 'class', None):
            continue
        return h
    m = re.search(r'\)\s*:\s*([\w.]+)[^→]*→', sig)   # curried receiver: `(inst : Tr A) : Range A → Result ..`
    return m.group(1) if m else '?'


rows = []
callkeys = collections.defaultdict(set)
for cn, e in calls.items():
    meth = cn.split(' [trait clause')[0].split('::')[-1]
    for h in e['head']: callkeys[(meth, h.replace('::', '.').split('.')[-1].lower())].add((cn, h, bool(re.search(r'\{impl [^{}]* for &mut ', cn))))
inv = []
for n in sorted(closure):
    d = lib[n]
    if d['kw'] in ('theorem', 'structure', 'inductive', 'class'): continue
    fl, pats = flags(n)
    meth = n.split('.')[-1]; h = lean_head(n)
    meths = {meth} | {re.split(r'::', p)[-1] for p in pats if '::' in p}
    selfmut = any(re.search(r"<&'?\w* ?mut ", p_) for p_ in pats) or bool(re.search(r'(^|\.)MutA', n.replace('Aeneas.Std.', '')))
    m3 = sorted({cn for mm in meths for cn, hf, sm in callkeys.get((mm, h.split('.')[-1].lower()), set()) if same_head(hf, h) and sm == selfmut})
    if m3: fl.append('M3')
    row = dict(name=n, flags='+'.join(fl) or '-', kw=d['kw'], file=str(Path(d['file']).relative_to(LIB)), line=d['line'], pattern=' | '.join(pats) or '-',
               head=h, direct='direct' if n in direct else 'via ' + ', '.join(sorted(via[n])[:4]), refs=refs.get(n, 0),
               reachers=len(reach.get(n, ())), sample=' | '.join(sorted(reach.get(n, ()))[:6]), llbc=' | '.join(m3), sig=d['sig'][:300])
    rows.append(row)
    if fl: inv.append(row)

cols = ['name', 'flags', 'kw', 'file', 'line', 'pattern', 'head', 'direct', 'refs', 'reachers', 'sample', 'llbc', 'sig']
with open(OUT / 'lean-libref.tsv', 'w') as fo:
    fo.write('\t'.join(cols) + '\n')
    for r in rows: fo.write('\t'.join(str(r[c]) for c in cols) + '\n')
with open(OUT / 'inventory.tsv', 'w') as fo:
    fo.write('\t'.join(cols) + '\n')
    for r in inv: fo.write('\t'.join(str(r[c]) for c in cols) + '\n')
ext = {k: v for k, v in own.items() if v.get('src', '').endswith('_Template.lean')}
# The translator's builtin forms of indexing (not named by a rust_fun pattern): an IndexMut call on an array or a
# slice with a usize index becomes Array/Slice.index_mut_usize (a borrowed element) or Array/Slice.update (an
# assignment to the element); with a range index, core.array.Array.index_mut / core.slice.index.Slice.index_mut
# with the SliceIndex instance of the range type. Only the forms present in this emission's closure are listed.
ALIAS = [(r'\{impl core::slice::index::SliceIndex for usize\}::index_mut$', ['Slice.update', 'Slice.index_mut_usize', 'core.slice.index.Usize.index_mut']),
         (r'\{impl core::ops::index::IndexMut for \[T0; N\]\}::index_mut$', ['Array.update', 'Array.index_mut_usize', 'core.array.Array.index_mut']),
         (r'\{impl core::ops::index::IndexMut for \[T0\]\}::index_mut$', ['Slice.update', 'Slice.index_mut_usize', 'core.slice.index.Slice.index_mut'])]
invn = {r['name'] for r in inv}
matched_lib = collections.defaultdict(list)
for r in inv:
    for c in r['llbc'].split(' | '):
        if c: matched_lib[c].append(r['name'])
for cn in calls:
    for rx, names in ALIAS:
        if re.search(rx, cn):
            for x in names:
                if 'Aeneas.Std.' + x in closure and 'Aeneas.Std.' + x not in matched_lib[cn]: matched_lib[cn].append('Aeneas.Std.' + x)
for r in inv:   # alias rows count as M3 too
    if 'M3' not in r['flags'] and any(r['name'] in v for v in matched_lib.values()):
        r['flags'] = (r['flags'] + '+M3') if r['flags'] != '-' else 'M3'
        r['llbc'] = ' | '.join(sorted(c for c, v in matched_lib.items() if r['name'] in v))
for n in sorted(closure):   # an alias target not flagged by M1-M5 joins the inventory as M3
    if n not in invn and any(n in v for v in matched_lib.values()):
        r = next(x for x in rows if x['name'] == n); r['flags'] = 'M3'
        r['llbc'] = ' | '.join(sorted(c for c, v in matched_lib.items() if n in v)); inv.append(r)
with open(OUT / 'inventory.tsv', 'w') as fo:
    fo.write('\t'.join(cols) + '\n')
    for r in sorted(inv, key=lambda r: r['name']): fo.write('\t'.join(str(r[c]) for c in cols) + '\n')
norm = lambda x: re.sub(r'\{[^{}]*\}', '{}', re.sub(r'\{[^{}]*\}', '{}', x)).replace(' ', '')
emitted = {norm(x) for v in reach.values() for x in v} | {norm(m.group(1)) for l in FL if l.startswith('/-- ') for m in [DOCRE.match(l)] if m}
with open(OUT / 'llbc-mut-calls.tsv', 'w') as fo:
    fo.write('callee\tkind\tcalls\treceiver head\tlibrary definition (M3 join)\tinstantiations\tsignatures\tcallers\tcallers with an emitted Lean declaration\n')
    for cn in sorted(calls):
        e = calls[cn]
        meth = cn.split(' [trait clause')[0].split('::')[-1]
        tn_ = cn.split(' [trait clause')[0]
        lm = matched_lib.get(cn) or (['ASPIS TRAIT METHOD (translated with the emission, not a library definition)'] if e['kind'] == 'Trait' and tn_.startswith(PRE) else []) \
            or (['CLOSURE CALL through a trait clause in Aspis code (translated with the emission)'] if e['kind'] == 'Trait' and re.search(r'::Fn(Mut|Once)?::call', tn_) else []) \
            or ['EXTERNAL ' + x for x in sorted(ext) if x.split('.')[-1] == meth or x.endswith('.' + meth + '.default')][:3] or ['UNMATCHED']
        ce = sum(norm(c) in emitted for c in e['callers'])
        fo.write('\t'.join([cn, e['kind'], str(e['n']), ','.join(sorted(e['head'])), ', '.join(lm), ' '.join(sorted(e['inst']))[:400],
                            ' || '.join(sorted(e['sig']))[:600], '; '.join(sorted(e['callers'])[:8]) + (' (+%d)' % (len(e['callers']) - 8) if len(e['callers']) > 8 else ''), '%d of %d' % (ce, len(e['callers']))]) + '\n')
with open(OUT / 'summary.txt', 'w') as fo:
    fo.write('label %s\nllbc %s\nraw %s\nns %s\nlibrary %s (%d declarations)\nemission declarations %d\n' % (label, LLBCP, RAW, NS, LIB, len(lib), len(own)))
    fo.write('library declarations named by Funs.lean: %d; closure over library bodies: %d\n' % (len(direct), len(closure)))
    fo.write('flagged (M1 pattern holds mut, M2 backward function, M3 LLBC &mut call, M4 FnMut closure argument, M5 returns an updated receiver): %d\n' % len(inv))
    fo.write('LLBC calls to outside functions whose signature holds &mut: %d callees\n' % len(calls))
    um = [l.split('\t')[0] for l in open(OUT / 'llbc-mut-calls.tsv').read().splitlines()[1:] if '\tUNMATCHED\t' in l]
    fo.write('LLBC &mut callees matched to no library definition, no external and no Aspis trait: %d%s\n' % (len(um), ''.join('\n  ' + x for x in um)))
print(open(OUT / 'summary.txt').read())
