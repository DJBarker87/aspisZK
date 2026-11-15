#!/usr/bin/env python3
# Status: target not yet established.
"""Lane R2F, gate (viii'), account-sensitive: every read of an account field after a cross-program call, with the
reason it equals the runtime's value (a tool record, not a proof).

The emitted Pool passes `AccountInfo` by value, so a read of an account field in the emission returns the account as
the instruction received it. On Solana, when a cross-program call returns, the runtime writes back the lamports,
owner, data length and data of every account that the call's instruction passes writable and that is not
executable, and changes nothing else (the soundness lead's RuntimeCpi clause). A read in the emission therefore
equals the runtime's value exactly when, for every call made before it on the same path, one of these holds:
  (i)   the account is not passed to that call;
  (ii)  the account is passed to it read-only;
  (iii) the field is one the refresh never touches: key, is_signer, is_writable, executable.
A read under none of them is a fidelity defect and fails the gate. (An executable account passed writable would
also be exempt; no such case is assumed: a writable meta counts as refreshed.)

Method. An abstract interpreter over the Charon LLBC, from each handler root, path-sensitive: every switch whose
scrutinee is not known forks, and states are merged at join points only when they agree on the set of accounts each
earlier call passed writable and read-only (so a value such as "this account was created" stays correlated with the
call that created it). It tracks: account identity (the `accounts` slice of the handler, indexed by constants, its
sub-slices and the AccountInfo values cloned from it), keys of accounts, small integers and enum variants, structs,
tuples, arrays and references; everything else is an unknown value. A cross-program call is a call of
`solana_program::program::invoke` / `invoke_signed` or of a CPI read boundary of `account_write`; its instruction's
account list is read from the value built in translated code (`AccountMeta::new` / `new_readonly`, `Instruction`
fields) or, for the System program's instruction builders (bodiless SDK functions), from the SDK's source of the
pinned version, parsed by this script (`--sdk-system`). A read is a projection of an `AccountInfo` field other than
`key`, or a call of an `AccountInfo` accessor (lamports, data_len, data_is_empty, try_borrow_data, try_lamports,
try_data_len, try_borrow_lamports). Every read after at least one call is listed with the calls before it on its paths
(for each: whether the account is in the instruction's account list, writable or read-only) and its reason; reads
before any call are counted only. Account copies a CPI read boundary returns are values, not reads.

Moved reads. A value read from an account before a call and used after it is a moved read (a read that the frozen
code may have made later). Every value read from an account carries a label (account, field, read site, the calls
made before the read); labels propagate through arithmetic, comparisons, aggregates, external functions and
returns. A use is a comparison or arithmetic operand, a switch scrutinee, an assertion, or an argument of a bodiless
function or of a cross-program call. At a use, for every label whose calls made since the read are not empty, the
same reasons are required of those calls: a use of a value that a call since its read refreshed (owner, lamports or
data of an account the call passes writable) fails the gate. Moved reads are listed with their reasons.

usage: fv_emit_rac_reasons.py <out.llbc> --sdk-system <solana-system-interface/src/instruction.rs>
         --root <rust path>[,...] [--plant <name>] [--json <out.json>]
exit 0 iff no read is unexplained and no account is unknown where it matters."""
import json, re, sys, collections

ARGS = sys.argv[1:]
LLBC = ARGS[0]
def opt(name, default=None):
    return ARGS[ARGS.index(name) + 1] if name in ARGS else default
SDK_SYSTEM = opt('--sdk-system')
ROOTS = opt('--root').split(',')
JSON_OUT = opt('--json')
MAX_UNROLL = int(opt('--max-unroll', '40'))
sys.setrecursionlimit(20000)
import os
PROF = collections.Counter(); PROF_FN = collections.Counter()
PROFILE = bool(os.environ.get('RAC_PROFILE'))

from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import r2ib_bindings
raw = json.load(open(LLBC))
_RETURN_EXPECTED_BINDING = (r2ib_bindings.expected(raw) if any(
    m['skip_binder']['name'] == r2ib_bindings.METHOD
    for t in raw['translated']['trait_decls'] if t for m in t['methods'] if m) else None)
_RETURN_BINDINGS = {}
_RETURN_PENDING = None
tr = raw['translated']

# ---------------------------------------------------------------- hash-consed tables (by payload shape)
TY_KEYS = {'Adt', 'TypeVar', 'Literal', 'Never', 'Ref', 'RawPtr', 'TraitType', 'DynTrait', 'FnPtr', 'FnDef',
           'PtrMetadata', 'Array', 'Slice', 'Error'}
CONST, TY, TREF = {}, {}, {}
_stack = [raw]
while _stack:
    v = _stack.pop()
    if isinstance(v, dict):
        for k, w in v.items():
            if k in ('Value', 'HashConsedValue') and isinstance(w, list) and len(w) == 2 and isinstance(w[0], int):
                pl = w[1]
                if isinstance(pl, list) and len(pl) == 2:
                    CONST.setdefault(w[0], pl)
                elif isinstance(pl, dict) and len(pl) == 1 and next(iter(pl)) in TY_KEYS:
                    TY.setdefault(w[0], pl)
                elif isinstance(pl, dict) and 'trait_decl_ref' in pl and 'kind' in pl:
                    TREF.setdefault(w[0], pl)
            _stack.append(w)
    elif isinstance(v, list):
        _stack.extend(v)

def hc(x, table):
    if isinstance(x, dict) and len(x) == 1:
        if 'Deduplicated' in x:
            return table.get(x['Deduplicated'])
        if 'Value' in x and isinstance(x['Value'], list):
            return x['Value'][1]
    return x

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

FUN = {f['def_id']: f for f in tr['fun_decls'] if f}
FNAME = {i: nm(f['item_meta']['name']) for i, f in FUN.items()}
TDECL = {t['def_id']: t for t in tr['type_decls'] if t}
TNAME = {i: nm(t['item_meta']['name']) for i, t in TDECL.items()}
GLOB = {g['def_id']: g for g in tr['global_decls'] if g}
GNAME = {i: nm(g['item_meta']['name']) for i, g in GLOB.items()}
TRAITD = {t['def_id']: t for t in tr['trait_decls'] if t}
TRAITI = {t['def_id']: t for t in tr['trait_impls'] if t}
FILES = {f['id']: (f['name'].get('Local') or f['name'].get('Virtual') or '') for f in tr['files'] if f}

def tid_named(suffix):
    for i, n in TNAME.items():
        if n == suffix:
            return i
    return None
RESULT = tid_named('core::result::Result')
OPTION = tid_named('core::option::Option')
CONTROL = tid_named('core::ops::control_flow::ControlFlow')
ACCOUNT_INFO = tid_named('solana_account_info::AccountInfo')
INSTRUCTION = tid_named('solana_instruction::Instruction')
META = tid_named('solana_instruction::account_meta::AccountMeta')

def struct_fields(tid):
    t = TDECL.get(tid)
    k = t['kind'] if t else None
    if isinstance(k, dict) and 'Struct' in k:
        return [f.get('name') for f in k['Struct']]
    return []
AI_FIELDS = struct_fields(ACCOUNT_INFO)
IX_FIELDS = struct_fields(INSTRUCTION)
META_FIELDS = struct_fields(META)
assert AI_FIELDS and 'key' in AI_FIELDS, AI_FIELDS

def trait_method_names(trait_id):
    t = TRAITD.get(trait_id)
    return [m['skip_binder']['name'] for m in t['methods']] if t else []
def impl_methods(impl_id):
    t = TRAITI.get(impl_id)
    out = {}
    if t:
        for m in t['methods']:
            fid = m['skip_binder']['id']
            out[FNAME.get(fid, '').split('::')[-1]] = fid
    return out

def span_of(span):
    s = hc(span, {}) if isinstance(span, dict) and 'Deduplicated' not in span else span
    if isinstance(span, dict) and 'Deduplicated' in span:
        s = SPANS.get(span['Deduplicated'])
    if isinstance(s, dict) and 'Value' in s:
        s = s['Value'][1]
    if isinstance(s, dict) and 'data' in s:
        d = s['data']
        return '%s:%s' % (FILES.get(d.get('file_id'), '?').split('programs/aspis-pool/src/')[-1], d.get('beg', {}).get('line'))
    return '?'
SPANS = {}
_stack = [tr['fun_decls']]
while _stack:
    v = _stack.pop()
    if isinstance(v, dict):
        for k, w in v.items():
            if k == 'span' and isinstance(w, dict) and 'Value' in w and isinstance(w['Value'], list):
                SPANS.setdefault(w['Value'][0], w['Value'][1])
            _stack.append(w)
    elif isinstance(v, list):
        _stack.extend(v)

# ---------------------------------------------------------------- SDK System instruction account lists
SYS_METAS = {}
if SDK_SYSTEM:
    src = re.sub(r'//[^\n]*', '', open(SDK_SYSTEM).read())
    for m in re.finditer(r'pub fn (\w+)\(([^)]*)\)\s*->\s*Instruction\s*\{', src):
        name, params = m.group(1), [p.split(':')[0].strip() for p in m.group(2).split(',') if ':' in p]
        body = src[m.end(): m.end() + 1500]
        end = body.find('\npub fn ')
        body = body[:end] if end > 0 else body
        metas = []
        for mm in re.finditer(r'AccountMeta::(new|new_readonly)\(\s*\*?(\w+)\s*,\s*(true|false)\s*\)', body):
            if mm.group(2) in params:
                metas.append((params.index(mm.group(2)), mm.group(1) == 'new'))
        if metas:
            SYS_METAS[name] = metas

# ---------------------------------------------------------------- abstract values
TOP = ('top',)
def INT(n): return ('int', n)
def adt(tid, variant, fields): return ('adt', tid, variant, tuple(fields))
def ok(v): return adt(RESULT, 0, [v])
def err(v=TOP): return adt(RESULT, 1, [v])
def some(v): return adt(OPTION, 1, [v])
NONE = adt(OPTION, 0, [])

def labels_of(v, depth=0):
    if depth > 30 or not isinstance(v, tuple) or not v:
        return frozenset()
    k = v[0]
    if k == 'rd':
        return v[1]
    if k == 'adt':
        out = frozenset()
        for x in v[3]:
            out |= labels_of(x, depth + 1)
        return out
    if k == 'arr':
        out = frozenset()
        for x in v[1]:
            out |= labels_of(x, depth + 1)
        return out
    return frozenset()

def rd(labels):
    return ('rd', frozenset(labels)) if labels else TOP

def join(a, b):
    if a == b:
        return a
    if a[0] == 'rd' or b[0] == 'rd':
        if a[0] in ('rd', 'top') and b[0] in ('rd', 'top'):
            return rd(labels_of(a) | labels_of(b))
    if a[0] == b[0] == 'adt' and a[1] == b[1] and a[2] == b[2] and len(a[3]) == len(b[3]):
        return ('adt', a[1], a[2], tuple(join(x, y) for x, y in zip(a[3], b[3])))
    if a[0] == b[0] == 'arr' and len(a[1]) == len(b[1]):
        return ('arr', tuple(join(x, y) for x, y in zip(a[1], b[1])))
    return TOP

# ---------------------------------------------------------------- states
class State:
    __slots__ = ('heap', 'D', 'R', 'calls')
    def __init__(self, heap, D, R, calls):
        self.heap, self.D, self.R, self.calls = heap, D, R, calls
    def copy(self):
        return State(dict(self.heap), self.D, self.R, self.calls)
    def key(self):
        return (self.D, self.R)

KEEP = int(opt('--keep', '16'))
def join_two(t, s):
    h = {}
    for c in set(t.heap) | set(s.heap):
        h[c] = join(t.heap.get(c, TOP), s.heap.get(c, TOP))
    return State(h, t.D, t.R, t.calls | s.calls)

def merge(states):
    """States with the same call history are kept apart, up to KEEP distinct heaps per history (so that values
    decided on different branches, such as an account index, stay exact); beyond that they are joined."""
    by = collections.OrderedDict()
    for s in states:
        lst = by.setdefault(s.key(), [])
        for i, t in enumerate(lst):
            if t.heap == s.heap:
                lst[i] = State(t.heap, t.D, t.R, t.calls | s.calls)
                break
        else:
            lst.append(s)
    out = []
    for k, lst in by.items():
        if len(lst) > KEEP:
            j = lst[0]
            for t in lst[1:]:
                j = join_two(j, t)
            out.append(j)
        else:
            out.extend(lst)
    return out

CELL = [0]
TEMPS = [set()]
def new_cell():
    CELL[0] += 1
    TEMPS[-1].add(CELL[0])
    return CELL[0]

def reachable_cells(heap, roots):
    seen, todo = set(), list(roots)
    while todo:
        v = todo.pop()
        if not isinstance(v, tuple) or not v:
            continue
        if v[0] == 'ref':
            if v[1] not in seen:
                seen.add(v[1])
                todo.append(heap.get(v[1], TOP))
        elif v[0] == 'adt':
            todo.extend(v[3])
        elif v[0] == 'arr':
            todo.extend(v[1])
        elif v[0] == 'instr':
            pass
    return seen

# ---------------------------------------------------------------- reports
READS = collections.OrderedDict()   # (handler, site, account, field) -> {'reasons': Counter, 'calls': set}
PRECALL = collections.Counter()
UNKNOWN = []
CALLSITES = collections.OrderedDict()  # (handler, site, kind) -> set of metas
WARN = collections.Counter()
IMMUTABLE = {'key', 'is_signer', 'is_writable', 'executable'}
STACK = []

def handler():
    for f in STACK:
        for r in ROOTS:
            if f == r:
                return f.split('::')[-1]
    return STACK[0].split('::')[-1] if STACK else '?'

def role(k):
    return 'accounts[%s]' % k

MOVED = collections.OrderedDict()   # (handler, read site, account, field, use site) -> reasons, calls
def record_read(st, account, field, site):
    """records the read; returns the labeled unknown value it yields"""
    label = (account, field, site, handler(), st.calls)
    if not st.calls:
        PRECALL[(handler(), field)] += 1
        return rd([label])
    h = handler()
    key = (h, site, role(account), field)
    e = READS.setdefault(key, {'reasons': collections.Counter(), 'calls': set(), 'stack': ' > '.join(x.split('::')[-1] for x in STACK[-3:])})
    e['calls'] |= set(st.calls)
    if field in IMMUTABLE:
        e['reasons']['(iii)'] += 1
    elif account == '?':
        e['reasons']['UNKNOWN ACCOUNT' if (st.D or st.R) else '(i)'] += 1
    elif account in st.D or '?' in st.D:
        e['reasons']['NONE: passed writable to an earlier call'] += 1
    elif account in st.R or '?' in st.R:
        e['reasons']['(ii)'] += 1
    else:
        e['reasons']['(i)'] += 1
    return rd([label])

def check_use(st, values, site):
    """a use of values at site: every label read before calls made since must have a reason"""
    for v in values:
        for (account, field, rsite, h, calls_at_read) in labels_of(v):
            since = st.calls - calls_at_read
            if not since:
                continue
            key = (h, rsite, 'accounts[%s]' % account, field, site)
            e = MOVED.setdefault(key, {'reasons': collections.Counter(), 'calls': set()})
            e['calls'] |= since
            if field in IMMUTABLE:
                e['reasons']['(iii)'] += 1
                continue
            refreshed = passed_ro = False
            for (csite, ckind, metas) in since:
                for a, w in metas:
                    if a == account or a == '?' or account == '?':
                        if w:
                            refreshed = True
                        else:
                            passed_ro = True
            if refreshed:
                e['reasons']['NONE: refreshed by a call between the read and this use'] += 1
            elif passed_ro:
                e['reasons']['(ii)'] += 1
            else:
                e['reasons']['(i)'] += 1

def call_event(st, kind, site, metas, infos=None):
    """metas: list of (account, writable) or None (unknown account list). A meta whose key is not an account's key
    (a computed address) names one of the accounts the call is given (the runtime matches metas to the account infos
    by key); it is counted as every account of the infos, with its writability."""
    info_accounts = []
    if infos is not None and infos[0] == 'arr':
        info_accounts = [x[1] for x in infos[1] if x[0] == 'acct']
    if metas is None:
        WARN['call with an unknown account list at ' + site] += 1
        metas = [('?', True)]
    expanded = []
    for a, w in metas:
        if a == '?' and info_accounts:
            expanded.extend((b, w) for b in info_accounts)
            WARN['meta with a computed key resolved to the call infos at ' + site] += 1
        else:
            expanded.append((a, w))
    metas = expanded
    D, R = set(st.D), set(st.R)
    for a, w in metas:
        if w:
            D.add(a)
        else:
            R.add(a)
    st.D, st.R = frozenset(D), frozenset(R)
    desc = (site, kind, tuple(sorted(metas, key=str)))
    st.calls = st.calls | {desc}
    CALLSITES.setdefault((handler(), site, kind), set()).add(tuple(sorted(metas, key=str)))

# ---------------------------------------------------------------- constants and globals
GCACHE = {}
def const_value(c):
    c = hc(c, CONST)
    if not isinstance(c, list) or not c:
        return TOP
    k = c[0]
    if isinstance(k, dict):
        if 'Integer' in k:
            v = next(iter(k['Integer'].values()))
            try:
                return INT(int(v[1]))
            except Exception:
                return TOP
        if 'Bool' in k:
            return INT(1 if k['Bool'] else 0)
        if 'Discriminant' in k:
            return INT(k['Discriminant'][1])
        if 'Literal' in k:
            return const_value([k['Literal'], c[1]])
        if 'Scalar' in k:
            sv = k['Scalar']
            if isinstance(sv, dict):
                v = next(iter(sv.values()))
                try:
                    return INT(int(v[1] if isinstance(v, list) else v))
                except Exception:
                    return TOP
        if 'Global' in k:
            return global_value(k['Global']['id'])
        if 'Adt' in k:
            a = k['Adt']
            try:
                ref, variant, fields = a[0], a[1], a[2]
                return adt(ref.get('id') if isinstance(ref, dict) else ref, variant, [const_value(f) for f in fields])
            except Exception:
                return TOP
    return TOP

def global_value(gid):
    if gid in GCACHE:
        return GCACHE[gid]
    GCACHE[gid] = TOP
    g = GLOB.get(gid)
    v = const_value(g.get('value')) if g else TOP
    if v == TOP and g is not None:
        # a global defined by a constant function call: run it
        c = hc(g.get('value'), CONST)
        if isinstance(c, list) and isinstance(c[0], dict) and 'Call' in c[0]:
            fref = c[0]['Call'][0]
            fid = fref.get('kind', {}).get('Fun') if isinstance(fref, dict) else None
            if fid in FUN and isinstance(FUN[fid].get('body'), dict) and not c[0]['Call'][1]:
                res = call_function(fid, [], [State({}, frozenset(), frozenset(), frozenset())], [], '?')
                vals = {r for _, r in res}
                if len(vals) == 1:
                    v = vals.pop()
    GCACHE[gid] = v
    return v

# ---------------------------------------------------------------- places
def load_path(v, path):
    for step in path:
        if v[0] == 'adt' and step[0] == 'f':
            v = v[3][step[1]] if step[1] < len(v[3]) else TOP
        elif v[0] == 'arr' and step[0] == 'i':
            if isinstance(step[1], int):
                v = v[1][step[1]] if 0 <= step[1] < len(v[1]) else TOP
            else:
                acc = None
                for e in v[1]:
                    acc = e if acc is None else join(acc, e)
                v = acc if acc is not None else TOP
        else:
            return TOP
    return v

def store_path(v, path, new):
    if not path:
        return new
    step = path[0]
    if v[0] == 'adt' and step[0] == 'f' and step[1] < len(v[3]):
        f = list(v[3])
        f[step[1]] = store_path(f[step[1]], path[1:], new)
        return ('adt', v[1], v[2], tuple(f))
    if v[0] == 'arr' and step[0] == 'i':
        e = list(v[1])
        if isinstance(step[1], int):
            if 0 <= step[1] < len(e):
                e[step[1]] = store_path(e[step[1]], path[1:], new)
                return ('arr', tuple(e))
            return v
        return ('arr', tuple(join(x, store_path(x, path[1:], new)) for x in e))
    WARN['store into an unknown value'] += 1
    return v

def eval_place(st, frame, p, site):
    """('loc', cell, path) or ('val', value)"""
    k = p['kind']
    if 'Local' in k:
        return ('loc', frame[k['Local']], ())
    if 'Global' in k:
        return ('val', global_value(k['Global']['id']))
    base, elem = k['Projection']
    b = eval_place(st, frame, base, site)
    bv = st.heap.get(b[1], TOP) if b[0] == 'loc' else b[1]
    if b[0] == 'loc':
        bv = load_path(bv, b[2])
    if elem == 'Deref':
        if bv[0] == 'ref':
            return ('loc', bv[1], bv[2])
        if bv[0] == 'keyref':
            return ('val', ('key', bv[1]))
        return b if b[0] == 'loc' else ('val', bv)   # Box and values: transparent
    if elem == 'PtrMetadata':
        if bv[0] == 'ref':
            t = load_path(st.heap.get(bv[1], TOP), bv[2])
            if t[0] == 'arr':
                return ('val', INT(len(t[1])))
        return ('val', TOP)
    if isinstance(elem, dict) and 'Field' in elem:
        idx = elem['Field'][1]
        if bv[0] == 'acct':
            f = AI_FIELDS[idx] if idx < len(AI_FIELDS) else '?'
            if f == 'key':
                return ('val', ('keyref', bv[1]))
            return ('val', record_read(st, bv[1], f, site))
        if b[0] == 'loc':
            return ('loc', b[1], b[2] + (('f', idx),))
        return ('val', load_path(bv, (('f', idx),)))
    if isinstance(elem, dict) and ('Index' in elem or 'ProjIndex' in elem):
        ix = elem.get('Index') or elem.get('ProjIndex')
        op = ix.get('offset') if isinstance(ix, dict) else ix
        iv = eval_operand(st, frame, op, site) if isinstance(op, dict) else TOP
        i = iv[1] if iv[0] == 'int' else '?'
        if bv[0] == 'accts':
            return ('val', ('acct', bv[1] + i if isinstance(bv[1], int) and isinstance(i, int) else '?'))
        if b[0] == 'loc':
            return ('loc', b[1], b[2] + (('i', i),))
        return ('val', load_path(bv, (('i', i),)))
    WARN['projection %s' % (elem if isinstance(elem, str) else next(iter(elem)))] += 1
    return ('val', TOP)

def read(st, frame, p, site):
    r = eval_place(st, frame, p, site)
    if r[0] == 'val':
        return r[1]
    return load_path(st.heap.get(r[1], TOP), r[2])

def write(st, frame, p, value, site):
    r = eval_place(st, frame, p, site)
    if r[0] == 'val':
        WARN['write to a value place'] += 1
        return
    st.heap[r[1]] = store_path(st.heap.get(r[1], TOP), r[2], value)

def eval_operand(st, frame, o, site):
    k = next(iter(o))
    v = o[k]
    if k in ('Copy', 'Move', 'Read'):
        p = v[0] if isinstance(v, list) else v
        return read(st, frame, p, site)
    if k == 'Const':
        return const_value(v)
    return TOP

def ref_to(st, frame, p, site):
    r = eval_place(st, frame, p, site)
    if r[0] == 'loc':
        return ('ref', r[1], r[2])
    c = new_cell()
    st.heap[c] = r[1]
    return ('ref', c, ())

def deref(st, v):
    if v[0] == 'ref':
        return load_path(st.heap.get(v[1], TOP), v[2])
    if v[0] == 'keyref':
        return ('key', v[1])
    return v

BINOPS = {'Eq': lambda a, b: int(a == b), 'Ne': lambda a, b: int(a != b), 'Lt': lambda a, b: int(a < b),
          'Le': lambda a, b: int(a <= b), 'Gt': lambda a, b: int(a > b), 'Ge': lambda a, b: int(a >= b),
          'Add': lambda a, b: a + b, 'Sub': lambda a, b: a - b, 'Mul': lambda a, b: a * b,
          'BitAnd': lambda a, b: a & b, 'BitOr': lambda a, b: a | b, 'BitXor': lambda a, b: a ^ b,
          'Shl': lambda a, b: a << b if b < 128 else 0, 'Shr': lambda a, b: a >> b,
          'Div': lambda a, b: a // b if b else None, 'Rem': lambda a, b: a % b if b else None}

def eval_rvalue(st, frame, rv, site):
    k = next(iter(rv)) if isinstance(rv, dict) else rv
    v = rv[k] if isinstance(rv, dict) else None
    if k == 'Use':
        return eval_operand(st, frame, v[0], site)
    if k == 'Ref':
        if isinstance(v, dict):
            return ref_to(st, frame, v['place'], site)
        return TOP
    if k == 'RawPtr':
        return TOP
    if k == 'BinaryOp':
        op = v[0] if isinstance(v[0], str) else next(iter(v[0]))
        a, b = eval_operand(st, frame, v[1], site), eval_operand(st, frame, v[2], site)
        check_use(st, (a, b), site)
        if a[0] == 'rd' or b[0] == 'rd':
            return rd(labels_of(a) | labels_of(b))
        if a[0] == b[0] == 'int' and op in BINOPS:
            r = BINOPS[op](a[1], b[1])
            return INT(r) if r is not None else TOP
        if op in ('Eq', 'Ne') and a[0] == b[0] == 'key' and isinstance(a[1], int) and isinstance(b[1], int):
            same = a[1] == b[1]
            return INT(int(same if op == 'Eq' else not same))
        return TOP
    if k == 'UnaryOp':
        op = v[0] if isinstance(v[0], str) else next(iter(v[0]))
        a = eval_operand(st, frame, v[1], site)
        if op != 'Cast':
            check_use(st, (a,), site)
        if op == 'Cast' and a[0] != 'int':
            return a   # unsizing and pointer casts keep the value (Box<[T; N]> -> Box<[T]>, &T -> *const T)
        if a[0] == 'int':
            if op == 'Not':
                return INT(1 - a[1]) if a[1] in (0, 1) else TOP
            if op == 'Cast':
                return a
            if op == 'Neg':
                return INT(-a[1])
        return TOP
    if k == 'Discriminant':
        p = v[0] if isinstance(v, list) else v
        x = read(st, frame, p, site)
        return INT(x[2]) if x[0] == 'adt' and isinstance(x[2], int) else TOP
    if k == 'Aggregate':
        kind, ops = v
        vals = [eval_operand(st, frame, o, site) for o in ops]
        if isinstance(kind, dict) and 'Adt' in kind:
            ref, variant = kind['Adt'][0], kind['Adt'][1]
            tid = 'tuple' if ref.get('builtin') == 'Tuple' or ref.get('id') == 0 and ref.get('builtin') else ref.get('id')
            if isinstance(ref, dict) and ref.get('builtin') == 'Tuple':
                tid = 'tuple'
            return adt(tid, variant, vals)
        if isinstance(kind, dict) and 'Array' in kind:
            return ('arr', tuple(vals))
        return TOP
    if k == 'Len':
        p = v[0] if isinstance(v, list) else v
        x = read(st, frame, p, site)
        return INT(len(x[1])) if x[0] == 'arr' else TOP
    if k == 'Repeat':
        x = eval_operand(st, frame, v[0], site)
        n = const_value(v[2]) if len(v) > 2 else TOP
        if n[0] == 'int' and n[1] <= 64:
            return ('arr', tuple([x] * n[1]))
        return TOP
    if k == 'ShallowInitBox':
        return eval_operand(st, frame, v[0], site)
    return TOP

# ---------------------------------------------------------------- calls
RUNTIME_TRAITS = {'aspis_pool::processor::PoolCpiRuntimeV1', 'aspis_pool::pair_forest_dispatch::PairForestVerifierRuntimeV1'}
BOUNDARY_COPIES = {  # name -> (signed, indices of copied accounts by argument position, owner-only argument position)
    'invoke_copy_v1': (False, [2], None),
    'invoke_copy_two_v1': (False, [2, 3], None),
    'invoke_signed_copy_v1': (True, [3], None),
    'invoke_signed_copy_owner_and_account_v1': (True, [4], 3),
    'invoke_signed_copy_two_v1': (True, [3, 4], None),
}
from pathlib import Path
RETURN_BOUNDARIES = {b.split('.')[-1] for b in json.loads((Path(__file__).parent / 'fv_emit_cfg_pool.json').read_text()).get('return_data_boundaries', [])}
ACCESSORS = {'lamports': 'lamports', 'try_lamports': 'lamports', 'data_len': 'data', 'try_data_len': 'data',
             'data_is_empty': 'data', 'try_borrow_data': 'data', 'try_borrow_lamports': 'lamports',
             'try_borrow_mut_data': 'data', 'try_borrow_mut_lamports': 'lamports'}

def metas_of_instruction(st, iv):
    """[(account, writable)] from an instruction value, or None"""
    iv = deref(st, iv)
    if iv[0] == 'instr':
        return list(iv[1])
    if iv[0] == 'adt' and iv[1] == INSTRUCTION and 'accounts' in IX_FIELDS:
        acc = iv[3][IX_FIELDS.index('accounts')]
        acc = deref(st, acc)
        if acc[0] == 'arr':
            out = []
            for m in acc[1]:
                m = deref(st, m)
                if m[0] == 'meta':
                    k = m[1]
                    out.append((k[1] if k[0] == 'key' else '?', bool(m[2])))
                elif m[0] == 'adt' and m[1] == META:
                    pk = m[3][META_FIELDS.index('pubkey')]
                    w = m[3][META_FIELDS.index('is_writable')]
                    out.append((pk[1] if pk[0] == 'key' else '?', bool(w[1]) if w[0] == 'int' else True))
                else:
                    return None
            return out
    return None

def account_of(v, st):
    v = deref(st, v)
    if v[0] == 'acct':
        return v[1]
    return None

def fork_result(st, okv):
    s2 = st.copy()
    return [(st, ok(okv)), (s2, err())]

def return_boundary_call(fid, name, args, st, site, call, env):
    global _RETURN_PENDING
    assert STACK[-1] == r2ib_bindings.DISPATCH, STACK[-1]
    assert call['args'][1] == _RETURN_EXPECTED_BINDING['instruction_operand']
    assert call['args'][2] == _RETURN_EXPECTED_BINDING['account_infos_operand']
    previous = _RETURN_PENDING
    _RETURN_PENDING = ([deref(st, args[1]), deref(st, args[2])], dict(_RETURN_EXPECTED_BINDING))
    try:
        if fid is not None:
            return call_function(fid, args, [st], env, site)
        return external(name, args[1:], st, site)
    finally:
        _RETURN_PENDING = previous

def external(name, args, st, site):
    """list of (state, result) for a bodiless function"""
    last = name.split('::')[-1]
    a = [deref(st, x) if x[0] in ('ref', 'keyref') else x for x in args]
    # a use: a bodiless function that inspects the value (comparison, arithmetic, length, parsing, hashing, the rent
    # test, a cross-program call or a write boundary); moving, copying, wrapping and indexing are not uses
    if last in USE_EXTERNALS or name.startswith(('solana_program::program::', 'solana_cpi::', 'aspis_pool::account_write::')):
        check_use(st, a, site)
    res = external_model(name, last, args, a, st, site)
    lab = frozenset()
    for x in a:
        lab |= labels_of(x)
    if lab:
        res = [(t, rd(lab | labels_of(v)) if v == TOP or v[0] == 'rd' else v) for t, v in res]
    return res

USE_EXTERNALS = {'eq', 'ne', 'lt', 'le', 'gt', 'ge', 'partial_cmp', 'cmp', 'from_le_bytes', 'to_le_bytes', 'is_exempt',
                 'minimum_balance', 'checked_add', 'checked_sub', 'checked_mul', 'saturating_sub', 'max', 'min', 'hashv',
                 'then_some', 'try_into', 'try_from', 'from_utf8', 'len', 'is_empty', 'starts_with', 'iter', 'unwrap',
                 'expect', 'is_some', 'is_ok', 'is_none', 'is_err', 'copy_from_slice'}

def external_model(name, last, args, a, st, site):
    # cross-program calls
    if name.endswith('solana_program::program::invoke') or name.endswith('solana_cpi::invoke'):
        call_event(st, 'invoke', site, metas_of_instruction(st, args[0]), deref(st, args[1]))
        return fork_result(st, adt('tuple', None, []))
    if name.endswith('solana_program::program::invoke_signed') or name.endswith('solana_cpi::invoke_signed'):
        call_event(st, 'invoke_signed', site, metas_of_instruction(st, args[0]), deref(st, args[1]))
        return fork_result(st, adt('tuple', None, []))
    if name.startswith('aspis_pool::account_write::') and last in RETURN_BOUNDARIES:
        pending = globals().get('_RETURN_PENDING')
        if pending is not None:
            assert [deref(st, args[0]), deref(st, args[1])] == pending[0], 'modeled boundary arguments differ from dispatch arguments'
            key = (handler(), site, last)
            if key in _RETURN_BINDINGS: assert _RETURN_BINDINGS[key] == pending[1]
            _RETURN_BINDINGS[key] = pending[1]
        call_event(st, last, site, metas_of_instruction(st, args[0]), deref(st, args[1]))
        return fork_result(st, TOP)  # return-data payload, not an AccountCopyV1
    if name.startswith('aspis_pool::account_write::') and last in BOUNDARY_COPIES:
        signed, idx, owner_idx = BOUNDARY_COPIES[last]
        infos = deref(st, args[1])
        call_event(st, last, site, metas_of_instruction(st, args[0]), infos)
        copied = []
        for p in idx:
            i = args[p]
            copied.append(load_path(infos, (('i', i[1] if i[0] == 'int' else '?'),)) if infos[0] == 'arr' else TOP)
        info_accounts = tuple(c[1] if c[0] == 'acct' else '?' for c in copied)
        if owner_idx is not None and infos[0] == 'arr':
            oi = args[owner_idx]
            o = load_path(infos, (('i', oi[1] if oi[0] == 'int' else '?'),))
            info_accounts = ('owner of %s' % (o[1] if o[0] == 'acct' else '?'),) + info_accounts
        CALLSITES.setdefault((handler(), site, last + ' copies'), set()).add(info_accounts)
        copy = lambda: adt('copy', None, [TOP, TOP, TOP])
        if last in ('invoke_copy_v1', 'invoke_signed_copy_v1'):
            v = copy()
        elif owner_idx is not None:
            v = adt('tuple', None, [TOP, copy()])
        else:
            v = adt('tuple', None, [copy(), copy()])
        return fork_result(st, v)
    if name.startswith('aspis_pool::account_write::write_account_data_v1'):
        return fork_result(st, adt('tuple', None, []))
    # AccountInfo accessors
    if name.startswith('solana_account_info::') and last in ACCESSORS:
        acc = account_of(args[0], st)
        val = TOP
        if acc is not None:
            val = record_read(st, acc, ACCESSORS[last], site)
        else:
            WARN['accessor %s on an unknown value' % last] += 1
        if last.startswith('try_'):
            return fork_result(st, val)
        return [(st, val)]
    if name.startswith('solana_account_info::') and last == 'clone':
        return [(st, a[0])]
    # instruction building
    if name.startswith('solana_instruction::account_meta::') and last in ('new', 'new_readonly'):
        return [(st, ('meta', a[0], 1 if last == 'new' else 0))]
    if name.startswith('solana_system_interface::instruction::') and last in SYS_METAS:
        metas = []
        for pos, w in SYS_METAS[last]:
            k = a[pos] if pos < len(a) else TOP
            metas.append((k[1] if k[0] == 'key' else '?', w))
        return [(st, ('instr', tuple(metas)))]
    # results, options, control flow
    if last == 'branch':
        x = a[0]
        if x[0] == 'adt' and x[1] in (RESULT, OPTION) and isinstance(x[2], int):
            if x[1] == RESULT:
                return [(st, adt(CONTROL, 0, [x[3][0]]))] if x[2] == 0 else [(st, adt(CONTROL, 1, [err(x[3][0])]))]
            return [(st, adt(CONTROL, 0, [x[3][0]]))] if x[2] == 1 else [(st, adt(CONTROL, 1, [NONE]))]
        s2 = st.copy()
        return [(st, adt(CONTROL, 0, [TOP])), (s2, adt(CONTROL, 1, [err()]))]
    if last == 'from_residual':
        return [(st, err())]
    if last in ('map_err', 'map', 'and_then', 'or_else'):
        x = a[0]
        if x[0] == 'adt' and x[1] == RESULT and x[2] == 0 and last == 'map_err':
            return [(st, x)]
        if x[0] == 'adt' and x[1] == RESULT and x[2] == 1 and last in ('map', 'and_then'):
            return [(st, err())]
        return fork_result(st, TOP)
    if last in ('unwrap', 'expect', 'unwrap_or_default', 'unwrap_or'):
        x = a[0]
        if x[0] == 'adt' and x[1] == RESULT and x[2] == 0:
            return [(st, x[3][0])]
        if x[0] == 'adt' and x[1] == OPTION and x[2] == 1:
            return [(st, x[3][0])]
        return [(st, TOP)]
    if last in ('is_some', 'is_ok', 'is_none', 'is_err'):
        x = a[0]
        if x[0] == 'adt' and isinstance(x[2], int) and x[1] in (RESULT, OPTION):
            okv = (x[2] == 1) if x[1] == OPTION else (x[2] == 0)
            return [(st, INT(int(okv if last in ('is_some', 'is_ok') else not okv)))]
        return [(st, TOP)]
    if last == 'then_some':
        if a[0][0] == 'int':
            return [(st, some(a[1]) if a[0][1] else NONE)]
        return [(st, TOP)]
    if last in ('checked_add', 'checked_sub', 'checked_mul'):
        if a[0][0] == a[1][0] == 'int':
            r = {'checked_add': a[0][1] + a[1][1], 'checked_sub': a[0][1] - a[1][1], 'checked_mul': a[0][1] * a[1][1]}[last]
            return [(st, some(INT(r)) if 0 <= r < 2 ** 64 else NONE)]
        s2 = st.copy()
        return [(st, some(TOP)), (s2, NONE)]
    if last == 'saturating_sub':
        if a[0][0] == a[1][0] == 'int':
            return [(st, INT(max(0, a[0][1] - a[1][1])))]
        return [(st, TOP)]
    if last in ('max', 'min'):
        if a[0][0] == a[1][0] == 'int':
            return [(st, INT((max if last == 'max' else min)(a[0][1], a[1][1])))]
        return [(st, TOP)]
    if last in ('eq', 'ne'):
        x, y = a[0], a[1]
        x, y = deref(st, x), deref(st, y)
        if x[0] == y[0] == 'key' and isinstance(x[1], int) and isinstance(y[1], int):
            same = x[1] == y[1]
            return [(st, INT(int(same if last == 'eq' else not same)))]
        if x[0] == y[0] == 'int':
            return [(st, INT(int((x == y) if last == 'eq' else (x != y))))]
        return [(st, TOP)]
    # slices, arrays, vectors
    if last in ('index', 'index_mut'):
        # Index::index(&self, i) on arrays; SliceIndex::index(self = i, slice) on slices
        if len(args) == 2 and deref(st, args[1])[0] in ('accts', 'arr') and deref(st, args[0])[0] not in ('accts', 'arr'):
            base, iv = args[1], a[0]
        else:
            base, iv = args[0], a[1]
        bv = deref(st, base)
        if bv[0] == 'accts':
            if iv[0] == 'int':
                c = new_cell(); st.heap[c] = ('acct', bv[1] + iv[1] if isinstance(bv[1], int) else '?')
                return [(st, ('ref', c, ()))]
            if iv[0] == 'adt' and len(iv[3]) == 2 and iv[3][0][0] == 'int':
                c = new_cell(); st.heap[c] = ('accts', bv[1] + iv[3][0][1] if isinstance(bv[1], int) else '?')
                return [(st, ('ref', c, ()))]
            if iv[0] == 'adt' and len(iv[3]) == 0:
                return [(st, base)]
            c = new_cell(); st.heap[c] = ('accts', '?')
            return [(st, ('ref', c, ()))]
        if base[0] == 'ref' and bv[0] == 'arr' and iv[0] == 'int':
            return [(st, ('ref', base[1], base[2] + (('i', iv[1]),)))]
        if base[0] == 'ref' and bv[0] == 'arr' and iv[0] == 'adt' and len(iv[3]) == 2 and iv[3][0][0] == iv[3][1][0] == 'int':
            c = new_cell(); st.heap[c] = ('arr', bv[1][iv[3][0][1]:iv[3][1][1]])
            return [(st, ('ref', c, ()))]
        c = new_cell(); st.heap[c] = TOP
        return [(st, ('ref', c, ()))]
    if last in ('as_slice', 'as_mut_slice', 'deref', 'deref_mut', 'as_ref', 'borrow', 'each_ref', 'as_mut'):
        return [(st, args[0])]
    if last in ('to_vec', 'into_vec', 'into_boxed_slice', 'into', 'from', 'to_owned', 'clone', 'new') and \
            (name.startswith('alloc::') or name.startswith('core::convert') or name.startswith('core::clone') or last == 'clone'):
        return [(st, a[0] if a else TOP)]
    if last == 'len':
        x = a[0]
        return [(st, INT(len(x[1])) if x[0] == 'arr' else TOP)]
    if last in ('with_capacity',) or (name.startswith('alloc::vec::') and last == 'new'):
        return [(st, ('arr', ()))]
    if last == 'push' and args[0][0] == 'ref':
        v = load_path(st.heap.get(args[0][1], TOP), args[0][2])
        nv = ('arr', v[1] + (args[1],)) if v[0] == 'arr' else TOP
        st.heap[args[0][1]] = store_path(st.heap.get(args[0][1], TOP), args[0][2], nv)
        return [(st, adt('tuple', None, []))]
    if last in ('extend_from_slice', 'copy_from_slice', 'fill') and args[0][0] == 'ref':
        st.heap[args[0][1]] = store_path(st.heap.get(args[0][1], TOP), args[0][2], TOP)
        return [(st, adt('tuple', None, []))]
    if last == 'next':
        x = deref(st, args[0])
        if x[0] == 'adt' and len(x[3]) == 2 and x[3][0][0] == x[3][1][0] == 'int' and args[0][0] == 'ref':
            lo, hi = x[3][0][1], x[3][1][1]
            if lo < hi:
                st.heap[args[0][1]] = store_path(st.heap.get(args[0][1], TOP), args[0][2], ('adt', x[1], x[2], (INT(lo + 1), x[3][1])))
                return [(st, some(INT(lo)))]
            return [(st, NONE)]
        s2 = st.copy()
        return [(st, some(TOP)), (s2, NONE)]
    if last in ('get', 'try_from', 'try_into', 'from_utf8', 'create_program_address', 'create_with_seed') or \
            (name.startswith('solana_sysvar') and last == 'get'):
        return fork_result(st, TOP)
    return [(st, TOP)]

def resolve_trait_call(kind, env):
    """(fun id or None, trait name, method name)"""
    tref, midx = kind['Trait'][0], kind['Trait'][1]
    if isinstance(tref, dict) and 'skip_binder' in tref:
        tref = tref['skip_binder']
    t = hc(tref, TREF)
    if not isinstance(t, dict) or 'trait_decl_ref' not in t:
        return None, '?', '?'
    tid = t['trait_decl_ref']['id']
    tname = nm(TRAITD[tid]['item_meta']['name']) if tid in TRAITD else '?'
    names = trait_method_names(tid)
    mname = names[midx] if isinstance(midx, int) and midx < len(names) else str(midx)
    k = t.get('kind')
    impl = None
    if isinstance(k, dict) and 'TraitImpl' in k:
        impl = k['TraitImpl']['id']
    elif isinstance(k, dict) and 'Clause' in k:
        cl = k['Clause'][0]
        i = cl.get('Free', cl.get('Bound')) if isinstance(cl, dict) else None
        if isinstance(i, list):
            i = i[-1]
        impl = env[i] if isinstance(i, int) and i < len(env) else None
    if impl is not None:
        return impl_methods(impl).get(mname), tname, mname
    return None, tname, mname

def env_of_call(generics, env):
    out = []
    for r in (generics or {}).get('trait_refs', []):
        if isinstance(r, dict) and 'skip_binder' in r:
            r = r['skip_binder']
        t = hc(r, TREF)
        k = t.get('kind') if isinstance(t, dict) else None
        if isinstance(k, dict) and 'TraitImpl' in k:
            out.append(k['TraitImpl']['id'])
        elif isinstance(k, dict) and 'Clause' in k:
            cl = k['Clause'][0]
            i = cl.get('Free', cl.get('Bound')) if isinstance(cl, dict) else None
            if isinstance(i, list):
                i = i[-1]
            out.append(env[i] if isinstance(i, int) and i < len(env) else None)
        else:
            out.append(None)
    return out

# A function is account-free when no parameter or local of it has a type that mentions AccountInfo, a type
# parameter, a trait object or a function pointer, and it calls only account-free functions and bodiless functions
# that are neither account accessors nor cross-program calls nor boundaries, and no trait method. Such a function
# cannot read an account or make a call; when its arguments are not all known it is summarised (unknown result, and
# every value its mutable-reference arguments point to unknown), otherwise it is run.
def ty_mentions(t, depth=0):
    t = hc(t, TY)
    if depth > 40 or not isinstance(t, dict):
        return False
    k = next(iter(t)) if len(t) == 1 else None
    v = t.get(k) if k else None
    if k == 'Adt':
        if isinstance(v, dict) and v.get('id') == ACCOUNT_INFO:
            return True
        return any(ty_mentions(x, depth + 1) for x in (v or {}).get('generics', {}).get('types', []))
    if k in ('TypeVar', 'DynTrait', 'FnPtr', 'TraitType'):
        return True
    if k in ('Ref', 'RawPtr'):
        return ty_mentions(v[1] if k == 'Ref' else v[0], depth + 1)
    if k in ('Array', 'Slice'):
        return ty_mentions(v[0], depth + 1)
    return False

PURE = {}
CPI_NAMES = ('solana_program::program::', 'solana_cpi::', 'aspis_pool::account_write::', 'solana_account_info::')
def body_calls(block, out):
    for s in block['statements']:
        k = s['kind']
        if isinstance(k, str):
            continue
        kk = next(iter(k)); v = k[kk]
        if kk == 'Call':
            fn = v['call']['func']
            if 'Regular' in fn:
                kd = fn['Regular']['kind']
                out.append(('fun', kd['Fun']) if 'Fun' in kd else ('trait', None))
            else:
                out.append(('trait', None))
        elif kk == 'Switch':
            for br in v['branches']:
                body_calls(br, out)
        elif kk == 'Loop':
            body_calls(v, out)
def is_pure(fid):
    if fid in PURE:
        return PURE[fid]
    f = FUN.get(fid)
    body = f.get('body') if f else None
    name = FNAME.get(fid, '')
    if not (isinstance(body, dict) and 'Structured' in body):
        PURE[fid] = not name.startswith(CPI_NAMES)
        return PURE[fid]
    PURE[fid] = True
    b = body['Structured']
    pure = not any(ty_mentions(l['ty']) for l in b['locals']['locals'])
    if pure:
        calls = []
        body_calls(b['body'], calls)
        for kind, callee in calls:
            if kind == 'trait' or not is_pure(callee):
                pure = False
                break
    PURE[fid] = pure
    return pure

def carries_account(v, heap, depth=0):
    if depth > 20 or not isinstance(v, tuple) or not v:
        return False
    if v[0] in ('acct', 'accts', 'key', 'keyref', 'meta', 'instr'):
        return True
    if v[0] == 'ref':
        return carries_account(load_path(heap.get(v[1], TOP), v[2]), heap, depth + 1)
    if v[0] == 'adt':
        return any(carries_account(x, heap, depth + 1) for x in v[3])
    if v[0] == 'arr':
        return any(carries_account(x, heap, depth + 1) for x in v[1])
    return False

def concrete(v, heap, depth=0):
    if depth > 20 or v == TOP or v[0] == 'rd':
        return False
    if v[0] == 'ref':
        return concrete(load_path(heap.get(v[1], TOP), v[2]), heap, depth + 1)
    if v[0] == 'adt':
        return all(concrete(x, heap, depth + 1) for x in v[3])
    if v[0] == 'arr':
        return all(concrete(x, heap, depth + 1) for x in v[1])
    return True

def summarise(fid, args, st):
    f = FUN[fid]
    sig = f.get('signature') if isinstance(f.get('signature'), dict) else {}
    ins = sig.get('inputs', [])
    for i, a in enumerate(args):
        if a[0] == 'ref':
            t = hc(ins[i], TY) if i < len(ins) else None
            mut = isinstance(t, dict) and 'Ref' in t and t['Ref'][2] == 'Mut'
            if mut:
                st.heap[a[1]] = store_path(st.heap.get(a[1], TOP), a[2], TOP)
    PROF['summarised'] += 1
    return [(st, TOP)]

MEMO = {}
DEPTH = [0]
def call_function(fid, args, states, env, site):
    f = FUN.get(fid)
    structured = bool(f) and isinstance(f.get('body'), dict) and 'Structured' in f['body']
    if structured and is_pure(fid) and len(states) == 1:
        st = states[0]
        if not all(concrete(a, st.heap) for a in args) and not any(carries_account(a, st.heap) for a in args):
            return summarise(fid, args, st)
        if all(a[0] != 'ref' for a in args):
            key = (fid, tuple(args))
            if key in MEMO:
                return [(st, MEMO[key])]
            res = call_function_body(fid, args, states, env, site)
            if len(res) == 1:
                MEMO[key] = res[0][1]
            return res
    return call_function_body(fid, args, states, env, site)

def call_function_body(fid, args, states, env, site):
    """list of (state, return value)"""
    f = FUN.get(fid)
    name = FNAME.get(fid, '?')
    body = f.get('body') if f else None
    if not (isinstance(body, dict) and 'Structured' in body) or name in STACK or DEPTH[0] > 120:
        out = []
        for st in states:
            out.extend(external(name, args, st, site))
        return out
    b = body['Structured']
    TEMPS.append(set())
    frame = [new_cell() for _ in b['locals']['locals']]
    for st in states:
        for c in frame:
            st.heap[c] = TOP
        for i, v in enumerate(args):
            if i + 1 < len(frame):
                st.heap[frame[i + 1]] = v
    STACK.append(name); DEPTH[0] += 1
    try:
        res = exec_block(b['body'], frame, states, env)
    finally:
        STACK.pop(); DEPTH[0] -= 1
        temps = TEMPS.pop()
    out = []
    for st in res['return']:
        rv = st.heap.get(frame[0], TOP)
        keep = reachable_cells(st.heap, [rv])
        for c in temps:
            if c not in keep:
                st.heap.pop(c, None)
        TEMPS[-1].update(keep & temps)
        out.append((st, rv))
    return out

def merge_with_values(pairs):
    """as merge, with the returned value kept with its state"""
    by = collections.OrderedDict()
    for st, v in pairs:
        # returns are kept apart by call history and by the variant of an enum result (an Ok path is not joined
        # with error paths)
        tag = (v[1], v[2]) if v[0] == 'adt' and isinstance(v[2], int) else None
        lst = by.setdefault((st.key(), tag), [])
        for i, (t, w) in enumerate(lst):
            if w == v and t.heap == st.heap:
                lst[i] = (State(t.heap, t.D, t.R, t.calls | st.calls), w)
                break
        else:
            lst.append((st, v))
    out = []
    for k, lst in by.items():
        if len(lst) > KEEP:
            j, w = lst[0]
            for t, x in lst[1:]:
                j, w = join_two(j, t), join(w, x)
            out.append((j, w))
        else:
            out.extend(lst)
    return out

def exec_call(stmt, frame, states, env, site):
    c = stmt['call']
    fn = c['func']
    out_states = []
    if 'Regular' not in fn:
        for st in states:
            write(st, frame, stmt['dest'], TOP, site)
        return states
    kind = fn['Regular']['kind']
    generics = fn['Regular'].get('generics')
    # evaluate the arguments in each state (they can differ)
    groups = []
    for st in states:
        args = [eval_operand(st, frame, a, site) for a in c['args']]
        groups.append((st, args))
    if 'Fun' in kind:
        fid = kind['Fun']
        callee_env = env_of_call(generics, env)
        res = []
        for st, args in groups:
            res.extend(call_function(fid, args, [st], callee_env, site))
    elif 'Trait' in kind:
        fid, tname, mname = resolve_trait_call(kind, env)
        callee_env = env_of_call(generics, env)
        res = []
        for st, args in groups:
            if tname in RUNTIME_TRAITS and mname in RETURN_BOUNDARIES:
                res.extend(return_boundary_call(fid, 'aspis_pool::account_write::' + mname, args, st, site, c, callee_env))
            elif fid is not None:
                res.extend(call_function(fid, args, [st], callee_env, site))
            elif tname in RUNTIME_TRAITS:
                prefix = 'aspis_pool::account_write::' if mname in BOUNDARY_COPIES or mname in RETURN_BOUNDARIES else 'solana_program::program::'
                if mname in ('invoke', 'invoke_signed') or mname in BOUNDARY_COPIES:
                    # the runtime method's argument 0 is `self`
                    res.extend(external(prefix + mname, args[1:] if mname in BOUNDARY_COPIES or mname.startswith('invoke') else args, st, site))
                else:
                    res.append((st, TOP))
            else:
                WARN['unresolved trait call %s::%s' % (tname, mname)] += 1
                res.append((st, TOP))
    else:
        res = [(st, TOP) for st, _ in groups]
    res = merge_with_values(res)
    for st, v in res:
        write(st, frame, stmt['dest'], v, site)
        out_states.append(st)
    return out_states

# ---------------------------------------------------------------- statements and blocks
def empty_outcome():
    return {'next': [], 'return': [], 'break': collections.defaultdict(list), 'continue': collections.defaultdict(list)}

def site_of(s, frame_name):
    return '%s (%s)' % (span_of(s.get('span')), frame_name.split('::')[-1])


def exec_block(block, frame, states, env):
    out = empty_outcome()
    cur = states
    for s in block['statements']:
        if not cur:
            break
        PROF['stmts'] += 1
        PROF_FN[STACK[-1] if STACK else '?'] += len(cur)
        if PROFILE and PROF['stmts'] % 200000 == 0:
            sys.stderr.write('stmts %d states %d depth %d stack %s\n  top %s\n' % (PROF['stmts'], len(cur), len(STACK),
                ' > '.join(x.split('::')[-1] for x in STACK[-6:]), PROF_FN.most_common(6)))
        k = s['kind']
        kk = k if isinstance(k, str) else next(iter(k))
        v = None if isinstance(k, str) else k[kk]
        site = site_of(s, STACK[-1] if STACK else '?')
        if kk == 'Assign':
            for st in cur:
                val = eval_rvalue(st, frame, v[1], site)
                write(st, frame, v[0], val, site)
        elif kk == 'Call':
            cur = exec_call(v, frame, cur, env, site)
        elif kk == 'Switch':
            data, branches = v['data'], v['branches']
            sc = data['scrutinee']
            sk = next(iter(sc))
            parts = collections.defaultdict(list)
            for st in cur:
                if sk == 'Discriminant':
                    x = read(st, frame, sc['Discriminant'], site)
                    val = x[2] if x[0] == 'adt' and isinstance(x[2], int) else None
                else:
                    x = eval_operand(st, frame, sc['Value'], site)
                    check_use(st, (x,), site)
                    val = x[1] if x[0] == 'int' else None
                targets = []
                if val is None:
                    targets = [bi for _, bi in data['branches']] + ([data['fallback']] if data.get('fallback') is not None else [])
                else:
                    for bv, bi in data['branches']:
                        cv = const_value(bv)
                        if cv[0] == 'int' and cv[1] == val:
                            targets = [bi]
                            break
                    if not targets and data.get('fallback') is not None:
                        targets = [data['fallback']]
                for n, bi in enumerate(sorted(set(targets))):
                    parts[bi].append(st if n == 0 else st.copy())
            nxt = []
            for bi, sts in parts.items():
                o = exec_block(branches[bi], frame, sts, env)
                nxt.extend(o['next'])
                out['return'].extend(o['return'])
                for d, l in o['break'].items():
                    out['break'][d].extend(l)
                for d, l in o['continue'].items():
                    out['continue'][d].extend(l)
            cur = merge(nxt)
        elif kk == 'Loop':
            cur = exec_loop(v, frame, cur, env, out)
        elif kk == 'Return':
            out['return'].extend(cur); cur = []
        elif kk == 'Break':
            out['break'][v].extend(cur); cur = []
        elif kk == 'Continue':
            out['continue'][v].extend(cur); cur = []
        elif kk in ('Abort', 'Panic', 'UndefinedBehavior', 'UnwindResume', 'UnwindTerminate', 'Error'):
            cur = []
        elif kk == 'Assert':
            keep = []
            for st in cur:
                x = eval_operand(st, frame, v['assert']['cond'], site)
                check_use(st, (x,), site)
                if x[0] == 'int' and bool(x[1]) != bool(v['assert'].get('expected', True)):
                    continue
                keep.append(st)
            cur = keep
        elif kk == 'StorageDead':
            for st in cur:
                st.heap[frame[v]] = TOP
        # StorageLive, Drop, Nop, PlaceMention, Borrowck, SetDiscriminant: no effect on what is tracked
    out['next'].extend(cur)
    return out

def exec_loop(block, frame, states, env, outer):
    exits = []
    cur = merge(states)
    seen = {}
    entry_cells = set().union(*(set(st.heap) for st in cur)) if cur else set()
    def same(a, b):
        return all(a.get(c, TOP) == b.get(c, TOP) for c in entry_cells)
    for it in range(10 ** 6):
        if not cur:
            break
        o = exec_block(block, frame, cur, env)
        outer['return'].extend(o['return'])
        exits.extend(o['break'].get(0, []))
        for d, l in o['break'].items():
            if d > 0:
                outer['break'][d - 1].extend(l)
        for d, l in o['continue'].items():
            if d > 0:
                outer['continue'][d - 1].extend(l)
        again = merge(o['continue'].get(0, []) + o['next'])
        if it >= MAX_UNROLL:
            # widen: join with the previous head state of the same call history; stop when nothing changes
            nxt = []
            for st in again:
                k = st.key()
                if k in seen:
                    j = join_two(seen[k], st)
                    if same(j.heap, seen[k].heap) and j.calls == seen[k].calls:
                        continue
                    seen[k] = j
                    nxt.append(j.copy())
                else:
                    seen[k] = st
                    nxt.append(st.copy())
            cur = nxt
        else:
            for st in again:
                seen[st.key()] = st if st.key() not in seen else join_two(seen[st.key()], st)
            cur = again
    return merge(exits)

# ---------------------------------------------------------------- run
def root_args(fid):
    f = FUN[fid]
    b = f['body']['Structured']
    n = b['locals']['arg_count']
    st = State({}, frozenset(), frozenset(), frozenset())
    args = []
    for i in range(1, n + 1):
        loc = b['locals']['locals'][i]
        name = loc.get('name') or ''
        c = new_cell()
        if name == 'accounts':
            st.heap[c] = ('accts', 0)
        elif name in ('runtime', 'host'):
            st.heap[c] = ('runtime',)
        else:
            st.heap[c] = TOP
        args.append(('ref', c, ()) if name in ('accounts', 'runtime', 'host', 'program_id', 'instruction_data', 'rent') else TOP)
    return st, args

by_name = {n: i for i, n in FNAME.items()}
summary = []
for r in ROOTS:
    fid = by_name.get(r)
    if fid is None:
        print('root not found: %s' % r)
        summary.append((r, 'NOT FOUND'))
        continue
    st, args = root_args(fid)
    f = FUN[fid]
    env = [None] * len(f['generics'].get('trait_clauses', []))
    res = call_function(fid, args, [st], env, 'root')
    summary.append((r, '%d final states' % len(res)))

bad = 0
lines = []
for (h, site, acct, field), e in READS.items():
    reasons = e['reasons']
    fail = any(k.startswith('NONE') or k.startswith('UNKNOWN') for k in reasons)
    bad += int(fail)
    calls = sorted(e["calls"], key=str)
    detail = []
    for csite, ckind, metas in calls:
        a = acct.split('[')[1].rstrip(']')
        a = int(a) if a.isdigit() else a
        passed = [w for k, w in metas if k == a]
        detail.append('%s %s: %s' % (ckind, csite.split(' (')[0], 'not passed' if not passed else ('passed writable' if any(passed) else 'passed read-only')))
    lines.append('%s\t%s\t%s\t%s\t%s\t%s\t%s' % ('FAIL' if fail else 'ok', h, acct, field, site, ' '.join('%s x%d' % kv for kv in sorted(reasons.items())), '; '.join(detail)))

print('roots: ' + '; '.join('%s: %s' % x for x in summary))
print('reads before any call (not listed): %d' % sum(PRECALL.values()))
print('verdict\thandler\taccount\tfield\tread site\treasons over the paths reaching it\tcalls before it on those paths (for this account)')
for l in lines:
    print(l)
mbad = 0
print('values read before a call and used after it (moved reads): handler, account, field, read site, use site, reasons, calls between')
for (h, rsite, acct, field, usite), e in MOVED.items():
    fail = any(k.startswith('NONE') for k in e['reasons'])
    mbad += int(fail)
    print('%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s' % ('FAIL' if fail else 'ok', h, acct, field, rsite, usite,
        ' '.join('%s x%d' % kv for kv in sorted(e['reasons'].items())),
        '; '.join(sorted('%s %s' % (k, c.split(' (')[0]) for c, k, m in e['calls']))))
print('moved reads: %d uses, %d without a reason' % (len(MOVED), mbad))
bad += mbad
print('cross-program call sites (handler, site, call, account lists [(account, writable)]):')
for (h, site, kind), ms in CALLSITES.items():
    suffix = ''
    if kind in RETURN_BOUNDARIES:
        assert (h, site, kind) in _RETURN_BINDINGS, 'missing argument binding for real boundary inventory row'
        suffix = '\t' + json.dumps(_RETURN_BINDINGS[(h, site, kind)], sort_keys=True, separators=(',', ':'))
    print('  %s\t%s\t%s\t%s' % (h, site, kind, ' | '.join(str(list(m)) for m in sorted(ms, key=str))) + suffix)
if WARN:
    print('analysis notes:')
    for w, n in WARN.most_common():
        print('  %s x%d' % (w, n))
print('System instruction account lists parsed from the SDK source: %s' % ', '.join('%s=%s' % (k, v) for k, v in sorted(SYS_METAS.items())))
print("gate (viii') account-sensitive read after call: %s (%d post-call reads, %d moved-read uses, %d without a reason)" % ('pass' if bad == 0 else 'FAIL', len(lines), len(MOVED), bad))
if JSON_OUT:
    json.dump({'reads': [l.split('\t') for l in lines], 'calls': [[h, s, k, sorted(map(list, ms))] for (h, s, k), ms in CALLSITES.items()]}, open(JSON_OUT, 'w'), indent=1)
sys.exit(0 if bad == 0 else 1)
