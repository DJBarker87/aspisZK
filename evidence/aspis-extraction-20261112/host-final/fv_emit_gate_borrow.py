#!/usr/bin/env python3
"""X7 gate (xi), borrow confinement (lane Y1, 15 November; the soundness lead's obligation O-BORROW, research
2ad751d85e8): in a program's emitted LLBC, every mutable borrow of an account cell is inside an account-write boundary
body. A tool record; nothing here is a proof.

Sites. Every call, in the body of a function of the program's crates (the config's `crates`), of
  - a MUTABLE borrow: AccountInfo::try_borrow_mut_data, try_borrow_mut_lamports, realloc, resize (they take the data
    RefCell mutably), core::cell::RefCell::borrow_mut / try_borrow_mut;
  - a SHARED guard: AccountInfo::try_borrow_data, try_borrow_lamports, RefCell::borrow / try_borrow (a Ref returned to
    the caller);
  - an ACCESSOR: AccountInfo::lamports, data_len, data_is_empty, try_lamports, try_data_len, try_data_is_empty (a
    shared borrow taken and released inside the SDK call);
  - any other method of AccountInfo except clone, signer_key, unsigned_key, new and its drop: UNCLASSIFIED.
The boundary bodies are the config's write_boundaries and cpi_read_boundaries. They are opaque in the emission (the
config names them opaque), so their own sites are read from their source text in the tree (each function's text, as
gate (vi) finds it) and printed; a call site in the LLBC inside a boundary (if a boundary is not opaque) counts as
inside.
For every shared-guard and accessor site outside the boundaries the step prints the enclosing function, its file and
line, whether the guard can escape the enclosing function (a core::cell::Ref or RefMut in the function's return type),
whether the enclosing function makes, directly or through its callees in the LLBC, a cross-program call (the config's
cpi_call_externals, a runtime trait method whose name starts with `invoke`) or a boundary call, and the handlers (the
config's raw_roots and rac_roots) that reach it. A shared site whose guard does not escape and whose function makes no
such call is a LEAF READ; any other is listed TO REVIEW. Neither fails the gate: the lead asked for them to be reported,
not decided here.
FAIL iff a mutable-borrow site lies outside the boundary bodies, an AccountInfo method is unclassified, or a boundary's
source text is not found. With --plant <llbc>, the same analysis on a planted emission of the same code, whose extra
sites over this emission (compared by class, enclosing function and callee, lines ignored) must be exactly one
mutable-borrow site outside the boundaries in --plant-function; otherwise FAIL.
usage: fv_emit_gate_borrow.py <out.llbc> <program config.json> <tree dir> [--label L] [--plant LLBC --plant-function F]
Last line: `gate (xi) borrow confinement <label>: pass|FAIL (...)`."""
import argparse, json, os, re, sys
from collections import Counter, defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fv_emit_gate_iterwalk import L  # noqa: E402

MUT = {'try_borrow_mut_data', 'try_borrow_mut_lamports', 'realloc', 'resize'}
SHARED = {'try_borrow_data', 'try_borrow_lamports'}
ACCESSOR = {'lamports', 'data_len', 'data_is_empty', 'try_lamports', 'try_data_len', 'try_data_is_empty'}
NOBORROW = {'clone', 'signer_key', 'unsigned_key', 'new'}
CELL_MUT, CELL_SHARED = {'borrow_mut', 'try_borrow_mut'}, {'borrow', 'try_borrow'}
SRC_RE = re.compile(r'\.(try_borrow_mut_data|try_borrow_mut_lamports|try_borrow_data|try_borrow_lamports|borrow_mut|'
                    r'try_borrow_mut|try_borrow|borrow|lamports|data_len|data_is_empty|try_lamports|try_data_len|'
                    r'try_data_is_empty|realloc|resize)\s*\(')


class G(L):
    def __init__(self, path):
        super().__init__(path)
        self.SPAN = {}
        st = [json.load(open(path))]
        while st:
            v = st.pop()
            if isinstance(v, dict):
                for k, w in v.items():
                    if k in ('HashConsedValue', 'Value') and isinstance(w, list) and len(w) == 2 and isinstance(w[0], int):
                        if isinstance(w[1], dict) and 'data' in w[1] and 'generated_from_span' in w[1]:
                            self.SPAN.setdefault(w[0], w[1])
                    st.append(w)
            elif isinstance(v, list):
                st.extend(v)
        self.files = {f['id']: (f['name'].get('Local') or f['name'].get('Virtual') or str(f['name']))
                      for f in self.tr.get('files', []) if isinstance(f, dict) and 'id' in f}

    def where(self, sp):
        if isinstance(sp, dict) and 'Deduplicated' in sp:
            sp = self.SPAN.get(sp['Deduplicated'])
        if isinstance(sp, dict) and 'data' in sp:
            d = sp['data']
            return '%s:%s' % (self.files.get(d.get('file_id'), '?'), d.get('beg', {}).get('line', '?'))
        return '?'


def callee_class(g, cname, fullname):
    segs = cname.split('::')
    meth = segs[-1]
    if segs[0] == 'solana_account_info' and 'AccountInfo' in fullname:
        if meth in MUT:
            return 'MUTABLE'
        if meth in SHARED:
            return 'SHARED'
        if meth in ACCESSOR:
            return 'ACCESSOR'
        if meth in NOBORROW or meth.startswith('{'):
            return None
        return 'UNCLASSIFIED'
    if segs[:2] == ['core', 'cell'] and 'RefCell' in fullname:
        if meth in CELL_MUT:
            return 'MUTABLE'
        if meth in CELL_SHARED:
            return 'SHARED'
    return None


def ret_has_guard(g, f):
    out = f.get('signature', {}).get('output')
    seen, st = 0, [out]
    while st and seen < 5000:
        seen += 1
        t = g.res(st.pop())
        if isinstance(t, dict):
            if 'Adt' in t:
                n = g.adt_name(t['Adt'].get('id'))
                if n.split('::')[-1] in ('Ref', 'RefMut') and n.startswith('core::cell'):
                    return True
            st.extend(t.values())
        elif isinstance(t, list):
            st.extend(t)
    return False


def analyse(path, cfg):
    g = G(path)
    crates = cfg['crates']
    local = lambda n: n.split('::')[0] in crates
    bnames = cfg['write_boundaries'] + (cfg.get('cpi_read_boundaries', []) + [b for b in cfg.get('return_data_boundaries', []) if b.startswith('account_write.')])
    suffix = lambda lean: '::' + lean.replace('.', '::')
    is_boundary = lambda n: any(n.endswith(suffix(b)) for b in bnames)
    cpi = [suffix(c)[2:] for c in cfg.get('cpi_call_externals', ['solana_program.program.invoke', 'solana_program.program.invoke_signed'])]
    name = {fid: g.nm(f['item_meta']['name']) for fid, f in g.funs.items()}
    calls, sites = defaultdict(set), []
    effect_direct = defaultdict(list)
    for fid, f in g.funs.items():
        fname = name[fid]
        if not local(fname) or not f.get('body'):
            continue
        st = [(f['body'], None)]
        while st:
            v, sp = st.pop()
            if isinstance(v, dict):
                sp = v.get('span', sp)
                fn = v.get('func') if isinstance(v.get('func'), dict) else None
                if fn and 'Regular' in fn:
                    k = fn['Regular'].get('kind', {})
                    if 'Fun' in k:
                        cid = k['Fun']
                        cid = cid.get('Regular', cid) if isinstance(cid, dict) else cid
                        cal = g.funs.get(cid)
                        if cal is not None:
                            cname = name[cid]
                            calls[fid].add(cid)
                            if is_boundary(cname) or any(cname.endswith(c) for c in cpi):
                                effect_direct[fid].append(cname)
                            cls = callee_class(g, cname, g.full_name(cal['item_meta']['name']))
                            if cls:
                                sites.append((cls, fid, cname, g.where(sp)))
                    elif 'Trait' in k:
                        r = g.tref(k['Trait'][0])
                        idx = k['Trait'][1]
                        if isinstance(r, dict) and 'trait_decl_ref' in r:
                            tdr = r['trait_decl_ref']
                            tdr = tdr.get('skip_binder', tdr)
                            m = g.method_name(tdr['id'], idx) if isinstance(idx, int) else str(idx)
                            if str(m).startswith('invoke'):
                                effect_direct[fid].append('%s::%s (trait)' % (g.trait_name(tdr['id']), m))
                for w in v.values():
                    st.append((w, sp))
            elif isinstance(v, list):
                st.extend((w, sp) for w in v)
    # transitive: functions that make a cross-program or boundary call
    effect = {fid for fid in effect_direct}
    changed = True
    while changed:
        changed = False
        for fid, cs in calls.items():
            if fid not in effect and cs & effect:
                effect.add(fid)
                changed = True
    roots = cfg.get('raw_roots', []) + cfg.get('rac_roots', [])
    reach = {}
    for r in roots:
        rid = [fid for fid, n in name.items() if n.endswith(suffix(r)) and local(n)]
        seen, st = set(rid), list(rid)
        while st:
            x = st.pop()
            for y in calls.get(x, ()):
                if y not in seen:
                    seen.add(y)
                    st.append(y)
        reach[r.split('.')[-1]] = seen
    rows = []
    for cls, fid, cname, wh in sites:
        f = g.funs[fid]
        inside = is_boundary(name[fid])
        esc = ret_has_guard(g, f)
        eff = fid in effect
        hs = sorted(h for h, s in reach.items() if fid in s)
        if cls == 'MUTABLE':
            status = 'inside a boundary body' if inside else 'FAIL: mutable borrow outside the boundary bodies'
        elif cls == 'UNCLASSIFIED':
            status = 'FAIL: AccountInfo method not classified'
        elif inside:
            status = 'inside a boundary body'
        else:
            status = 'LEAF READ' if not esc and not eff else 'TO REVIEW'
        why = []
        if esc:
            why.append('guard type in the return type')
        if eff:
            why.append('the function reaches a cross-program or boundary call (%s)' % ', '.join(
                sorted(set(effect_direct.get(fid, [])))[:3] or ['through a callee']))
        rows.append((cls, name[fid], wh, cname.split('::')[-1], status, '; '.join(why) or '-', ','.join(hs) or '-'))
    return g, rows


def boundary_sources(cfg, tree):
    out, missing = [], []
    own = cfg['crate_dirs'][0]
    for b in cfg['write_boundaries'] + (cfg.get('cpi_read_boundaries', []) + [b for b in cfg.get('return_data_boundaries', []) if b.startswith('account_write.')]):
        mod, fn = b.rsplit('.', 1)
        p = os.path.join(tree, own, 'src', *mod.split('.')) + '.rs'
        if not os.path.exists(p):
            missing.append(b)
            continue
        t = open(p).read()
        m = re.search(r'(?m)^[ \t]*(?:#\[[^\]\n]*\]\s*\n[ \t]*)*(?:pub(?:\([a-z]+\))?[ \t]+)?fn[ \t]+' + fn + r'\b', t)
        if not m:
            missing.append(b)
            continue
        k = t.index('{', t.index(')', m.end()))
        if '-> ' in t[m.end():k]:
            k = t.index('{', t.index('->', m.end()))
        d, i = 0, k
        while True:
            d += {'{': 1, '}': -1}.get(t[i], 0)
            if d == 0:
                break
            i += 1
        body = t[m.start():i + 1]
        base = t.count('\n', 0, m.start()) + 1
        for c in SRC_RE.finditer(body):
            out.append((b, '%s:%d' % (os.path.relpath(p, tree), base + body.count('\n', 0, c.start())), c.group(1)))
    return out, missing


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('llbc')
    ap.add_argument('config')
    ap.add_argument('tree')
    ap.add_argument('--label', default='')
    ap.add_argument('--plant')
    ap.add_argument('--plant-function', default='')
    a = ap.parse_args()
    cfg = json.load(open(a.config))
    g, rows = analyse(a.llbc, cfg)
    src, missing = boundary_sources(cfg, a.tree)
    print('# boundary bodies (source text; opaque in the emission): every borrow or accessor call, in order')
    for b, wh, m in src:
        print('inside\t%s\t%s\t%s' % (b, wh, m))
    for b in missing:
        print('FAIL\tboundary source text not found: %s' % b)
    print('class\tenclosing function\tsite\tcallee\tstatus\tfacts\thandlers reaching it')
    order = {'MUTABLE': 0, 'UNCLASSIFIED': 1, 'SHARED': 2, 'ACCESSOR': 3}
    for r in sorted(rows, key=lambda r: (order[r[0]], r[4], r[1], r[2])):
        print('\t'.join(r))
    c = Counter((r[0], r[4].split(':')[0]) for r in rows)
    bad = sum(1 for r in rows if r[4].startswith('FAIL')) + len(missing)
    print('# sites in the LLBC: mutable %d (outside the boundaries %d); shared guards %d (leaf reads %d, to review %d); '
          'accessors %d (leaf %d, to review %d); unclassified %d; boundary-body sites from source %d' % (
              sum(v for (k, _), v in c.items() if k == 'MUTABLE'), c[('MUTABLE', 'FAIL')],
              sum(v for (k, _), v in c.items() if k == 'SHARED'), c[('SHARED', 'LEAF READ')], c[('SHARED', 'TO REVIEW')],
              sum(v for (k, _), v in c.items() if k == 'ACCESSOR'), c[('ACCESSOR', 'LEAF READ')],
              c[('ACCESSOR', 'TO REVIEW')], c[('UNCLASSIFIED', 'FAIL')], len(src)))
    teeth = ''
    if a.plant:
        _, prow = analyse(a.plant, cfg)
        key = lambda r: (r[0], r[1], r[3], r[4])
        extra = Counter(map(key, prow)) - Counter(map(key, rows))
        gone = Counter(map(key, rows)) - Counter(map(key, prow))
        for k, n in sorted(extra.items()):
            print('plant extra\t%s\t%s\t%s\t%s\t(x%d)' % (k[0], k[1], k[2], k[3], n))
        for k, n in sorted(gone.items()):
            print('plant missing\t%s\t%s\t%s\t%s\t(x%d)' % (k[0], k[1], k[2], k[3], n))
        ok = (sum(extra.values()) == 1 and not gone and all(k[0] == 'MUTABLE' and k[3].startswith('FAIL') and
                                                            k[1].endswith('::' + a.plant_function) for k in extra))
        teeth = '; plant: %s' % ('fires at the planted site only' if ok else 'NOT AS EXPECTED')
        if not ok:
            bad += 1
    print('gate (xi) borrow confinement %s: %s (%d mutable borrows outside the boundary bodies, %d unclassified, %d shared '
          'and accessor sites listed, %d to review%s)' % (
              a.label, 'pass' if not bad else 'FAIL', c[('MUTABLE', 'FAIL')], c[('UNCLASSIFIED', 'FAIL')],
              sum(1 for r in rows if r[0] in ('SHARED', 'ACCESSOR')),
              sum(1 for r in rows if r[4] == 'TO REVIEW'), teeth))
    return 0


if __name__ == '__main__':
    sys.exit(main())
