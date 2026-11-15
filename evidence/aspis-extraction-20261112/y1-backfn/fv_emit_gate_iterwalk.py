#!/usr/bin/env python3
"""Gate (ix), LLBC side: iterator walks the translator's model cannot give a write back through (lead, 15 November,
after the privacy lead's section H, branch codex/pv-aspis-rev2b-20261112 d56f70c663e). A tool record; nothing here is
a proof.

Rules, on every call in the body of a function of the LLBC whose crate is one of the given prefixes:
  E1  a call of a method of core::iter::traits::iterator::Iterator or core::iter::traits::double_ended::
      DoubleEndedIterator other than `next` / `next_back` (by the callee's trait impl, its trait default, or a call
      through a trait clause) where the iterator is mutable: its Item type, or its Self type, is or contains `&mut`
      or a std iterator type whose last name segment contains `Mut` (IterMut, ChunksMut, ...). Such a method walks the
      iterator inside std; in this tool pair it becomes an external axiom (or a library model) with no give-back of
      the items the walk writes (privacy lead's H.3: for_each, rfold, rposition, nth_back, last).
  E2  a call that instantiates a type parameter of the callee with a type that is or contains `&mut` (directly, in
      a type argument, in an array, slice or tuple, or in a field of a struct or closure of the inspected crates) or
      a std iterator type whose name contains `Mut`. Not a hit when:
      - the callee is a function of the inspected crates whose body the LLBC contains (its body is inspected);
      - (mechanical, lead 15 November) every occurrence of each such instantiated type parameter in the callee's LLBC
        signature, inputs and output, sits behind a shared reference with no interior-mutability type
        (UnsafeCell, Cell, RefCell, RefMut, OnceCell, LazyCell, SyncUnsafeCell, Mutex, RwLock, OnceLock, LazyLock,
        AtomicPtr) between that reference and the parameter, and no input of the callee holds `&mut` or `*mut`:
        no mutable access to the instantiated value is possible through the call (printed as EXEMPT-SHARED);
      - the callee (and, if the entry gives `<..>`, its instantiation) is listed in --keeps: a library definition
        shown to keep the write; each entry carries its evidence status, printed on a KEEP line, and a pass that
        uses an entry whose status says `pending` is printed as provisional.
  E3  (added: the gap E2's exemption leaves) a call of `next` / `next_back` through a trait clause (the iterator is a
      type parameter of the inspected function) whose Item type is or contains `&mut`. The translator's library models
      the trait method as `Self -> Result (Option Item x Self)`, with no give-back of the item: every generic walk of
      a mutable iterator loses the write (privacy lead's x_fwd_generic, G shape 5).
Exit 0 always; the last line is `gate (ix-E) <label>: pass|FAIL (<n> hits)`, with `provisional` when a pending keep
was used.
usage: fv_emit_gate_iterwalk.py <out.llbc> <crate prefixes, comma separated> [--keeps file] [--label L]"""
import argparse, json, sys
from collections import defaultdict

TY_KEYS = {'Adt', 'TypeVar', 'Literal', 'Never', 'Ref', 'RawPtr', 'TraitType', 'DynTrait', 'FnPtr', 'FnDef',
           'PtrMetadata', 'Array', 'Slice', 'Error'}
ITER_TRAITS = {'core::iter::traits::iterator::Iterator', 'core::iter::traits::double_ended::DoubleEndedIterator'}
STEP = {'next', 'next_back'}


class L:
    def __init__(self, path):
        doc = json.load(open(path))
        self.tr = tr = doc.get('translated', doc)
        self.version = doc.get('charon_version')
        self.TY, self.TREF = {}, {}
        stack = [doc]
        while stack:
            v = stack.pop()
            if isinstance(v, dict):
                for k, w in v.items():
                    if k in ('HashConsedValue', 'Value') and isinstance(w, list) and len(w) == 2 and isinstance(w[0], int):
                        pl = w[1]
                        if isinstance(pl, dict) and len(pl) == 1 and next(iter(pl)) in TY_KEYS:
                            self.TY.setdefault(w[0], pl)
                        elif isinstance(pl, dict) and 'trait_decl_ref' in pl:
                            self.TREF.setdefault(w[0], pl)
                    stack.append(w)
            elif isinstance(v, list):
                stack.extend(v)
        self.funs = {f['def_id']: f for f in tr.get('fun_decls', []) if f}
        self.impls = {t['def_id']: t for t in tr.get('trait_impls', []) if t}
        self.types = {t['def_id']: t for t in tr.get('type_decls', []) if t}
        self.traits = {t['def_id']: t for t in tr.get('trait_decls', []) if t}
        self._mut = {}

    @staticmethod
    def nm(name):
        out = []
        for e in name:
            if 'Ident' in e:
                out.append(e['Ident'][0])
            elif 'Impl' in e:
                out.append('{impl}')
            else:
                out.append('{%s}' % next(iter(e)))
        return '::'.join(out)

    def ty_str(self, t, depth=0):
        t = self.res(t)
        if not isinstance(t, dict) or depth > 6:
            return '?'
        if 'TypeVar' in t:
            return 'T'
        if 'Ref' in t:
            return ('&mut ' if t['Ref'][2] == 'Mut' else '&') + self.ty_str(t['Ref'][1], depth + 1)
        if 'Adt' in t:
            a = t['Adt']
            if a.get('builtin') == 'Tuple' or a.get('id') == 'Tuple':
                return '(%s)' % ', '.join(self.ty_str(x, depth + 1) for x in a.get('generics', {}).get('types', []))
            return self.adt_name(a.get('id')) or str(a.get('builtin'))
        if 'Slice' in t:
            return '[slice]'
        if 'Array' in t:
            return '[array]'
        if 'Literal' in t:
            return json.dumps(t['Literal'])
        return next(iter(t))

    def full_name(self, name):
        """the name with every impl block written `{impl Trait for Self}` or `{impl Self}` (for --keeps)"""
        out = []
        for e in name:
            if 'Ident' in e:
                out.append(e['Ident'][0])
            elif 'Impl' in e:
                im = e['Impl']
                if isinstance(im, dict) and 'Trait' in im:
                    ti = self.impls.get(im['Trait'])
                    if ti:
                        tr = ti['impl_trait']
                        tys = tr.get('generics', {}).get('types', [])
                        out.append('{impl %s for %s}' % (self.trait_name(tr['id']).split('::')[-1],
                                                         self.ty_str(tys[0]) if tys else '?'))
                    else:
                        out.append('{impl ?}')
                elif isinstance(im, dict) and 'Ty' in im:
                    out.append('{impl %s}' % self.ty_str(im['Ty'].get('skip_binder')))
                else:
                    out.append('{impl}')
            else:
                out.append('{%s}' % next(iter(e)))
        return '::'.join(out)

    def res(self, t, table=None):
        table = self.TY if table is None else table
        for _ in range(1000):
            if isinstance(t, dict) and len(t) == 1 and 'Deduplicated' in t:
                t = table.get(t['Deduplicated'])
            elif isinstance(t, dict) and len(t) == 1 and 'Value' in t and isinstance(t['Value'], list):
                t = t['Value'][1]
            else:
                return t
        return t

    def tref(self, r):
        return self.res(r, self.TREF)

    def trait_name(self, tid):
        t = self.traits.get(tid)
        return self.nm(t['item_meta']['name']) if t else '?'

    def method_name(self, tid, idx):
        t = self.traits.get(tid)
        try:
            return t['methods'][idx]['skip_binder']['name']
        except (KeyError, IndexError, TypeError):
            return '?%s' % idx

    def adt_name(self, i):
        if isinstance(i, dict):
            i = i.get('Adt', i.get('id'))
        t = self.types.get(i) if isinstance(i, int) else None
        return self.nm(t['item_meta']['name']) if t else ''

    def mutty(self, t, local_prefixes, depth=0):
        """t is or contains &mut, or a std iterator type named ...Mut..., or a local struct/closure field that does."""
        t = self.res(t)
        if not isinstance(t, dict) or depth > 60:
            return False
        if 'Ref' in t:
            r = t['Ref']
            return r[2] == 'Mut' or self.mutty(r[1], local_prefixes, depth + 1)
        if 'Adt' in t:
            a = t['Adt']
            g = a.get('generics', {})
            if any(self.mutty(x, local_prefixes, depth + 1) for x in g.get('types', [])):
                return True
            i = a.get('id')
            if isinstance(i, int):
                n = self.adt_name(i)
                if 'Mut' in n.split('::')[-1]:
                    return True
                if n.split('::')[0] in local_prefixes:
                    return self.decl_mut(i, local_prefixes, depth + 1)
            return False
        if 'Array' in t:
            a = t['Array']
            return self.mutty(a[0] if isinstance(a, list) else a, local_prefixes, depth + 1)
        if 'Slice' in t:
            a = t['Slice']
            return self.mutty(a[0] if isinstance(a, list) else a, local_prefixes, depth + 1)
        return False

    def decl_mut(self, i, local_prefixes, depth):
        if i in self._mut:
            return self._mut[i]
        self._mut[i] = False
        t = self.types.get(i)
        found = False
        if t:
            s = json.dumps(t.get('kind'))
            # fields of a struct / closure / enum of the inspected crates: any field type that holds &mut
            stack = [t.get('kind')]
            while stack and not found:
                v = stack.pop()
                if isinstance(v, dict):
                    if 'ty' in v and self.mutty(v['ty'], local_prefixes, depth + 1):
                        found = True
                        break
                    stack.extend(v.values())
                elif isinstance(v, list):
                    stack.extend(v)
            del s
        self._mut[i] = found
        return found

    CELLS = {'UnsafeCell', 'Cell', 'RefCell', 'RefMut', 'OnceCell', 'LazyCell', 'SyncUnsafeCell', 'Mutex', 'RwLock',
             'OnceLock', 'LazyLock', 'AtomicPtr'}

    def has_mut_input(self, t, depth=0):
        t = self.res(t)
        if not isinstance(t, dict) or depth > 60:
            return False
        if 'Ref' in t:
            return t['Ref'][2] == 'Mut' or self.has_mut_input(t['Ref'][1], depth + 1)
        if 'RawPtr' in t:
            rp = t['RawPtr']
            return (isinstance(rp, list) and len(rp) > 1 and rp[1] == 'Mut') or \
                self.has_mut_input(rp[0] if isinstance(rp, list) else rp, depth + 1)
        if 'Adt' in t:
            return any(self.has_mut_input(x, depth + 1) for x in t['Adt'].get('generics', {}).get('types', []))
        if 'Array' in t or 'Slice' in t:
            a = t.get('Array', t.get('Slice'))
            return self.has_mut_input(a[0] if isinstance(a, list) else a, depth + 1)
        return False

    def shared_only(self, t, idx, shared=False, cell=False, depth=0):
        """every occurrence of type variable `idx` in t sits behind a shared reference, with no interior-mutability
        type between that reference and the occurrence"""
        t = self.res(t)
        if not isinstance(t, dict) or depth > 60:
            return True
        if 'TypeVar' in t:
            v = t['TypeVar']
            k = v.get('Free') if isinstance(v, dict) else None
            if k is None and isinstance(v, dict) and isinstance(v.get('Bound'), list):
                k = v['Bound'][-1]
            return k != idx or (shared and not cell)
        if 'Ref' in t:
            r = t['Ref']
            if r[2] == 'Shared':
                return self.shared_only(r[1], idx, True, False, depth + 1)
            return self.shared_only(r[1], idx, False, cell, depth + 1)
        if 'RawPtr' in t:
            rp = t['RawPtr']
            return self.shared_only(rp[0] if isinstance(rp, list) else rp, idx, False, cell, depth + 1)
        if 'Adt' in t:
            a = t['Adt']
            n = self.adt_name(a.get('id')).split('::')[-1]
            c = cell or n in self.CELLS
            g = a.get('generics', {})
            return all(self.shared_only(x, idx, shared, c, depth + 1) for x in g.get('types', []))
        if 'Array' in t or 'Slice' in t:
            a = t.get('Array', t.get('Slice'))
            return self.shared_only(a[0] if isinstance(a, list) else a, idx, shared, cell, depth + 1)
        # any other type constructor that mentions the variable (fn pointers, dyn, trait types): not shown shared
        return idx not in self.vars_in(t)

    def vars_in(self, t, acc=None, depth=0):
        acc = set() if acc is None else acc
        t = self.res(t)
        if depth > 60:
            return acc
        if isinstance(t, dict):
            if 'TypeVar' in t and isinstance(t['TypeVar'], dict) and isinstance(t['TypeVar'].get('Free'), int):
                acc.add(t['TypeVar']['Free'])
            for v in t.values():
                self.vars_in(v, acc, depth + 1)
        elif isinstance(t, list):
            for v in t:
                self.vars_in(v, acc, depth + 1)
        return acc

    def mech_exempt(self, cal, idxs):
        sig = cal.get('signature', {})
        ins, out = sig.get('inputs', []), sig.get('output')
        if any(self.has_mut_input(t) for t in ins):
            return False
        return all(self.shared_only(t, i) for i in idxs for t in list(ins) + [out])

    def generics_types(self, g, depth=0):
        """every type in a generics object, through trait references"""
        out = []
        if not isinstance(g, dict) or depth > 8:
            return out
        out.extend(g.get('types', []))
        for r in g.get('trait_refs', []):
            r = self.tref(r.get('skip_binder', r) if isinstance(r, dict) and 'skip_binder' in r else r)
            if isinstance(r, dict) and 'trait_decl_ref' in r:
                tdr = r['trait_decl_ref']
                tdr = tdr.get('skip_binder', tdr)
                out.extend(self.generics_types(tdr.get('generics', {}), depth + 1))
        return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('llbc')
    ap.add_argument('prefixes')
    ap.add_argument('--keeps', default=None)
    ap.add_argument('--label', default='')
    a = ap.parse_args()
    g = L(a.llbc)
    pre = tuple(x for x in a.prefixes.split(',') if x)
    keeps = {}   # name -> list of (instantiation or None, status)
    if a.keeps:
        for l in open(a.keeps):
            if not l.strip() or l.startswith('#'):
                continue
            f = l.rstrip('\n').split('\t')
            ent, status = f[0].strip(), (f[1].strip() if len(f) > 1 else 'no status given')
            inst = None
            if ent.endswith('>'):
                depth, k = 0, None
                for j, ch in enumerate(ent):   # the first '<' outside an impl block `{..}` starts the instantiation
                    depth += ch == '{'
                    depth -= ch == '}'
                    if ch == '<' and depth == 0:
                        k = j
                        break
                if k is not None:
                    ent, inst = ent[:k], ent[k + 1:-1]
            keeps.setdefault(ent, []).append((inst, status))
    used = {}
    hits = []
    stats = defaultdict(int)

    def local(name):
        return name.startswith(pre)

    for fid, f in sorted(g.funs.items()):
        fname = g.nm(f['item_meta']['name'])
        if not local(fname) or not f.get('body'):
            continue
        stats['functions inspected'] += 1
        stack = [f['body']]
        calls = []
        while stack:
            v = stack.pop()
            if isinstance(v, dict):
                if 'func' in v and isinstance(v['func'], dict) and 'Regular' in v['func']:
                    calls.append(v['func']['Regular'])
                stack.extend(v.values())
            elif isinstance(v, list):
                stack.extend(v)
        for c in calls:
            stats['calls'] += 1
            kind, gen = c.get('kind', {}), c.get('generics', {})
            if 'Fun' in kind:
                cid = kind['Fun']
                cid = cid.get('Regular', cid) if isinstance(cid, dict) else cid
                cal = g.funs.get(cid)
                if cal is None:
                    hits.append(('?', fname, 'call of a function id %r not in the LLBC' % cid))
                    continue
                cname = g.nm(cal['item_meta']['name'])
                src = cal.get('src')
                meth = cname.split('::')[-1]
                trait, ttypes = None, []
                if isinstance(src, dict) and 'TraitImpl' in src:
                    tr_ = src['TraitImpl']['trait_ref']
                    trait = g.trait_name(tr_['id'])
                    ttypes = tr_.get('generics', {}).get('types', [])
                elif isinstance(src, dict) and 'TraitDefault' in src:
                    trait = g.trait_name(src['TraitDefault']['trait_ref']['id'])
                if trait in ITER_TRAITS and meth not in STEP:
                    tys = list(ttypes) + g.generics_types(gen)
                    if any(g.mutty(t, pre) for t in tys):
                        hits.append(('E1', fname, '%s (%s method %s on a mutable iterator)' % (cname, trait.split('::')[-1], meth)))
                body_here = bool(cal.get('body')) and local(cname)
                fullname = g.full_name(cal['item_meta']['name'])
                if body_here:
                    stats['calls of inspected functions (E2 exempt: body in the LLBC)'] += 1
                else:
                    tys = gen.get('types', [])
                    idxs = [i for i, t in enumerate(tys) if g.mutty(t, pre)]
                    if idxs:
                        inst = ', '.join(g.ty_str(t) for t in tys)
                        keep = None
                        for kinst, status in keeps.get(fullname, []):
                            if kinst is None or kinst == inst:
                                keep = status
                                break
                        if keep is not None:
                            hits.append(('KEEP', fname, '%s<%s>' % (fullname, inst), keep))
                            used[(fullname, keep)] = used.get((fullname, keep), 0) + 1
                        elif g.mech_exempt(cal, idxs):
                            hits.append(('EXEMPT-SHARED', fname, '%s<%s>' % (fullname, inst)))
                            stats['E2 calls exempt by the shared-only rule'] += 1
                        else:
                            hits.append(('E2', fname, '%s<%s> instantiated with a type that holds a mutable borrow' % (fullname, inst)))
            elif 'Trait' in kind:
                r, idx = kind['Trait'][0], kind['Trait'][1]
                r = g.tref(r)
                if not isinstance(r, dict) or 'trait_decl_ref' not in r:
                    hits.append(('?', fname, 'trait call with an unresolved trait reference'))
                    continue
                tdr = r['trait_decl_ref']
                tdr = tdr.get('skip_binder', tdr)
                trait = g.trait_name(tdr['id'])
                meth = g.method_name(tdr['id'], idx) if isinstance(idx, int) else str(idx)
                if trait in ITER_TRAITS:
                    tys = tdr.get('generics', {}).get('types', [])
                    item = tys[1:] if len(tys) > 1 else []
                    selfm = tys[:1]
                    if meth in STEP:
                        if any(g.mutty(t, pre) for t in item):
                            hits.append(('E3', fname, '%s::%s through a trait clause on an iterator whose Item holds a mutable borrow' % (trait.split('::')[-1], meth)))
                    elif any(g.mutty(t, pre) for t in item + selfm + g.generics_types(gen)):
                        hits.append(('E1', fname, '%s::%s through a trait clause on a mutable iterator' % (trait.split('::')[-1], meth)))
            else:
                stats['calls of another kind (not inspected)'] += 1
    print('rule\tfunction\tdetail\tstatus')
    seen = set()
    n = 0
    for h in hits:
        if h in seen:
            continue
        seen.add(h)
        n += h[0] not in ('?', 'KEEP', 'EXEMPT-SHARED')
        print('\t'.join(h))
    for k in sorted(stats):
        print('# %s: %d' % (k, stats[k]))
    print('# charon %s; LLBC %s; prefixes %s; keeps %d' % (g.version, a.llbc, ','.join(pre), len(keeps)))
    for (k, st), c in sorted(used.items()):
        print('# keep used: %s (%d calls); status: %s' % (k, c, st))
    bad = n + sum(1 for h in seen if h[0] == '?')
    prov = [k for (k, st) in used if 'pending' in st.lower()]
    verdict = 'pass' if bad == 0 else 'FAIL'
    if prov:
        verdict += ' (provisional: %d keeps entries pending Y2 used: %s)' % (len(set(prov)), ', '.join(sorted(set(prov))))
    print('gate (ix-E) %s: %s (%d hits)' % (a.label or a.llbc, verdict, bad))
    return 0


if __name__ == '__main__':
    sys.exit(main())
