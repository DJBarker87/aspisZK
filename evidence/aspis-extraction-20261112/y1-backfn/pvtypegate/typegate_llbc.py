#!/usr/bin/env python3
"""pv-aspis-rev2b-20261112, section H: type-based gate on one LLBC of Charon 454586e9 (prints 0.1.315), for the
write shapes the translator pair Charon 454586e9 + Aeneas 0d21a9ec loses without an error (REVIEW.md section G).

usage:  python3 typegate_llbc.py FILE.llbc [--exceptions LIST.txt] [--entries ROOTS.txt] [--json OUT.json]
                                           [--prefix P]... [--skip-rule R]... [--any-version]
exit:   0 no hit, 1 at least one hit, 2 the file has a structure this script does not understand (nothing is skipped:
        the first unknown variant, field or hash-cons reference stops the run with the JSON fragment on stderr).

The file is read with a strict reader written from the AST of the Charon source the binary was built from
(charon/src/ast: TyKind, TraitRefKind, ConstantExprKind, StatementKind, Rvalue, Operand, Place, FnPtr, ...). Types,
trait references and constants are hash-consed per kind in this format ({"Value": [id, v]} / {"Deduplicated": id});
they are resolved per kind, and two different values under one (kind, id) stop the run.

What is inspected: every function declaration with a structured body. For it: the signature, the trait clauses,
every local, every place, every constant, every call (callee, its generic arguments and trait references), every
drop, every cast and aggregate. All types reached through generic arguments and trait references are included.

Rules (a HIT line each; rule 3 hits inside a function named in --exceptions become EXCEPTED lines and do not count):
 1   an iterator ADAPTOR type (any type of `core::iter::adapters`: Rev, Enumerate, Zip, Take, StepBy, TakeWhile,
     Skip, Chain, Map, Filter, Peekable, ...; widened from Rev alone on 14 November because in the translator
     library `next` and `next_back` of an adaptor pass no write back) anywhere in a type of the function (local,
     argument, return, field of a struct the function uses, generic argument of a call, trait reference), where a
     type argument I of the adaptor is or contains a mutable iterator: a `&mut` reference, an ADT whose last name segment contains "Mut" (IterMut, ChunksMut, ...), a
     struct or closure with such a field, or a type parameter whose Iterator-family clause on the function has an
     item type containing `&mut`. A type parameter bound by Copy (directly or through a supertrait) is shared. Also: an Iterator-family trait reference whose Self type contains an adaptor and
     whose item type contains `&mut`. A plain `IterMut`, `ChunksMut`, ... without an adaptor does not fire.
 1c  the same with I not proven shared: I is or contains a type parameter, an associated type, a dyn type, a raw
     mutable pointer, a cell, or an ADT that is neither on the shared list below nor a struct with visible fields.
     (Conservative form: an adaptor is allowed only over the listed shared iterators and adaptors of them.)
 1f  a type declaration with a field of such a type (reported once per declaration, as `type NAME`).
 2   a call (or a function reference) of a `core::cell` method outside the read-only list below, found by the
     type the method belongs to (inherent impl Self type, or the Self type of the trait reference at the call),
     with the callee name as a second net; a `core::cell::RefMut` in a type of the function; any
     `std::thread::LocalKey` method, any callee in std::thread::local / std::sys::thread_local, a LocalKey in a
     type of the function, or a thread-local static used as a place.
 2b  a value whose type contains a cell (Cell, RefCell, UnsafeCell, OnceCell, LazyCell, LocalKey; through struct
     fields too) passed to a function whose body is not in the file.
 3   a write through a raw pointer: an assignment, call destination or drop whose place dereferences a raw
     pointer; a mutable borrow of such a place; `&raw mut`; a raw-pointer aggregate or a cast or transmute that
     produces `*mut T` or (transmute) `&mut T`; a call of a listed writer (ptr::write, write_volatile, write_bytes,
     copy, copy_nonoverlapping, swap, replace, drop_in_place, the pointer and NonNull methods of these names, the
     volatile and copy intrinsics); and a `*mut T` or NonNull passed to any function whose body is not in the file
     and which is not on the read-only pointer list.
 2c  a value whose type contains a cell passed to a function in the file that has a rule 2 hit, directly or
     through further such calls (the hit of the write itself is on the callee).
 4   NOT one of the three agreed rules; added because the planted shape x_fwd_generic (a forward walk, no Rev) loses
     its write without an error: (a) a function with an Iterator-family clause on a type parameter whose item type
     carries `&mut`; (b) a call or reference of a function whose body is in the file with a type argument that
     carries a mutable borrow (the classification "mutable" of rule 1); (c) a mutable iterator (IterMut, ChunksMut,
     ... or an adaptor over one) passed BY VALUE to a function whose body is not in the file and whose result is
     not an adaptor around it (`for_each`, `rfold`, `last`, `fold`, ...; not `into_iter`): the walk and its writes
     happen inside a function the translator only has an axiom for. --skip-rule 4 leaves rule 4 out.
 E   a function or type with an error recorded by Charon (body `Error`, `has_errors`, a type `Error`).
NOT_INSPECTED lines: every function declaration without a structured body (opaque, foreign, intrinsic, missing),
with its name; its body is invisible to this gate. They do not change the exit status.
With --entries (the roots file of the client run; `?` and `crate::` prefixes accepted) each line carries the roots
that reach the function. Edges: function references (calls, constants, drop glue), every method of a named trait
impl, closure bodies of closure types the function mentions, initialisers of globals it names, and `Drop::drop` of
every ADT inside a dropped place type. Calls through a trait clause of a generic parameter are not resolved.
--prefix restricts NOT_INSPECTED lines printed on stdout to names with that prefix (all are in --json)."""
import sys, json, re, argparse

sys.setrecursionlimit(20000)
EXPECTED_VERSION = '0.1.315'


class Unknown(Exception):
    pass


def bad(what, x):
    raise Unknown('%s: %s' % (what, json.dumps(x)[:400]))


def one(x, what):
    if isinstance(x, dict) and len(x) == 1:
        return next(iter(x.items()))
    bad('expected a one-variant object for ' + what, x)


def fields(x, what, req, opt=()):
    if not isinstance(x, dict):
        bad('expected an object for ' + what, x)
    ks = set(x)
    if not (set(req) <= ks and ks <= set(req) | set(opt)):
        bad('unexpected fields for %s (missing %s, extra %s)' % (what, sorted(set(req) - ks), sorted(ks - set(req) - set(opt))), sorted(ks))
    return x


class O:
    """one parsed node: t = 'ty' | 'ga' | 'tr' | 'const' | 'fp' | 'gref'; k = variant; a, b, c = data; kids = child nodes"""
    __slots__ = ('t', 'k', 'a', 'b', 'c', 'kids', '_r', '_s')

    def __init__(self, t, k, a=None, b=None, c=None, kids=()):
        self.t, self.k, self.a, self.b, self.c, self.kids = t, k, a, b, c, [x for x in kids if x is not None]
        self._r = None
        self._s = None


def reach(o):
    """all nodes below o (o included), through generic arguments, trait references and constants; not through fields"""
    if o._r is None:
        seen = {id(o): o}
        stack = [o]
        while stack:
            x = stack.pop()
            if x._r is not None and x is not o:
                for y in x._r:
                    seen.setdefault(id(y), y)
                continue
            for y in x.kids:
                if id(y) not in seen:
                    seen[id(y)] = y
                    stack.append(y)
        o._r = tuple(seen.values())
    return o._r


TYK = {'Scalar', 'Array', 'Slice', 'Adt', 'Ref', 'RawPtr', 'FnDef', 'FnPtr', 'DynTrait', 'Pattern', 'TypeVar', 'TraitType', 'PtrMetadata', 'Error'}
GENERIC_PARAM_FIELDS = ('regions', 'types', 'const_generics', 'trait_clauses', 'outlives', 'trait_type_constraints')
META_FIELDS = ('name', 'span', 'source_text', 'attr_info', 'is_local', 'started_from', 'is_extern', 'opacity', 'lang_item', 'diagnostic_item', 'has_errors')


class Reader:
    def __init__(self, path, any_version=False):
        d = json.load(open(path))
        fields(d, 'file', ('charon_version', 'translated'), ('has_errors',))
        self.version = d['charon_version']
        if self.version != EXPECTED_VERSION and not any_version:
            bad('charon_version is not %s (pass --any-version to try)' % EXPECTED_VERSION, self.version)
        self.file_has_errors = d.get('has_errors')
        tr = d['translated']
        fields(tr, 'translated', ('crate_name', 'files', 'type_decls', 'fun_decls', 'global_decls', 'trait_decls', 'trait_impls'),
               ('options', 'target_information', 'runtime_checks', 'item_names', 'assoc_item_names', 'short_names', 'ordered_decls'))
        self.tr = tr
        self.crate = tr['crate_name']
        self.raw = {'ty': {}, 'tr': {}, 'const': {}, 'span': {}, 'other': {}}
        self._prepass(d)
        self.parsed = {'ty': {}, 'tr': {}, 'const': {}}
        self.files = {}
        for f in tr['files']:
            if f is None:
                continue
            k, v = one(f['name'], 'file name')
            self.files[f['id']] = v if isinstance(v, str) else json.dumps(v)
        self.sink = None      # the per-function collector, set while a declaration is read
        self.line = None
        idx = lambda xs: {x['def_id']: x for x in xs if x is not None}
        self.fun = idx(tr['fun_decls']); self.tdecl = idx(tr['type_decls']); self.glob = idx(tr['global_decls'])
        self.trdecl = idx(tr['trait_decls']); self.impl = idx(tr['trait_impls'])
        self.item_names = {}
        for e in tr.get('item_names') or []:
            fields(e, 'item_names entry', ('key', 'value'))
            k, v = one(e['key'], 'item id')
            self.item_names[(k, v)] = self.name(e['value'])
        self.assoc = tr.get('assoc_item_names') or []
        self.fname = {i: self.name(f['item_meta']['name']) for i, f in self.fun.items()}
        self.tname = {i: self.name(t['item_meta']['name']) for i, t in self.tdecl.items()}
        self.gname = {i: self.name(t['item_meta']['name']) for i, t in self.glob.items()}
        self.trname = {i: self.name(t['item_meta']['name']) for i, t in self.trdecl.items()}

    # ---- hash-consed values -------------------------------------------------------------------------------------
    def _prepass(self, d):
        stack = [d]
        raw = self.raw
        while stack:
            x = stack.pop()
            if isinstance(x, dict):
                for k, v in x.items():
                    if k == 'Value' and isinstance(v, list) and len(v) == 2 and isinstance(v[0], int) and not isinstance(v[0], bool):
                        p = v[1]
                        if isinstance(p, dict) and set(p) == {'data', 'generated_from_span'}: kind = 'span'
                        elif isinstance(p, dict) and set(p) == {'kind', 'trait_decl_ref'}: kind = 'tr'
                        elif isinstance(p, list) and len(p) == 2: kind = 'const'
                        elif p == 'Never' or (isinstance(p, dict) and len(p) == 1 and next(iter(p)) in TYK): kind = 'ty'
                        else: kind = 'other'
                        old = raw[kind].get(v[0])
                        # 'other' holds the two layout kinds (SizeExpr, InhabitedPredicate), which this gate never resolves
                        if kind != 'other' and old is not None and old is not p and old != p:
                            bad('two different hash-consed values under one id (%s %d)' % (kind, v[0]), [old, p])
                        raw[kind][v[0]] = p
                    stack.append(v)
            elif isinstance(x, list):
                stack.extend(x)

    def _hc(self, kind, x, parse):
        k, v = one(x, kind + ' (hash-consed)')
        if k == 'Value':
            if not (isinstance(v, list) and len(v) == 2 and isinstance(v[0], int)):
                bad('hash-consed value', x)
            i = v[0]
        elif k == 'Deduplicated':
            if not isinstance(v, int):
                bad('hash-cons reference', x)
            i = v
            if i not in self.raw[kind]:
                bad('reference to a %s that is defined nowhere in the file' % kind, x)
        else:
            bad('expected Value or Deduplicated for a ' + kind, x)
        got = self.parsed[kind].get(i)
        if got is None:
            got = parse(self.raw[kind][i])
            self.parsed[kind][i] = got
        return got

    # ---- names and spans ----------------------------------------------------------------------------------------
    def name(self, n):
        out = []
        if not isinstance(n, list):
            bad('name', n)
        for e in n:
            k, v = one(e, 'path element')
            if k == 'Ident':
                out.append(v[0] if not v[1] else '%s#%d' % (v[0], v[1]))
            elif k == 'Impl':
                out.append('{impl}')
            elif k == 'Builtin':
                b = v[0] if isinstance(v[0], str) else next(iter(v[0]))
                out.append('{%s}' % b.lower() if not v[1] else '{%s#%d}' % (b.lower(), v[1]))
            elif k in ('Instantiated', 'Target'):
                pass
            else:
                bad('path element', e)
        return '::'.join(out)

    def span(self, s):
        if s is None:
            return ('?', None)
        k, v = one(s, 'span')
        if k == 'Untagged': p = v
        elif k == 'Value': p = v[1]
        elif k == 'Deduplicated':
            if v not in self.raw['span']:
                bad('reference to a span that is defined nowhere', s)
            p = self.raw['span'][v]
        else:
            bad('span', s)
        fields(p, 'span', ('data', 'generated_from_span'))
        dd = fields(p['data'], 'span data', ('file_id', 'beg', 'end'))
        return (self.files.get(dd['file_id'], '?'), dd['beg']['line'])

    # ---- type level ---------------------------------------------------------------------------------------------
    def ty(self, x):
        return self._hc('ty', x, self._tykind)

    def _tykind(self, p):
        if p == 'Never':
            return O('ty', 'never')
        k, v = one(p, 'TyKind')
        if k == 'Scalar':
            if isinstance(v, str): s = v.lower()
            else:
                kk, vv = one(v, 'ScalarTy')
                if kk == 'Integer': s = one(vv, 'IntegerTy')[1].lower()
                elif kk == 'Float': s = str(vv).lower()
                else: bad('ScalarTy', v)
            return O('ty', 'scalar', s)
        if k == 'Array':
            if len(v) != 3: bad('TyKind::Array', v)
            return O('ty', 'array', kids=[self.ty(v[0]), self.const(v[1]), self.opt_tr(v[2])])
        if k == 'Slice':
            if len(v) != 2: bad('TyKind::Slice', v)
            return O('ty', 'slice', kids=[self.ty(v[0]), self.opt_tr(v[1])])
        if k == 'Adt':
            return self.tdref(v)
        if k == 'Ref':
            if len(v) != 3 or v[2] not in ('Mut', 'Shared'): bad('TyKind::Ref', v)
            self.region(v[0])
            return O('ty', 'ref', None, v[2], kids=[self.ty(v[1])])
        if k == 'RawPtr':
            if len(v) != 2 or v[1] not in ('Mut', 'Shared'): bad('TyKind::RawPtr', v)
            return O('ty', 'raw', None, v[1], kids=[self.ty(v[0])])
        if k == 'FnDef':
            fields(v, 'RegionBinder<FnPtr>', ('regions', 'outlives', 'skip_binder'))
            return O('ty', 'fndef', kids=[self.fnptr(v['skip_binder'])])
        if k == 'FnPtr':
            fields(v, 'RegionBinder<FunSig>', ('regions', 'outlives', 'skip_binder'))
            ins, out = self.sig(v['skip_binder'])
            return O('ty', 'fnptr', kids=ins + [out])
        if k == 'DynTrait':
            fields(v, 'DynPredicate', ('binder',))
            b = fields(v['binder'], 'Binder<Ty>', ('params', 'skip_binder', 'kind'))
            return O('ty', 'dyn', kids=self.gparams(b['params']) + [self.ty(b['skip_binder'])])
        if k == 'Pattern':
            return O('ty', 'pattern', kids=[self.ty(v[0])])
        if k == 'TypeVar':
            return O('ty', 'var', self.dbvar(v))
        if k == 'TraitType':
            if len(v) != 3: bad('TyKind::TraitType', v)
            return O('ty', 'traittype', None, v[1], kids=[self.tr_(v[0]), self.gargs(v[2])])
        if k == 'PtrMetadata':
            return O('ty', 'ptrmeta', kids=[self.ty(v)])
        if k == 'Error':
            return O('ty', 'error', str(v))
        bad('TyKind', p)

    def tdref(self, v):
        fields(v, 'TypeDeclRef', ('id', 'generics', 'builtin'))
        if v['builtin'] not in (None, 'Tuple', 'Box', 'Str'): bad('BuiltinAdt', v['builtin'])
        g = self.gargs(v['generics'])
        return O('ty', 'adt', v['id'], v['builtin'], g, kids=[g])

    def dbvar(self, v):
        k, w = one(v, 'DeBruijnVar')
        if k == 'Free' and isinstance(w, int): return ('Free', w)
        if k == 'Bound' and isinstance(w, list) and len(w) == 2:
            return ('Bound', w[0] if isinstance(w[0], int) else w[0].get('index'), w[1])
        bad('DeBruijnVar', v)

    def region(self, r):
        if r in ('Erased', 'Static'): return None
        k, v = one(r, 'Region')
        if k == 'Var': self.dbvar(v); return None
        if k == 'Body' and isinstance(v, int): return None
        if k == 'Lub': return self.ty(v)
        bad('Region', r)

    def region_args(self, x):
        fields(x, 'RegionArgs', ('regions',))
        for r in x['regions']: self.region(r)

    def gargs(self, g):
        fields(g, 'GenericArgs', ('regions', 'types', 'const_generics', 'trait_refs'))
        for r in g['regions']: self.region(r)
        types = [self.ty(t) for t in g['types']]
        consts = [self.const(c) for c in g['const_generics']]
        trs = [self.polytr(t) for t in g['trait_refs']]
        return O('ga', 'ga', types, kids=types + consts + trs)

    def polytr(self, x):
        fields(x, 'PolyTraitRef', ('regions', 'outlives', 'skip_binder'))
        return self.tr_(x['skip_binder'])

    def opt_tr(self, x):
        return None if x is None else self.tr_(x)

    def tr_(self, x):
        return self._hc('tr', x, self._trcontents)

    def trdeclref(self, v):
        fields(v, 'TraitDeclRef', ('id', 'generics'))
        return v['id'], self.gargs(v['generics'])

    def _trcontents(self, p):
        fields(p, 'TraitRefContents', ('kind', 'trait_decl_ref'))
        did, dg = self.trdeclref(p['trait_decl_ref'])
        kind = p['kind']
        if kind in ('SelfId', 'Dyn'):
            return O('tr', kind, None, did, dg, kids=[dg])
        k, v = one(kind, 'TraitRefKind')
        if k == 'TraitImpl':
            fields(v, 'TraitImplRef', ('id', 'generics'))
            g = self.gargs(v['generics'])
            return O('tr', k, v['id'], did, dg, kids=[g, dg])
        if k == 'Clause':
            if len(v) != 2: bad('TraitRefKind::Clause', v)
            self.region_args(v[1])
            return O('tr', k, self.dbvar(v[0]), did, dg, kids=[dg])
        if k == 'ParentClause':
            if len(v) != 3: bad('TraitRefKind::ParentClause', v)
            self.region_args(v[2])
            return O('tr', k, None, did, dg, kids=[self.tr_(v[0]), dg])
        if k == 'ItemClause':
            fields(v, 'ItemClause', ('trait_ref', 'type_id', 'generics', 'clause_id', 'clause_args'))
            self.region_args(v['clause_args'])
            return O('tr', k, None, did, dg, kids=[self.tr_(v['trait_ref']), self.gargs(v['generics']), dg])
        if k == 'BuiltinOrAuto':
            fields(v, 'BuiltinOrAuto', ('builtin_data', 'parent_trait_refs', 'types', 'vtable'))
            kids = [self.polytr(t) for t in v['parent_trait_refs']]
            for e in v['types']:
                if e is None: continue
                a = e[1] if isinstance(e, list) else e
                fields(a, 'TraitAssocTyImpl', ('value', 'implied_trait_refs'))
                kids.append(self.ty(a['value'])); kids += [self.polytr(t) for t in a['implied_trait_refs']]
            if v['vtable'] is not None: kids.append(self.gref(v['vtable']))
            return O('tr', k, v['builtin_data'], did, dg, kids=kids + [dg])
        if k == 'Unknown':
            return O('tr', k, str(v), did, dg, kids=[dg])
        bad('TraitRefKind', kind)

    def gref(self, v):
        fields(v, 'GlobalDeclRef', ('id', 'generics'))
        return O('gref', 'gref', v['id'], kids=[self.gargs(v['generics'])])

    def fnptr(self, v):
        fields(v, 'FnPtr', ('kind', 'generics'))
        g = self.gargs(v['generics'])
        k, w = one(v['kind'], 'FnPtrKind')
        if k == 'Fun':
            if not isinstance(w, int): bad('FnPtrKind::Fun', w)
            return O('fp', 'fun', w, None, g, kids=[g])
        if k == 'Trait':
            if len(w) != 2: bad('FnPtrKind::Trait', w)
            t = self.tr_(w[0])
            return O('fp', 'trait', w[1], t, g, kids=[t, g])
        bad('FnPtrKind', v['kind'])

    def fundeclref(self, v):
        fields(v, 'FunDeclRef', ('id', 'generics'))
        g = self.gargs(v['generics'])
        return O('fp', 'fun', v['id'], None, g, kids=[g])

    def sig(self, s):
        fields(s, 'FunSig', ('is_unsafe', 'abi', 'is_variadic', 'inputs', 'output'))
        return [self.ty(t) for t in s['inputs']], self.ty(s['output'])

    def gparams(self, g):
        """GenericParams: returns the nodes it mentions; clauses as 'tr' nodes of kind 'ClauseDecl'"""
        fields(g, 'GenericParams', GENERIC_PARAM_FIELDS)
        out = []
        for c in g['const_generics']:
            fields(c, 'ConstGenericParam', ('index', 'name', 'ty')); out.append(self.ty(c['ty']))
        for c in g['trait_clauses']:
            fields(c, 'TraitParam', ('clause_id', 'span', 'origin', 'trait_'))
            b = fields(c['trait_'], 'PolyTraitDeclRef', ('regions', 'outlives', 'skip_binder'))
            did, dg = self.trdeclref(b['skip_binder'])
            out.append(O('tr', 'ClauseDecl', c['clause_id'], did, dg, kids=[dg]))
        for o in g['outlives']:
            b = fields(o, 'PolyOutlivesPred', ('regions', 'outlives', 'skip_binder'))
            for r in b['skip_binder']:
                t = self.region(r)
                if t is not None: out.append(t)
        for c in g['trait_type_constraints']:
            b = fields(c, 'RegionBinder<TraitTypeConstraint>', ('regions', 'outlives', 'skip_binder'))
            t = fields(b['skip_binder'], 'TraitTypeConstraint', ('trait_ref', 'type_id', 'ty'))
            out += [self.tr_(t['trait_ref']), self.ty(t['ty'])]
        return out

    # ---- constants ----------------------------------------------------------------------------------------------
    def const(self, x):
        return self._hc('const', x, self._const)

    def _const(self, p):
        if not (isinstance(p, list) and len(p) == 2): bad('ConstantExpr', p)
        ty = self.ty(p[1])
        kind = p[0]
        kids = [ty]
        label = kind if isinstance(kind, str) else next(iter(kind))
        if isinstance(kind, str):
            bad('ConstantExprKind', kind)
        k, v = one(kind, 'ConstantExprKind')
        if k in ('Bool', 'Integer', 'Char', 'Float', 'Str', 'ByteStr', 'PtrNoProvenance', 'ExternSymbol', 'Opaque'):
            pass
        elif k == 'Var':
            self.dbvar(v)
        elif k == 'Adt':
            kids += [self.const(c) for c in v[1]]
        elif k == 'Array':
            kids += [self.const(c) for c in v]
        elif k == 'Ref':
            kids += self.gplace(v[0]) + self.opt_unsizing(v[1])
        elif k == 'Ptr':
            kids += self.gplace(v[1]) + self.opt_unsizing(v[2])
        elif k in ('FnDef', 'FnPtr'):
            kids.append(self.fnptr(v))
        elif k == 'Cast':
            kids.append(self.const(v[0])); kids += self.castkind(v[1])[1]
        elif k in ('TypeId', 'SizeOf', 'AlignOf'):
            kids.append(self.ty(v))
        elif k == 'RawMemory':
            for b in v:
                if b == 'Uninit': continue
                kk, vv = one(b, 'Byte')
                if kk == 'Value': continue
                if kk == 'Provenance': kids += self.gprov(vv[0])
                else: bad('Byte', b)
        elif k == 'Global':
            kids.append(self.gref(v))
        elif k == 'Call':
            kids.append(self.fnptr(v[0])); kids += [self.const(c) for c in v[1]]
        elif k == 'TraitConst':
            kids.append(self.tr_(v[0]))
        elif k == 'VTableRef':
            kids.append(self.polytr(v))
        elif k == 'Discriminant':
            kids.append(self.tdref(v[0]))
        elif k == 'Repeat':
            fields(v, 'ConstantExprKind::Repeat', ('value', 'count', 'value_is_sized'))
            kids += [self.const(v['value']), self.const(v['count']), self.opt_tr(v['value_is_sized'])]
        elif k == 'OffsetOf':
            kids.append(self.tdref(v[0]))
        else:
            bad('ConstantExprKind', kind)
        return O('const', label, kids=kids)

    def gprov(self, x):
        k, v = one(x, 'GlobalProvenance')
        if k == 'Global': return [self.gref(v)]
        if k == 'Function': return [self.fnptr(v[0]), self.ty(v[1])]
        if k == 'TypeId': return [self.ty(v)]
        bad('GlobalProvenance', x)

    def gplace(self, x):
        fields(x, 'GlobalPlace', ('kind', 'ty'))
        out = [self.ty(x['ty'])]
        k, v = one(x['kind'], 'GlobalPlaceKind')
        if k == 'Global': out += self.gprov(v)
        elif k == 'Value': out.append(self.const(v))
        elif k == 'Projection':
            out += self.gplace(v[0])
            e = v[1]
            kk, vv = one(e, 'ConstProjectionElem')
            if kk in ('Field', 'Index', 'Subslice'): pass
            elif kk == 'Offset':
                fields(vv, 'ConstProjectionElem::Offset', ('count', 'ty', 'in_bounds', 'pointee_is_sized'))
                if vv['ty'] is not None: out.append(self.ty(vv['ty']))
                out.append(self.opt_tr(vv['pointee_is_sized']))
            else: bad('ConstProjectionElem', e)
        else: bad('GlobalPlaceKind', x['kind'])
        return out

    def opt_unsizing(self, x):
        if x is None or x == 'Unknown': return []
        k, v = one(x, 'UnsizingMetadata')
        if k == 'Length': return [self.const(v)]
        if k == 'VTable': return [self.polytr(v[0]), self.const(v[1])]
        if k == 'VTableUpcast': return []
        bad('UnsizingMetadata', x)

    def castkind(self, c):
        """returns (label, nodes, target type or None)"""
        if c in ('FnDefToFnPtr', 'FnPtrToUnsafe'): return (c, [], None)
        k, v = one(c, 'CastKind')
        if k in ('Scalar', 'PtrExposeProvenance'): return (k, [], None)
        if k in ('RawPtr', 'PtrWithExposedProvenance', 'Subtype', 'Transmute'):
            t = self.ty(v); return (k, [t], t)
        if k == 'Unsize':
            t = self.ty(v[0]); return (k, [t] + self.opt_unsizing(v[1]), t)
        if k == 'Concretize':
            t = self.ty(v[0]); return (k, [t], t)
        bad('CastKind', c)


# ---- the per-function reader of bodies ------------------------------------------------------------------------------
class Fn:
    def __init__(self, R, i, decl):
        self.R, self.id, self.decl = R, i, decl
        self.name = R.fname[i]
        self.file, self.line = R.span(decl['item_meta']['span'])
        self.roots = {}       # id(node) -> (node, where, line)
        self.calls = []       # (fnptr node, role, line, [argument type nodes])
        self.dest = {}        # index in calls -> type node of the call destination
        self.raw = []         # (what, line, type shown)
        self.drops = []       # type nodes of dropped places
        self.globals = set()
        self.cur = None

    def add(self, o, where):
        if o is not None and id(o) not in self.roots:
            self.roots[id(o)] = (o, where, self.cur)
        return o

    def read(self):
        R, d = self.R, self.decl
        fields(d, 'FunDecl', ('def_id', 'item_meta', 'generics', 'signature', 'src', 'body'))
        fields(d['item_meta'], 'ItemMeta', META_FIELDS)
        self.cur = self.line
        self.clauses = []
        for o in R.gparams(d['generics']):
            self.add(o, 'generic parameters')
            if o.t == 'tr': self.clauses.append(o)
        ins, out = R.sig(d['signature'])
        for n, t in enumerate(ins): self.add(t, 'argument %d' % n)
        self.add(out, 'return type')
        src = d['src']
        self.self_ty = None; self.src_impl = None; self.src_trait = None
        if isinstance(src, str):
            if src not in ('Normal', 'AdtConstructor', 'VTableShim'): bad('FunSource', src)
        else:
            k, v = one(src, 'FunSource')
            if k == 'InherentImpl':
                fields(v, 'InherentImpl', ('self_ty',)); self.self_ty = R.ty(v['self_ty'])
            elif k == 'TraitDefault':
                fields(v, 'TraitDefault', ('trait_ref', 'item_id')); self.src_trait = R.trdeclref(v['trait_ref'])[0]
            elif k == 'TraitImpl':
                fields(v, 'TraitImpl', ('impl_ref', 'trait_ref', 'item_id', 'reuses_default'))
                self.src_impl = v['impl_ref']['id']; self.src_trait = R.trdeclref(v['trait_ref'])[0]
            elif k == 'GlobalInitializer':
                R.gref(v)
            elif k == 'TargetDependent':
                pass
            else: bad('FunSource', src)
        b = d['body']
        self.body_kind = b if isinstance(b, str) else next(iter(b))
        if self.body_kind == 'Structured':
            sb = fields(b['Structured'], 'ExprBody', ('span', 'bound_body_regions', 'locals', 'body', 'comments'))
            lo = fields(sb['locals'], 'Locals', ('arg_count', 'locals'))
            for l in lo['locals']:
                fields(l, 'Local', ('index', 'name', 'span', 'ty', 'mutable', 'borrowck_constraints', 'drop_flag_for'))
                self.cur = R.span(l['span'])[1]
                self.add(R.ty(l['ty']), 'local %d%s' % (l['index'], ' (%s)' % l['name'] if l['name'] else ''))
                for c in l['borrowck_constraints']: self.ptc(c)
                if l['drop_flag_for'] is not None: self.place(l['drop_flag_for'])
            self.block(sb['body'])
        elif self.body_kind == 'Unstructured':
            bad('unstructured (ULLBC) body: this gate reads structured bodies only', self.name)
        elif self.body_kind in ('Opaque', 'Missing', 'Intrinsic', 'Extern', 'TargetDispatch', 'Error'):
            pass
        else:
            bad('Body', self.body_kind)
        return self

    def ptc(self, c):
        fields(c, 'PlaceTypeConstraint', ('place', 'ty', 'variance'))
        self.place(c['place']); self.add(self.R.ty(c['ty']), 'borrow-check type constraint')

    def block(self, b):
        fields(b, 'Block', ('span', 'id', 'statements'))
        for s in b['statements']: self.stmt(s)

    def place(self, p, write=None):
        """returns the type node; write = a label when the place is written, mutably borrowed or dropped"""
        R = self.R
        fields(p, 'Place', ('kind', 'ty'))
        t = self.add(R.ty(p['ty']), 'place')
        k, v = one(p['kind'], 'PlaceKind')
        if k == 'Local':
            pass
        elif k == 'Global':
            g = R.gref(v); self.add(g, 'global'); self.globals.add(g.a)
        elif k == 'Projection':
            if len(v) != 2: bad('PlaceKind::Projection', v)
            bt = self.place(v[0], write)
            e = v[1]
            if e == 'Deref':
                if bt.k == 'raw' and write:
                    self.raw.append((write + ' through a raw pointer dereference', self.cur, bt))
            elif e == 'PtrMetadata':
                pass
            else:
                kk, vv = one(e, 'ProjectionElem')
                if kk == 'Field': pass
                elif kk == 'Index':
                    fields(vv, 'Index', ('offset', 'from_end')); self.operand(vv['offset'])
                elif kk == 'Subslice':
                    fields(vv, 'Subslice', ('from', 'to', 'from_end')); self.operand(vv['from']); self.operand(vv['to'])
                elif kk == 'Offset':
                    fields(vv, 'Offset', ('bytes', 'in_bounds', 'ty', 'ty_is_sized'))
                    self.operand(vv['bytes']); self.add(R.ty(vv['ty']), 'place offset'); self.add(R.opt_tr(vv['ty_is_sized']), 'place offset')
                    if write: self.raw.append((write + ' through a pointer offset projection', self.cur, bt))
                else: bad('ProjectionElem', e)
        else:
            bad('PlaceKind', p['kind'])
        return t

    def operand(self, o):
        R = self.R
        k, v = one(o, 'Operand')
        if k == 'Copy':
            if len(v) != 2: bad('Operand::Copy', v)
            self.add(R.tr_(v[1]), 'copy'); return self.place(v[0])
        if k in ('Read', 'Move'):
            return self.place(v)
        if k == 'Const':
            c = self.add(R.const(v), 'constant')
            for x in reach(c):
                if x.t == 'fp': self.calls.append((x, 'reference in a constant', self.cur, []))
            return c.kids[0]
        bad('Operand', o)

    def rvalue(self, r):
        R = self.R
        k, v = one(r, 'Rvalue')
        if k == 'Use':
            if len(v) != 2 or v[1] not in ('Yes', 'No'): bad('Rvalue::Use', v)
            self.operand(v[0])
        elif k == 'Ref':
            fields(v, 'Rvalue::Ref', ('place', 'kind', 'ptr_metadata'))
            if v['kind'] not in ('Shared', 'Mut', 'TwoPhaseMut', 'Shallow', 'UniqueImmutable'): bad('BorrowKind', v['kind'])
            self.place(v['place'], 'mutable borrow' if v['kind'] in ('Mut', 'TwoPhaseMut', 'UniqueImmutable') else None)
            self.operand(v['ptr_metadata'])
        elif k == 'RawPtr':
            fields(v, 'Rvalue::RawPtr', ('place', 'kind', 'ptr_metadata'))
            if v['kind'] not in ('Mut', 'Shared'): bad('RefKind', v['kind'])
            t = self.place(v['place'], '&raw mut' if v['kind'] == 'Mut' else None)
            self.operand(v['ptr_metadata'])
            if v['kind'] == 'Mut': self.raw.append(('&raw mut (a raw mutable pointer is taken)', self.cur, t))
        elif k == 'BinaryOp':
            if len(v) != 3: bad('Rvalue::BinaryOp', v)
            self.operand(v[1]); self.operand(v[2])
        elif k == 'UnaryOp':
            if len(v) != 2: bad('Rvalue::UnaryOp', v)
            src = self.operand(v[1])
            u = v[0]
            if u == 'Not': pass
            else:
                kk, vv = one(u, 'UnOp')
                if kk == 'Neg': pass
                elif kk == 'Cast':
                    label, nodes, target = R.castkind(vv)
                    for n in nodes: self.add(n, 'cast')
                    if target is not None:
                        if label in ('RawPtr', 'PtrWithExposedProvenance', 'Transmute') and target.k == 'raw' and target.b == 'Mut':
                            self.raw.append(('cast (%s) producing a raw mutable pointer' % label, self.cur, target))
                        elif label == 'Transmute' and any(x.t == 'ty' and x.k in ('ref', 'raw') and x.b == 'Mut' for x in reach(target)) \
                                and not any(x.t == 'ty' and x.k in ('ref', 'raw') and x.b == 'Mut' for x in reach(src)):
                            self.raw.append(('transmute producing a mutable reference or pointer from a type without one', self.cur, target))
                else: bad('UnOp', u)
        elif k == 'NullaryOp':
            pass
        elif k == 'Discriminant':
            self.place(v)
        elif k == 'Aggregate':
            if len(v) != 2: bad('Rvalue::Aggregate', v)
            kk, vv = one(v[0], 'AggregateKind')
            if kk == 'Adt':
                if len(vv) != 3: bad('AggregateKind::Adt', vv)
                self.add(R.tdref(vv[0]), 'aggregate')
            elif kk == 'Array':
                self.add(R.ty(vv[0]), 'aggregate'); self.add(R.const(vv[1]), 'aggregate'); self.add(R.opt_tr(vv[2]), 'aggregate')
            elif kk == 'RawPtr':
                t = self.add(R.ty(vv[0]), 'aggregate')
                if vv[1] == 'Mut': self.raw.append(('raw mutable pointer built from parts', self.cur, t))
            else: bad('AggregateKind', v[0])
            for o in v[1]: self.operand(o)
        elif k == 'Repeat':
            fields(v, 'Rvalue::Repeat', ('operand', 'count', 'elem_is_copy', 'elem_is_sized'))
            self.operand(v['operand']); self.add(R.const(v['count']), 'repeat'); self.add(R.tr_(v['elem_is_copy']), 'repeat'); self.add(R.opt_tr(v['elem_is_sized']), 'repeat')
        else:
            bad('Rvalue', r)

    def stmt(self, s):
        R = self.R
        fields(s, 'Statement', ('span', 'id', 'kind', 'comments_before'))
        self.cur = R.span(s['span'])[1]
        kind = s['kind']
        if isinstance(kind, str):
            if kind not in ('Nop', 'Return', 'UnwindResume', 'UnwindTerminate', 'UndefinedBehavior'): bad('StatementKind', kind)
            return
        k, v = one(kind, 'StatementKind')
        if k == 'Assign':
            if len(v) != 2: bad('Assign', v)
            self.place(v[0], 'assignment'); self.rvalue(v[1])
        elif k == 'SetDiscriminant':
            self.place(v[0], 'discriminant write')
        elif k in ('StorageLive', 'StorageDead', 'Break', 'Continue'):
            if not isinstance(v, int): bad(k, v)
        elif k == 'PlaceMention':
            self.place(v)
        elif k == 'Borrowck':
            kk, vv = one(v, 'BorrowckStatement')
            if kk == 'FakeRead': self.place(vv)
            elif kk == 'SetType': self.ptc(vv)
            elif kk == 'SetOutlives':
                for r in vv: self.add(R.region(r), 'outlives')
            else: bad('BorrowckStatement', v)
        elif k == 'Drop':
            fields(v, 'Drop', ('place', 'fn_ptr', 'kind', 'on_unwind'))
            t = self.place(v['place'], 'drop'); self.drops.append(t)
            f = self.add(R.fnptr(v['fn_ptr']), 'drop'); self.calls.append((f, 'drop glue', self.cur, []))
            line = self.cur; self.block(v['on_unwind']); self.cur = line
        elif k == 'DropEmptyBox':
            fields(v, 'DropEmptyBox', ('place', 'on_unwind')); self.place(v['place'], 'drop'); self.block(v['on_unwind'])
        elif k == 'Assert':
            fields(v, 'Assert', ('assert', 'on_failure', 'on_unwind'))
            a = fields(v['assert'], 'Assert', ('cond', 'expected', 'check_kind'))
            self.operand(a['cond'])
            ck = a['check_kind']
            if ck is not None and not isinstance(ck, str):
                kk, vv = one(ck, 'BuiltinAssertKind')
                if kk in ('OverflowNeg', 'DivisionByZero', 'RemainderByZero', 'InvalidEnumConstruction'): self.operand(vv)
                elif kk == 'BoundsCheck': self.operand(vv['len']); self.operand(vv['index'])
                elif kk == 'Overflow': self.operand(vv[1]); self.operand(vv[2])
                elif kk == 'MisalignedPointerDereference': self.operand(vv['required']); self.operand(vv['found'])
                else: bad('BuiltinAssertKind', ck)
            self.abort(v['on_failure']); self.block(v['on_unwind'])
        elif k == 'InlineAsm':
            bad('inline assembly in %s: this gate cannot inspect it' % self.name, sorted(v))
        elif k == 'Call':
            fields(v, 'Call statement', ('call', 'dest', 'on_unwind'))
            c = fields(v['call'], 'Call', ('func', 'args', 'safety'))
            line = self.cur
            args = [self.operand(o) for o in c['args']]
            kk, vv = one(c['func'], 'FnOperand')
            if kk == 'Regular':
                f = self.add(R.fnptr(vv), 'call'); self.calls.append((f, 'call', line, args))
            elif kk == 'Dynamic':
                if len(vv) != 2: bad('FnOperand::Dynamic', vv)
                t = self.operand(vv[0]); R.region_args(vv[1]); self.calls.append((t, 'call through a function pointer', line, args))
            else: bad('FnOperand', c['func'])
            self.dest[len(self.calls) - 1] = self.place(v['dest'], 'call destination')
            self.block(v['on_unwind']); self.cur = line
        elif k == 'Switch':
            fields(v, 'Switch', ('data', 'branches'))
            dd = fields(v['data'], 'SwitchData', ('scrutinee', 'branches', 'fallback'))
            kk, vv = one(dd['scrutinee'], 'SwitchScrutinee')
            if kk == 'Value': self.operand(vv)
            elif kk == 'Discriminant': self.place(vv)
            else: bad('SwitchScrutinee', dd['scrutinee'])
            for br in dd['branches']:
                if len(br) != 2: bad('switch branch', br)
                self.add(R.const(br[0]), 'switch value')
            for b in v['branches']: self.block(b)
        elif k == 'Loop':
            self.block(v)
        elif k == 'Panic':
            fields(v, 'Panic', ('name', 'on_unwind')); self.block(v['on_unwind'])
        else:
            bad('StatementKind', kind)

    def abort(self, a):
        if a in ('UndefinedBehavior', 'UnwindTerminate'): return
        k, v = one(a, 'AbortKind')
        if k != 'Panic': bad('AbortKind', a)


# ---- the rules ----------------------------------------------------------------------------------------------------
REV = 'core::iter::adapters::rev::Rev'
ADAPTORS = 'core::iter::adapters::'   # rule 1 (widened 14 November): every type of this module, not Rev alone


def is_adaptor(name):
    return name.startswith(ADAPTORS)
ITER_TRAITS = {'core::iter::traits::iterator::Iterator', 'core::iter::traits::double_ended::DoubleEndedIterator',
               'core::iter::traits::collect::IntoIterator', 'core::iter::traits::exact_size::ExactSizeIterator',
               'core::iter::traits::marker::FusedIterator', 'core::iter::traits::marker::TrustedLen'}
# Shared list: iterators and adaptors that hold no mutable borrow of their own. Each is classified by its type
# arguments alone (structural), so Enumerate<IterMut<T>> is mutable and Enumerate<Iter<T>> is shared.
SHARED_STRUCTURAL = {
    REV, 'core::slice::iter::Iter', 'core::slice::iter::Chunks', 'core::slice::iter::ChunksExact', 'core::slice::iter::RChunks',
    'core::slice::iter::RChunksExact', 'core::slice::iter::Windows', 'core::slice::iter::Split', 'core::slice::iter::RSplit',
    'core::slice::iter::ArrayWindows', 'core::slice::iter::ChunkBy',
    'core::ops::range::Range', 'core::ops::range::RangeInclusive', 'core::ops::range::RangeFrom', 'core::ops::range::RangeTo',
    'core::iter::adapters::enumerate::Enumerate', 'core::iter::adapters::zip::Zip', 'core::iter::adapters::take::Take',
    'core::iter::adapters::skip::Skip', 'core::iter::adapters::map::Map', 'core::iter::adapters::copied::Copied',
    'core::iter::adapters::cloned::Cloned', 'core::iter::adapters::step_by::StepBy', 'core::iter::adapters::chain::Chain',
    'core::iter::adapters::filter::Filter', 'core::iter::adapters::take_while::TakeWhile', 'core::iter::adapters::skip_while::SkipWhile',
    'core::iter::adapters::peekable::Peekable', 'core::iter::adapters::fuse::Fuse', 'core::iter::adapters::inspect::Inspect',
    'core::iter::adapters::filter_map::FilterMap', 'core::iter::adapters::map_while::MapWhile', 'core::iter::adapters::scan::Scan',
    'core::iter::adapters::flatten::Flatten', 'core::iter::adapters::flatten::FlatMap', 'core::iter::adapters::cycle::Cycle',
    'core::iter::sources::once::Once', 'core::iter::sources::empty::Empty', 'core::iter::sources::repeat::Repeat',
    'core::iter::sources::repeat_n::RepeatN', 'core::array::iter::IntoIter', 'alloc::vec::into_iter::IntoIter',
    'core::option::IntoIter', 'core::option::Iter', 'core::result::IntoIter', 'core::result::Iter', 'core::option::Option',
    'core::result::Result', 'core::marker::PhantomData', 'core::str::iter::Chars', 'core::str::iter::Bytes',
    'core::str::iter::CharIndices', 'alloc::vec::Vec', 'alloc::alloc::Global', 'alloc::string::String',
    'core::num::nonzero::NonZero', 'core::mem::manually_drop::ManuallyDrop',
}
# iterators whose items are shared references whatever the element type is: their type arguments are not looked at
SHARED_LEAVES = {'core::slice::iter::Iter', 'core::slice::iter::Chunks', 'core::slice::iter::ChunksExact', 'core::slice::iter::RChunks',
                 'core::slice::iter::RChunksExact', 'core::slice::iter::Windows', 'core::slice::iter::ArrayWindows', 'core::option::Iter',
                 'core::result::Iter', 'core::str::iter::Chars', 'core::str::iter::Bytes', 'core::str::iter::CharIndices'}
CELL_TYPES = {'core::cell::Cell', 'core::cell::RefCell', 'core::cell::UnsafeCell', 'core::cell::SyncUnsafeCell',
              'core::cell::once::OnceCell', 'core::cell::lazy::LazyCell', 'core::cell::RefMut', 'core::cell::BorrowRefMut',
              'std::thread::local::LocalKey'}
CELL_READONLY = {
    'core::cell::Cell': {'new', 'get', 'into_inner'},
    'core::cell::RefCell': {'new', 'borrow', 'try_borrow', 'into_inner'},
    'core::cell::Ref': {'deref', 'clone', 'drop', 'drop_glue', '{dropglue}', 'fmt'},
    'core::cell::BorrowRef': {'clone', 'drop', 'drop_glue', '{dropglue}', 'new'},
    'core::cell::UnsafeCell': {'new', 'into_inner'},
    'core::cell::once::OnceCell': {'new', 'get', 'into_inner'},
    'core::cell::lazy::LazyCell': {'new'},
    'core::cell::BorrowError': {'fmt'}, 'core::cell::BorrowMutError': {'fmt'},
}
# trait methods that only read, on the cell types whose values they read (Clone, Debug, PartialEq, ... of Cell and RefCell)
CELL_COMMON_RO = {'clone', 'default', 'from', 'fmt', 'eq', 'ne', 'partial_cmp', 'cmp', 'lt', 'le', 'gt', 'ge', 'hash'}
CELL_COMMON_RO_TYPES = {'core::cell::Cell', 'core::cell::RefCell', 'core::cell::once::OnceCell', 'core::cell::Ref'}
RAW_WRITERS = re.compile(
    r'^core::ptr::(write|write_volatile|write_unaligned|write_bytes|copy|copy_nonoverlapping|swap|swap_nonoverlapping|replace|drop_in_place)$'
    r'|^core::intrinsics::(copy|copy_nonoverlapping|write_bytes|volatile_store|unaligned_volatile_store|volatile_copy_memory|'
    r'volatile_copy_nonoverlapping_memory|volatile_set_memory|write_via_move|typed_swap_nonoverlapping|atomic_\w+)$'
    r'|^core::ptr::(mut_ptr|non_null)::\{impl\}::(write|write_volatile|write_unaligned|write_bytes|copy_from|copy_from_nonoverlapping|'
    r'copy_to|copy_to_nonoverlapping|swap|replace|drop_in_place|as_mut|as_uninit_mut|as_mut_unchecked)$'
    r'|^core::ptr::const_ptr::\{impl\}::(copy_to|copy_to_nonoverlapping)$')
RAW_READONLY = {'add', 'sub', 'offset', 'wrapping_add', 'wrapping_sub', 'wrapping_offset', 'byte_add', 'byte_sub', 'byte_offset', 'cast',
                'cast_const', 'is_null', 'addr', 'read', 'read_volatile', 'read_unaligned', 'offset_from', 'byte_offset_from', 'as_ptr',
                'as_ref', 'eq', 'ne', 'addr_eq', 'is_aligned', 'new_unchecked', 'new', 'dangling', 'null_mut', 'null', 'fmt', 'clone',
                'len', 'is_empty', 'to_raw_parts', 'expose_provenance'}
M, U, S = 2, 1, 0
CLS = {M: 'mutable', U: 'not proven shared', S: 'shared'}


class Gate:
    def __init__(self, R):
        self.R = R
        self.hits = []          # dict(rule, function, file, line, at, detail, where, count)
        self._hitkey = {}
        self.revvars = {}       # function id -> indices of its type parameters that occur under a flagged Rev
        self.cellcalls = []     # (caller, callee id, callee name, line): a cell-carrying value passed to a function with a body
        self._deep = {}
        self._copy = {}
        self._declrev = {}
        self.drop_impl = {}     # adt id -> [fun ids of Drop::drop]
        for i, t in R.impl.items():
            did = t['impl_trait']['id']
            if R.trname.get(did) == 'core::ops::drop::Drop':
                st = R.gargs(t['impl_trait']['generics']).a
                if st and st[0].k == 'adt':
                    self.drop_impl.setdefault(st[0].a, []).extend(self.impl_methods(i))
        self.global_init = {}
        for i, f in R.fun.items():
            src = f['src']
            if isinstance(src, dict) and 'GlobalInitializer' in src:
                self.global_init.setdefault(src['GlobalInitializer']['id'], []).append(i)
        self._fields = {}

    def impl_methods(self, i):
        out = []
        t = self.R.impl.get(i)
        if t is None: return out
        for m in t.get('methods') or []:
            if m is None: continue
            b = m[1] if isinstance(m, list) else m
            out.append(b['skip_binder']['id'])
        return out

    # -- declarations --
    def decl_fields(self, i):
        """field type nodes of a type declaration (all variants), or None when the declaration has no visible fields"""
        if i in self._fields: return self._fields[i]
        R = self.R
        t = R.tdecl.get(i)
        out = None
        if t is not None:
            kind = t['kind']
            if isinstance(kind, str):
                if kind != 'Opaque': bad('TypeDeclKind', kind)
            else:
                k, v = one(kind, 'TypeDeclKind')
                if k in ('Struct', 'Union'):
                    out = [(f['name'], R.ty(f['ty'])) for f in v]
                elif k == 'Enum':
                    out = [('%s.%s' % (var['name'], f['name']), R.ty(f['ty'])) for var in v for f in var['fields']]
                elif k == 'Alias':
                    out = [('alias', R.ty(v))]
                elif k == 'Error':
                    out = None
                else: bad('TypeDeclKind', kind)
        self._fields[i] = out
        return out

    def is_closure(self, i):
        t = self.R.tdecl.get(i)
        return t is not None and isinstance(t['src'], dict) and 'Closure' in t['src']

    def deep(self, o):
        """reach(o) plus everything reached through the fields of the ADTs inside (transitively)"""
        got = self._deep.get(id(o))
        if got is None:
            seen = {}
            stack = [o]
            done_decl = set()
            while stack:
                x = stack.pop()
                for y in reach(x):
                    if id(y) in seen: continue
                    seen[id(y)] = y
                    if y.t == 'ty' and y.k == 'adt' and y.b is None and y.a not in done_decl:
                        done_decl.add(y.a)
                        for _, ft in self.decl_fields(y.a) or []:
                            stack.append(ft)
            got = tuple(seen.values())
            self._deep[id(o)] = got
        return got

    def tyname(self, o):
        return self.R.tname.get(o.a) or self.R.item_names.get(('Type', o.a)) or 'type#%d' % o.a

    def show(self, o, depth=0):
        if o is None: return '?'
        if o._s is not None: return o._s
        R = self.R
        if depth > 12: return '...'
        sh = lambda x: self.show(x, depth + 1)
        if o.t == 'ty':
            k = o.k
            if k == 'scalar': s = o.a
            elif k == 'never': s = '!'
            elif k == 'array': s = '[%s; _]' % sh(o.kids[0])
            elif k == 'slice': s = '[%s]' % sh(o.kids[0])
            elif k == 'ref': s = ('&mut ' if o.b == 'Mut' else '&') + sh(o.kids[0])
            elif k == 'raw': s = ('*mut ' if o.b == 'Mut' else '*const ') + sh(o.kids[0])
            elif k == 'adt':
                args = ', '.join(sh(t) for t in o.c.a)
                if o.b == 'Tuple': s = '(%s)' % args
                elif o.b == 'Box': s = 'Box<%s>' % args
                elif o.b == 'Str': s = 'str'
                else: s = self.tyname(o) + ('<%s>' % args if args else '')
            elif k == 'var': s = 'T' + '.'.join(str(x) for x in o.a[1:]) + ('' if o.a[0] == 'Free' else "'")
            elif k == 'traittype': s = '<assoc type %s of %s>' % (o.b, sh(o.kids[0]))
            elif k == 'fndef': s = 'fn item ' + sh(o.kids[0])
            elif k == 'fnptr': s = 'fn(%s) -> %s' % (', '.join(sh(t) for t in o.kids[:-1]), sh(o.kids[-1]))
            elif k == 'dyn': s = 'dyn ' + ' + '.join(sh(x) for x in o.kids if x.t == 'tr')
            elif k == 'ptrmeta': s = 'PtrMetadata<%s>' % sh(o.kids[0])
            elif k == 'pattern': s = 'pattern(%s)' % sh(o.kids[0])
            else: s = 'ERROR(%s)' % o.a
        elif o.t == 'tr':
            s = '%s<%s>' % (R.trname.get(o.b) or R.item_names.get(('TraitDecl', o.b)) or 'trait#%d' % o.b, ', '.join(sh(t) for t in o.c.a))
        elif o.t == 'fp':
            s = self.callee(o)['name'] + ('<%s>' % ', '.join(sh(t) for t in o.c.a) if o.c.a else '')
        elif o.t == 'ga': s = '<%s>' % ', '.join(sh(t) for t in o.a)
        elif o.t == 'gref': s = self.R.gname.get(o.a, 'global#%d' % o.a)
        else: s = 'const %s' % o.k
        if depth == 0: o._s = s
        return s

    # -- classification of the iterator under a Rev --
    def cls(self, o, env, busy=()):
        k = o.k
        if o.t != 'ty': return S
        if k in ('scalar', 'never', 'fndef', 'fnptr', 'ptrmeta'): return S
        if k == 'ref': return M if o.b == 'Mut' else self.cls(o.kids[0], env, busy)
        if k == 'raw': return max(U, self.cls(o.kids[0], env, busy)) if o.b == 'Mut' else self.cls(o.kids[0], env, busy)
        if k in ('array', 'slice', 'pattern'): return self.cls(o.kids[0], env, busy)
        if k == 'var': return env(o.a)
        if k in ('traittype', 'dyn', 'error'): return U
        if k != 'adt': bad('type node', k)
        args = max([self.cls(t, env, busy) for t in o.c.a] or [S])
        if o.b in ('Tuple', 'Box'): return args
        if o.b == 'Str': return S
        name = self.tyname(o)
        last = name.rsplit('::', 1)[-1]
        if 'Mut' in last: return M
        if name.startswith('core::cell::') or name in CELL_TYPES: return max(U, args)
        if name in SHARED_LEAVES: return S
        if name in SHARED_STRUCTURAL: return args
        if o.a in busy: return args
        fs = self.decl_fields(o.a)
        if fs is None: return max(U, args)
        inner = lambda v: self.cls(o.c.a[v[1]], env, busy) if v[0] == 'Free' and v[1] < len(o.c.a) else U
        fc = max([self.cls(ft, inner, busy + (o.a,)) for _, ft in fs] or [S])
        return fc if self.is_closure(o.a) else max(args, fc)

    def implies_copy(self, tid, seen=()):
        """the trait is Copy or has Copy among its supertraits (a Copy type holds no `&mut`)"""
        if self.R.trname.get(tid) == 'core::marker::Copy': return True
        if tid in seen: return False
        got = self._copy.get(tid)
        if got is None:
            got = False
            for c in (self.R.trdecl.get(tid) or {}).get('implied_clauses') or []:
                b = c['trait_']['skip_binder']
                ts = self.R.gargs(b['generics']).a
                if ts and ts[0].k == 'var' and ts[0].a[-1] == 0 and self.implies_copy(b['id'], seen + (tid,)):
                    got = True; break
            self._copy[tid] = got
        return got

    def fn_env(self, F):
        def env(v):
            best = U
            for c in F.clauses:
                ts = c.c.a
                if ts and ts[0].k == 'var' and ts[0].a == v and self.implies_copy(c.b): return S
            for c in F.clauses:
                tn = self.R.trname.get(c.b)
                ts = c.c.a
                if tn in ITER_TRAITS and ts and ts[0].k == 'var' and ts[0].a == v:
                    for item in ts[1:]:
                        if self.cls(item, lambda _: U) == M: best = M
            return best
        return env

    # -- callee resolution --
    def callee(self, f):
        R = self.R
        if f.t != 'fp':
            return dict(name='<function pointer of type %s>' % self.show(f), method='', owner=None, owner_name='', body=False, id=None, trait='')
        if f.k == 'fun':
            d = R.fun.get(f.a)
            name = R.fname.get(f.a) or R.item_names.get(('Fun', f.a)) or 'fun#%d' % f.a
            owner = None; trait = ''
            if d is not None:
                src = d['src']
                if isinstance(src, dict):
                    k, v = one(src, 'FunSource')
                    if k == 'InherentImpl': owner = R.ty(v['self_ty'])
                    elif k == 'TraitImpl':
                        imp = R.impl.get(v['impl_ref']['id'])
                        trait = R.trname.get(v['trait_ref']['id'], '')
                        if imp is not None:
                            ts = R.gargs(imp['impl_trait']['generics']).a
                            owner = ts[0] if ts else None
                    elif k == 'TraitDefault':
                        trait = R.trname.get(v['trait_ref']['id'], '')
                        owner = f.c.a[0] if f.c.a else None
            body = d is not None and isinstance(d['body'], dict) and 'Structured' in d['body']
            return dict(name=name, method=name.rsplit('::', 1)[-1], owner=owner, owner_name=self.owner_name(owner), body=body, id=f.a, trait=trait)
        t = f.b
        tn = R.trname.get(t.b) or R.item_names.get(('TraitDecl', t.b)) or 'trait#%d' % t.b
        try: m = R.assoc[t.b]['methods'][f.a]
        except Exception: m = 'method#%d' % f.a
        owner = t.c.a[0] if t.c.a else None
        target = None
        if t.k == 'TraitImpl':
            imp = R.impl.get(t.a)
            ms = (imp or {}).get('methods') or []
            if f.a < len(ms) and ms[f.a] is not None:
                b = ms[f.a][1] if isinstance(ms[f.a], list) else ms[f.a]
                target = b['skip_binder']['id']
        body = False
        if target is not None:
            d = R.fun.get(target)
            body = d is not None and isinstance(d['body'], dict) and 'Structured' in d['body']
        return dict(name='%s::%s' % (tn, m), method=m, owner=owner, owner_name=self.owner_name(owner), body=body, id=target, trait=tn)

    def owner_name(self, o):
        while o is not None and o.t == 'ty' and o.k == 'ref': o = o.kids[0]
        if o is None or o.t != 'ty': return ''
        if o.k == 'adt' and o.b is None: return self.tyname(o)
        if o.k == 'raw': return '*mut' if o.b == 'Mut' else '*const'
        return ''

    # -- the checks on one function --
    def hit(self, F, rule, line, detail, where=None):
        """one line per (function, rule, detail); `where` is the first place it was seen, `count` the number of places"""
        key = (F.id, rule, detail)
        h = self._hitkey.get(key)
        if h is None:
            h = dict(rule=rule, function=F.name, file=F.file, line=F.line, at=line, detail=detail, where=where, count=0, id=F.id, impl=self.impl_of(F))
            self._hitkey[key] = h; self.hits.append(h)
        h['count'] += 1

    def check_cell_callers(self):
        """rule 2c: a cell-carrying value is passed to a function in the file that has a rule 2 hit, directly or through
        further such calls (the write is in the callee; the caller's translation loses it with it)"""
        tainted = {h['id']: h['function'] for h in self.hits if h['rule'] in ('2', '2b') and h['id'] is not None}
        changed = True
        while changed:
            changed = False
            for F, cid, cname, line in self.cellcalls:
                if cid in tainted and cid != F.id:
                    self.hit(F, '2c', line, 'a value containing a cell is passed to %s, which has a rule 2 hit (directly or through its callees)' % cname)
                    if F.id not in tainted:
                        tainted[F.id] = F.name; changed = True

    def check_instantiations(self, fns):
        """rule 1 at the call site: a function flagged for Rev<..type parameter k..> is called (or referenced) with a
        type argument k that is a mutable iterator (1) or not proven shared (1c)"""
        for F in fns:
            env = self.fn_env(F)
            for f, role, line, args in F.calls:
                if f.t != 'fp' or f.k != 'fun' or f.a not in self.revvars: continue
                for k in sorted(self.revvars[f.a]):
                    if k >= len(f.c.a): continue
                    c = self.cls(f.c.a[k], env)
                    if c != S:
                        self.hit(F, '1' if c == M else '1c', line, 'type parameter %d of %s, which is under an adaptor there, is instantiated with %s (%s)'
                                 % (k, self.R.fname.get(f.a), self.show(f.c.a[k]), CLS[c]), role)

    def impl_of(self, F):
        """'impl TRAIT for SELF' / 'impl SELF' for a method, '' otherwise (names print every impl block as {impl})"""
        R = self.R
        if F.self_ty is not None: return 'impl ' + self.show(F.self_ty)
        if F.src_impl is not None:
            imp = R.impl.get(F.src_impl)
            ts = R.gargs(imp['impl_trait']['generics']).a if imp else []
            return 'impl %s for %s' % (R.trname.get(F.src_trait, 'trait#%s' % F.src_trait), self.show(ts[0]) if ts else '?')
        return ''

    def check(self, F):
        R = self.R
        env = self.fn_env(F)
        if F.decl['item_meta']['has_errors'] or F.body_kind == 'Error':
            self.hit(F, 'E', F.line, 'Charon recorded an error for this function (body %s)' % F.body_kind)
        seen = {}
        order = []
        for o, where, line in F.roots.values():
            for x in reach(o):
                if id(x) not in seen:
                    seen[id(x)] = (x, o, where, line); order.append(id(x))
        nodes = [seen[i] for i in order]
        # rule 1: Rev over an iterator that is not proven shared
        revs = {}
        for x, root, where, line in nodes:
            if x.t == 'ty' and x.k == 'error':
                self.hit(F, 'E', line, 'error type: %s' % x.a, where)
            if x.t == 'ty' and x.k == 'adt' and x.b is None:
                if is_adaptor(self.tyname(x)):
                    c = max([self.cls(t, env) for t in x.c.a] or [U])
                    revs[id(x)] = [x, c, root, where, line, '']
                else:
                    # a struct, enum or closure the function uses, with a Rev somewhere in its fields
                    for fname, ft, r in self.decl_revs(x.a):
                        inner = lambda v, x=x: self.cls(x.c.a[v[1]], env) if v[0] == 'Free' and v[1] < len(x.c.a) else U
                        c = max([self.cls(t, inner) for t in r.c.a] or [U])
                        if c != S and (id(x), id(r)) not in revs:
                            revs[(id(x), id(r))] = [r, c, x, where, line, '; in field %s of %s' % (fname, self.tyname(x))]
        for x, root, where, line in nodes:   # an Iterator-family reference on a Rev-containing type that yields &mut
            if x.t == 'tr' and R.trname.get(x.b) in ITER_TRAITS and len(x.c.a) > 1:
                inside = [y for y in reach(x.c.a[0]) if id(y) in revs]
                if inside and any(self.cls(it, env) == M for it in x.c.a[1:]):
                    for y in inside:
                        if revs[id(y)][1] != M:
                            revs[id(y)][1] = M; revs[id(y)][5] = '; item type of %s contains &mut' % self.show(x)
        for x, c, root, where, line, extra in revs.values():
            if c == S: continue
            for y in reach(x):
                if y.t == 'ty' and y.k == 'var' and y.a[0] == 'Free': self.revvars.setdefault(F.id, set()).add(y.a[1])
            self.hit(F, '1' if c == M else '1c', line, '%s (iterator under the adaptor: %s%s)' % (self.show(x), CLS[c], extra), where)
        # rule 4 (signature): a type parameter bound by an Iterator-family clause whose item type carries a mutable borrow
        for c in F.clauses:
            ts = c.c.a
            if R.trname.get(c.b) in ITER_TRAITS and ts and ts[0].k == 'var' and any(self.cls(it, lambda _: U) == M for it in ts[1:]):
                self.hit(F, '4', F.line, 'generic over an iterator that yields a mutable borrow: clause %s' % self.show(c), 'generic parameters')
        # rules 2, 3 and 4 on calls
        for ncall, (f, role, line, args) in enumerate(F.calls):
            if role == 'drop glue': continue
            ci = self.callee(f)
            if f.t == 'fp' and role == 'call' and not ci['body'] and ci['method'] != 'into_iter':
                # rule 4 (c): a mutable iterator handed BY VALUE to a function without a body that does not return an
                # adaptor around it (for_each, rfold, last, fold, count, collect, ...): the walk happens out of sight
                dt = F.dest.get(ncall)
                wraps = dt is not None and any(y.t == 'ty' and y.k == 'adt' and y.b is None and is_adaptor(self.tyname(y)) for y in reach(dt))
                for a_ in args:
                    if not wraps and a_.t == 'ty' and a_.k == 'adt' and a_.b is None and self.cls(a_, env) == M \
                            and ('Mut' in self.tyname(a_).rsplit('::', 1)[-1] or is_adaptor(self.tyname(a_))):
                        self.hit(F, '4', line, 'mutable iterator %s consumed by %s, whose body is not in the file' % (self.show(a_), ci['name']), role)
            if f.t == 'fp' and ci['body']:
                targs = list(f.c.a)
                if f.k == 'trait' and f.b.k == 'TraitImpl': targs += [t for g in f.b.kids[:1] for t in g.a]
                for n, t in enumerate(targs):
                    if self.cls(t, env) == M:
                        self.hit(F, '4', line, 'type argument %d of %s carries a mutable borrow: %s' % (n, ci['name'], self.show(t)), role)
            if ci['id'] is not None and ci['body'] and any(
                    y.t == 'ty' and y.k == 'adt' and y.b is None and self.tyname(y) in CELL_TYPES for a_ in args for y in self.deep(a_)):
                self.cellcalls.append((F, ci['id'], ci['name'], line))
            on, meth, name = ci['owner_name'], ci['method'], ci['name']
            shown = self.show(f) if f.t == 'fp' else name
            how = '' if role == 'call' else ' [%s]' % role
            if on.startswith('core::cell::') or re.match(r'^core::cell::', name):
                ro = CELL_READONLY.get(on, set())
                if meth not in ro and not (on in CELL_COMMON_RO_TYPES and meth in CELL_COMMON_RO):
                    self.hit(F, '2', line, 'core::cell method outside the read-only list: %s on %s%s' % (shown, self.show(ci['owner']) if ci['owner'] else '?', how))
            elif on == 'std::thread::local::LocalKey' or name.startswith('std::thread::local::') or name.startswith('std::sys::thread_local::'):
                self.hit(F, '2', line, 'thread-local access: %s%s' % (shown, how))
            elif not ci['body']:
                cells = sorted({self.tyname(y) for a in args for y in self.deep(a) if y.t == 'ty' and y.k == 'adt' and y.b is None and self.tyname(y) in CELL_TYPES})
                if cells:
                    self.hit(F, '2b', line, 'a value containing %s is passed to %s, whose body is not in the file%s' % (', '.join(cells), shown, how))
            if RAW_WRITERS.match(name):
                self.hit(F, '3', line, 'raw-pointer writer called: %s%s' % (shown, how))
            elif not ci['body'] and role in ('call', 'call through a function pointer'):
                rawargs = [a for a in args if any(y.t == 'ty' and ((y.k == 'raw' and y.b == 'Mut') or (y.k == 'adt' and y.b is None and self.tyname(y) == 'core::ptr::non_null::NonNull')) for y in reach(a))]
                if rawargs and meth not in RAW_READONLY:
                    self.hit(F, '3', line, '%s passed to %s, whose body is not in the file and which is not on the read-only pointer list%s' % (', '.join(sorted({self.show(a) for a in rawargs})), shown, how))
        for what, line, t in F.raw:
            self.hit(F, '3', line, '%s (%s)' % (what, self.show(t)))
        # rule 2 by type
        for x, root, where, line in nodes:
            if x.t == 'ty' and x.k == 'adt' and x.b is None:
                n = self.tyname(x)
                if n in ('core::cell::RefMut', 'core::cell::BorrowRefMut'):
                    self.hit(F, '2', line, 'a %s is among the types of the function' % self.show(x), where)
                    break
        for x, root, where, line in nodes:
            if x.t == 'ty' and x.k == 'adt' and x.b is None and self.tyname(x) == 'std::thread::local::LocalKey':
                self.hit(F, '2', line, 'thread-local key type %s is among the types of the function' % self.show(x), where)
                break
        for g in sorted(F.globals):
            gd = R.glob.get(g)
            gk = gd.get('global_kind') if gd else None
            if isinstance(gk, dict) and gk.get('Static', {}).get('is_thread_local'):
                self.hit(F, '2', F.line, 'thread-local static used as a place: %s' % R.gname.get(g))

    def decl_revs(self, i, busy=()):
        """(field path, field type, Rev node) for every Rev in the fields of declaration i, transitively"""
        got = self._declrev.get(i)
        if got is None:
            got = []
            self._declrev[i] = got
            for fname, ft in self.decl_fields(i) or []:
                for y in reach(ft):
                    if y.t == 'ty' and y.k == 'adt' and y.b is None:
                        if is_adaptor(self.tyname(y)): got.append((fname, ft, y))
                        elif y.a != i:
                            for sub, sft, r in self.decl_revs(y.a):
                                # only when the inner Rev does not depend on the inner declaration's parameters
                                if not any(z.t == 'ty' and z.k == 'var' for z in reach(r)): got.append((fname + '.' + sub, sft, r))
        return got

    def check_decls(self):
        """rule 1f: a type declaration with a field whose type holds a Rev over an iterator not proven shared"""
        R = self.R
        for i, t in sorted(R.tdecl.items()):
            fields(t['item_meta'], 'ItemMeta', META_FIELDS)
            file, line = R.span(t['item_meta']['span'])
            if t['item_meta']['has_errors']:
                self.hits.append(dict(rule='E', function='type ' + R.tname[i], file=file, line=line, at=line, detail='Charon recorded an error for this type', id=None, where=None, count=1))
            for fname, ft in self.decl_fields(i) or []:
                for y in reach(ft):
                    if y.t == 'ty' and y.k == 'adt' and y.b is None and is_adaptor(self.tyname(y)):
                        c = max([self.cls(t, lambda _: U) for t in y.c.a] or [U])
                        if c != S:
                            self.hits.append(dict(rule='1f', function='type ' + R.tname[i], file=file, line=line, at=line, id=None, where='field ' + fname, count=1,
                                                  detail='%s (iterator under the adaptor: %s)' % (self.show(ft), CLS[c])))

    # -- reachability --
    def edges(self, F):
        R = self.R
        e = set()
        for o, where, line in F.roots.values():
            for x in reach(o):
                if x.t == 'fp':
                    if x.k == 'fun': e.add(x.a)
                elif x.t == 'tr' and x.k == 'TraitImpl':
                    e.update(self.impl_methods(x.a))
                elif x.t == 'ty' and x.k == 'adt' and x.b is None:
                    t = R.tdecl.get(x.a)
                    if t is not None and isinstance(t['src'], dict) and 'Closure' in t['src']:
                        info = t['src']['Closure']['info']
                        e.add(info['closure_body']['id'])
                        for key in ('fn_once_impl', 'fn_mut_impl', 'fn_impl'):
                            if info.get(key): e.update(self.impl_methods(info[key]['skip_binder']['id']))
                elif x.t == 'gref':
                    e.update(self.global_init.get(x.a, ()))
        for t in F.drops:
            for y in self.deep(t):
                if y.t == 'ty' and y.k == 'adt' and y.b is None: e.update(self.drop_impl.get(y.a, ()))
        return e


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('llbc'); ap.add_argument('--exceptions'); ap.add_argument('--entries'); ap.add_argument('--json')
    ap.add_argument('--prefix', action='append', default=[]); ap.add_argument('--any-version', action='store_true')
    ap.add_argument('--skip-rule', action='append', default=[])
    a = ap.parse_args()
    exc = set()
    if a.exceptions:
        exc = {l.strip() for l in open(a.exceptions) if l.strip() and not l.startswith('#')}
    try:
        R = Reader(a.llbc, a.any_version)
        G = Gate(R)
        fns = {}
        for i in sorted(R.fun):
            fns[i] = Fn(R, i, R.fun[i]).read()
        inspected = [F for F in fns.values() if F.body_kind == 'Structured']
        for F in inspected: G.check(F)
        G.check_instantiations(inspected)
        G.check_cell_callers()
        G.check_decls()
        edges = {F.id: G.edges(F) for F in inspected}
    except Unknown as e:
        sys.stderr.write('typegate_llbc: STRUCTURE NOT UNDERSTOOD, nothing reported. %s\n' % e)
        return 2
    except Exception:
        import traceback
        sys.stderr.write('typegate_llbc: STRUCTURE NOT UNDERSTOOD (unexpected shape), nothing reported.\n' + traceback.format_exc())
        return 2
    callers = {}
    for i, es in edges.items():
        for c in es: callers.setdefault(c, set()).add(i)
    reached = {}
    entries, missing = [], []
    if a.entries:
        byname = {}
        for i, n in R.fname.items(): byname.setdefault(n, []).append(i)
        for l in open(a.entries):
            l = l.strip()
            if not l or l.startswith('#'): continue
            opt = l.startswith('?'); l = l.lstrip('?')
            ids = byname.get(l, [])
            if l.startswith('crate::'):
                ids = [i for n, js in byname.items() if n.endswith(l[5:]) and '::' not in n[:-len(l[5:])] for i in js]
            if not ids:
                missing.append(l + (' (optional)' if opt else '')); continue
            entries.append(l)
            seen = set(); work = list(ids)
            while work:
                x = work.pop()
                if x in seen: continue
                seen.add(x); work += list(edges.get(x, ()))
            for i in seen: reached.setdefault(i, []).append(l.rsplit('::', 1)[-1])
    scope = lambda i: ('reached from %d of %d entries' % (len(reached[i]), len(entries)) if i in reached else 'not reached from the entries') if a.entries else ''
    out = []
    nhit = nexc = 0
    G.hits = [h for h in G.hits if h['rule'] not in a.skip_rule]
    for h in G.hits:
        excepted = h['rule'] == '3' and h['function'] in exc
        h['status'] = 'EXCEPTED' if excepted else 'HIT'
        h['scope'] = scope(h['id']) if h['id'] is not None else ''
        h['reached_from'] = sorted(reached.get(h['id'], [])) if a.entries else None
        nexc += excepted; nhit += not excepted
        out.append('\t'.join([h['status'], h['rule'], h['function'], '%s:%s' % (h['file'], h['line']), 'line %s' % h['at'], h['detail'],
                              'first seen in: %s; %d place(s)' % (h['where'], h['count']) if h['where'] else '', h['scope'], h.get('impl', '')]))
    notins = []
    for F in fns.values():
        if F.body_kind == 'Structured': continue
        m = F.decl['item_meta']
        notins.append(dict(name=F.name, file=F.file, line=F.line, body=F.body_kind, opacity=m['opacity'], is_local=m['is_local'],
                           callers=len(callers.get(F.id, ())), scope=scope(F.id), id=F.id, impl=G.impl_of(F), reached_from=sorted(reached.get(F.id, [])) if a.entries else None))
    declared = set(R.fun)
    for c in sorted(set(callers) - declared):
        notins.append(dict(name=R.item_names.get(('Fun', c), 'fun#%d' % c), file='?', line=None, body='no declaration in the file', opacity='?',
                           is_local=False, callers=len(callers[c]), scope=scope(c), id=c, reached_from=sorted(reached.get(c, [])) if a.entries else None))
    notins.sort(key=lambda r: r['name'])
    for r in notins:
        if a.prefix and not r['name'].startswith(tuple(a.prefix)): continue
        out.append('\t'.join(['NOT_INSPECTED', r['body'], r['name'], '%s:%s' % (r['file'], r['line']), 'opacity %s' % r['opacity'],
                              'named by %d inspected functions' % r['callers'], r['scope'], r.get('impl', '')]))
    print('\n'.join(out))
    summary = dict(llbc=a.llbc, charon_version=R.version, crate=R.crate, file_has_errors=R.file_has_errors, functions=len(fns), inspected=len(inspected),
                   not_inspected=len(notins), hits=nhit, excepted=nexc, by_rule={r: sum(1 for h in G.hits if h['rule'] == r and h['status'] == 'HIT') for r in sorted({h['rule'] for h in G.hits})},
                   functions_with_hits=len({h['function'] for h in G.hits if h['status'] == 'HIT'}), entries=entries, entries_missing=missing,
                   hash_consed=dict((k, len(v)) for k, v in R.raw.items()))
    sys.stderr.write('typegate_llbc: ' + json.dumps(summary) + '\n')
    if a.json:
        json.dump(dict(summary=summary, hits=G.hits, not_inspected=notins, inspected=sorted(F.name for F in inspected)), open(a.json, 'w'), indent=1)
    return 1 if (nhit or R.file_has_errors) else 0


if __name__ == '__main__':
    sys.exit(main())
