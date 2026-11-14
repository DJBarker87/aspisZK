#!/usr/bin/env python3
"""Gate (ix): the dropped give-back catch-all on the emitted Lean (Aeneas 0d21a9ec), independent of Rust shapes.

A tool record; nothing here is a proof. Status of everything it reports: target not yet established.

Encoding (Aeneas 0d21a9ec, read from the emitted Funs.lean of both programs and the library under W/x3/aeneas-src):
a Rust function with mutable borrows is translated to a Lean function whose result is a tuple. Besides the Rust
return value it carries the GIVE-BACKS: (1) a backward function for every borrow region of the returned value (a
Lean function value; given the final value of the returned borrow it rebuilds the borrowed inputs; e.g.
`Array.index_mut_usize : Array T N -> Usize -> Result (T x (T -> Array T N))`), and (2) for a `&mut` input whose
region does not reach the output, the input's updated value (the merged backward function; e.g.
`Slice.copy_from_slice .. : Slice T -> Slice T -> Result (Slice T)`). The caller binds the tuple with a pattern
(`let (s, index_mut_back) <- ..`) and later applies the backward function (`let bytes1 := index_mut_back s2`) or uses
the updated value. A write survives only through a give-back.

Rules, on the text of Funs.lean, with the types of every callee (Funs.lean signatures, the external templates, and
the library signatures dumped by Lean itself, y1_meta.lean T lines):

  A  dropped backward function. A component of a call's result whose type is a function type (or a product with
     one) is bound to `_`, or bound to a name that is not used on every path of its scope that returns `ok`.
     Also: a parameter of function type (a backward function handed to a loop body or a function) that is not
     used on every `ok` path.
  B  dropped updated value. With --llbc (Charon's LLBC of the emission), exact: the callee's Lean declaration is
     matched to its LLBC function through the docstring Aeneas writes before it (Rust name and source span; for a
     macro-generated item the macro body's span and the invocation site), and a dropped component counts only if it
     is the give-back of a parameter that holds a mutable borrow (`&mut` anywhere in its type, or an ADT instantiated
     with a region: an over-approximation) and sits in a give-back position of the result (every position when the
     Rust function returns unit; otherwise every position after the first, unless the Lean result is the return
     value alone). Its targets are those parameters whose Lean type it carries. A component in the return position,
     or of a callee with no such parameter, is a returned value: it cannot carry a lost write. Where the LLBC and the
     Lean disagree (a give-back position whose type no such parameter has, a backward function with no such
     parameter, an unmatched declaration, fewer Lean parameters than LLBC inputs) the case is written to
     PREFIX.llbc.tsv and the fail-closed choice is kept. Without --llbc, or for a callee with no LLBC function (loop
     functions, library definitions, Aeneas primitives such as Array.update), the type rule applies: a dropped
     component whose type equals the declared type of an explicit parameter.
  U  untyped drop. A dropped component whose type cannot be established (unknown callee, a pattern that does not
     align with the callee's result type, an argument count that does not match): it cannot be shown not to be a
     give-back.
  For A and B a drop is EXCUSED only when the callee's mutable argument is provably not live afterwards:
     targets = the arguments at the parameters whose declared type is the backward function's final codomain (or a
     component of it), resp. equals the dropped value's type. R = the connected component of the targets' local
     variables in the alias graph (edges: a borrow-returning call links its forward values and backward functions
     to its targets; an updated value links to its argument; a projection, match, tuple, struct or other non-call
     right-hand side links to every local it mentions), restricted to variables bound up to and including the
     binding itself (minus the dropped component). Excused iff no variable of R occurs free anywhere in the rest of
     the scope. Projections are covered: a field, element or sub-slice is linked to its root, so the root must be
     dead too. A backward function whose codomain is Unit has no target in the model (a give-back to nowhere): it
     is excused only when none of the call's forward values (or anything linked to them later) is passed to a call
     that returns a give-back for it, or rebuilt with `{ v with .. }` (nothing was written through the borrow).
     When the targets cannot be found the drop is flagged.
  C  absent give-back on unmodelled state (listed, not excused): a call to a BODILESS callee (an axiom of the
     external template or of the library) that receives a value whose type contains an opaque type (an `axiom`
     type: no Lean definition, so its state is not in the model, e.g. RefCell, Cell, Rc) and returns no value of
     that parameter's type and no backward function into it. A Rust write into that state cannot appear in the
     model. On the Lean text a write and a read of such state look the same, so every such call is listed.
  D  effect-only call (listed): a call to a bodiless callee whose result carries no data (Unit, or
     `core.result.Result Unit E`): in the model it can only fail; any effect is outside the model.

No exception is made by function name. The boundary list given with --boundary only splits the report.

usage: fv_emit_gate_backfn.py --funs Funs.lean [--funs-external F] [--types T] [--types-external TE]
                              --lib-types libtypes.tsv [--llbc out.llbc] [--boundary n1,n2] [--label L] [--out PREFIX]
Writes PREFIX.hits.tsv (A, B, U), PREFIX.listed.tsv (C, D), PREFIX.excused.tsv, PREFIX.summary.txt; prints the
summary; the last line is `gate (ix) <label>: pass|FAIL ...` (FAIL iff an A, B or U hit lies outside the boundary
list, or the parse self-check fails). Exit 0 always (the gate line carries the verdict); 2 on a usage error.
"""
import argparse, hashlib, re, sys
from collections import defaultdict

# ============================================================================ tokenizer
SYMS = sorted([':=', '←', '<-', '=>', '→', '->', '×', '<=', '>=', '==', '!=', '&&&', '|||', '^^^', '<<<', '>>>', '~~~',
               '&&', '||', '++', '::', '#[', '@[', '⟨', '⟩', '(', ')', '[', ']', '{', '}', ',', ':', '|', '+', '-', '*',
               '/', '%', '<', '>', '=', '!', '^', '&', '$', '@', '·', ';', '∘', '≠', '≤', '≥', '¬', '∧', '∨', '#', '?',
               '<|', '|>', '..', '∀', '∃', 'λ', '⦃', '⦄', '↑'], key=len, reverse=True)
# identifiers: Lean letters (Unicode letters except the reserved λ Π Σ), digits, _ ' ! ? and subscripts
_L = r'(?:(?![λΠΣ])[^\W\d]|_)'
_C = r'(?:(?![λΠΣ])[\w\'!?₀-₉])'
IDPART = r'(?:«[^»]*»|' + _L + _C + r'*|[0-9]+)'
ID_RE = re.compile(r'\.?(?:«[^»]*»|' + _L + _C + r'*)(?:\.' + IDPART + r')*')
NUM_RE = re.compile(r'(?:0x[0-9a-fA-F_]+|0b[01_]+|[0-9][0-9_]*(?:\.[0-9]+)?)(?:#[A-Za-z0-9]+)?')
KW = {'let', 'fun', 'match', 'with', 'if', 'then', 'else', 'do', 'def', 'axiom', 'structure', 'inductive', 'where',
      'abbrev', 'theorem', 'instance', 'impl_def', 'namespace', 'end', 'section', 'open', 'set_option',
      'noncomputable', 'public', 'import', 'module', 'mutual', 'private', 'partial', 'opaque', 'deriving',
      'attribute', 'in', 'termination_by', 'decreasing_by', 'class', 'meta'}


class Tok:
    __slots__ = ('k', 'v', 'line', 'col', 'bol', 'start', 'end')

    def __init__(self, k, v, line, col, bol, start, end):
        self.k, self.v, self.line, self.col, self.bol, self.start, self.end = k, v, line, col, bol, start, end

    def __repr__(self):
        return '%s:%r@%d:%d' % (self.k, self.v, self.line, self.col)


def tokenize(text):
    toks = []
    i, n, line, lstart = 0, len(text), 1, 0
    bol = True
    while i < n:
        c = text[i]
        if c == '\n':
            line += 1; lstart = i + 1; bol = True; i += 1; continue
        if c in ' \t\r':
            i += 1; continue
        if text.startswith('/-', i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith('/-', j):
                    depth += 1; j += 2
                elif text.startswith('-/', j):
                    depth -= 1; j += 2
                else:
                    if text[j] == '\n':
                        line += 1; lstart = j + 1
                    j += 1
            i = j; continue
        if text.startswith('--', i):
            j = text.find('\n', i)
            i = n if j < 0 else j
            continue
        col = i - lstart
        if c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == '\\' else 1
            toks.append(Tok('str', text[i:j + 1], line, col, bol, i, j + 1)); i = j + 1; bol = False; continue
        if c == "'" and i + 2 < n and (text[i + 2] == "'" or (text[i + 1] == '\\' and "'" in text[i + 2:i + 5])):
            j = text.index("'", i + 2 if text[i + 1] != '\\' else i + 3)
            toks.append(Tok('char', text[i:j + 1], line, col, bol, i, j + 1)); i = j + 1; bol = False; continue
        m = NUM_RE.match(text, i)
        if m and c.isdigit():
            toks.append(Tok('num', m.group(0), line, col, bol, i, m.end())); i = m.end(); bol = False; continue
        m = ID_RE.match(text, i)
        if m and (c != '.' or (i + 1 < n and (text[i + 1].isalpha() or text[i + 1] in '_«'))):
            v = m.group(0)
            if v.endswith('.'):
                v = v[:-1]
            k = 'kw' if v in KW else 'id'
            toks.append(Tok(k, v, line, col, bol, i, i + len(v))); i += len(v); bol = False; continue
        if c == '.' and i + 1 < n and text[i + 1].isdigit() and toks and toks[-1].end == i:
            m = re.compile(r'\.[0-9]+(?:\.[0-9]+)*').match(text, i)
            toks.append(Tok('id', m.group(0), line, col, bol, i, m.end())); i = m.end(); bol = False; continue
        for s in SYMS:
            if text.startswith(s, i):
                toks.append(Tok('sym', s, line, col, bol, i, i + len(s))); i += len(s); bol = False; break
        else:
            # any other character is a one-character symbol token (it cannot occur in a well-formed Aeneas body,
            # so a body that contains one fails to parse and is reported)
            toks.append(Tok('sym', c, line, col, bol, i, i + 1)); i += 1; bol = False
    return toks


# ============================================================================ types
# A type is a tuple: ('arrow', dom, cod, binder_kind) | ('prod', l, r) | ('app', head, [args]) | ('name', n)
#                    | ('unit',) | ('sort',) | ('other', text)
class TParser:
    def __init__(self, toks):
        self.t, self.i = toks, 0

    def peek(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else None

    def eat(self, v):
        t = self.peek()
        if t is not None and t.v == v:
            self.i += 1
            return True
        return False

    def expect(self, v):
        if not self.eat(v):
            raise SyntaxError('type: expected %r at %r' % (v, self.peek()))

    def parse(self):
        ty = self.arrow()
        return ty

    def arrow(self):
        t = self.peek()
        # dependent binder ( x : A ) -> B, { x : A } -> B, [ x : A ] -> B, ⦃ x : A ⦄ -> B
        if t is not None and t.v in ('(', '{', '[', '⦃'):
            close = {'(': ')', '{': '}', '[': ']', '⦃': '⦄'}[t.v]
            j, depth, colon = self.i, 0, None
            while j < len(self.t):
                v = self.t[j].v
                if v in ('(', '{', '[', '⦃', '⟨'):
                    depth += 1
                elif v in (')', '}', ']', '⦄', '⟩'):
                    depth -= 1
                    if depth == 0:
                        break
                elif v == ':' and depth == 1 and colon is None:
                    colon = j
                j += 1
            nxt = self.t[j + 1].v if j + 1 < len(self.t) else None
            if nxt in ('→', '->') and (colon is not None or t.v == '['):
                names = [x.v for x in self.t[self.i + 1:colon]] if colon is not None else ['_inst']
                self.i = (colon + 1) if colon is not None else self.i + 1
                dom = self.arrow()
                self.expect(close)
                self.i += 1  # arrow
                cod = self.arrow()
                kind = {'(': 'explicit', '{': 'implicit', '[': 'inst', '⦃': 'implicit'}[t.v]
                res = cod
                for nm in reversed(names):
                    res = ('arrow', dom, res, kind, nm)
                return res
        lhs = self.prod()
        t = self.peek()
        if t is not None and t.v in ('→', '->'):
            self.i += 1
            # `autoParam P tac -> R`, `optParam T v -> R`: filled in by elaboration, not passed by Aeneas code
            auto = lhs[0] == 'app' and norm_name(lhs[1]) in ('autoParam',)
            return ('arrow', lhs, self.arrow(), 'implicit' if auto else 'explicit')
        return lhs

    def prod(self):
        lhs = self.app()
        t = self.peek()
        if t is not None and t.v == '×':
            self.i += 1
            return ('prod', lhs, self.prod())
        return lhs

    def app(self):
        head = self.atom()
        if head is None:
            raise SyntaxError('type: unexpected %r' % self.peek())
        args = []
        while True:
            t = self.peek()
            if t is None or t.v in (')', ']', '}', '⦄', '→', '->', '×', ',', ':=', ':') or t.k == 'kw':
                break
            a = self.atom()
            if a is None:
                break
            args.append(a)
        if not args:
            return head
        if head[0] == 'name':
            return ('app', head[1], args)
        return ('app', '<expr>', [head] + args)

    def atom(self):
        t = self.peek()
        if t is None:
            return None
        if t.v == '(':
            self.i += 1
            if self.eat(')'):
                return ('unit',)
            save = self.i
            try:
                inner = self.arrow()
            except SyntaxError:
                inner = None
            if inner is None or (self.peek() is not None and self.peek().v not in (')', ',')):
                # a term that is not a type (a proposition such as `init.length = ↑n` in an autoParam): skipped
                self.i = save
                depth = 1
                while depth:
                    v = self.peek().v; self.i += 1
                    depth += v in ('(', '⟨', '[', '{')
                    depth -= v in (')', '⟩', ']', '}')
                return ('other', 'term')
            if self.peek() is not None and self.peek().v == ',':  # anonymous tuple in a type position: not expected
                depth = 1
                while depth:
                    v = self.peek().v; self.i += 1
                    depth += v == '('
                    depth -= v == ')'
                return ('other', 'tuple')
            self.expect(')')
            return inner
        if t.k == 'id':
            self.i += 1
            if t.v in ('Unit', 'PUnit'):
                return ('unit',)
            if t.v in ('Type', 'Sort', 'Prop'):
                if self.peek() is not None and (self.peek().k in ('id', 'num') and self.peek().v not in ('Type',)
                                                or self.peek().v == '_'):
                    if self.peek().v == '_' or self.peek().k == 'num' or re.match(r'u(_\d+)?$|v$|w$', self.peek().v):
                        self.i += 1
                return ('sort',)
            return ('name', t.v)
        if t.k == 'num':
            self.i += 1
            return ('name', t.v)
        if t.v == '_':
            self.i += 1
            return ('name', '_')
        if t.k == 'kw':
            return None
        if t.v in ('⟨',):
            depth = 0
            while True:
                v = self.peek().v; self.i += 1
                depth += v == '⟨'
                depth -= v == '⟩'
                if depth == 0:
                    break
            return ('other', 'anon')
        return None


def parse_type_text(text):
    toks = tokenize(text)
    p = TParser(toks)
    ty = p.parse()
    if p.i != len(toks):
        raise SyntaxError('type: trailing tokens %r in %r' % (toks[p.i:p.i + 3], text[:200]))
    return ty


def tstr(ty):
    if ty is None:
        return '?'
    k = ty[0]
    if k == 'arrow':
        return '(%s -> %s)' % (tstr(ty[1]), tstr(ty[2]))
    if k == 'prod':
        return '(%s x %s)' % (tstr(ty[1]), tstr(ty[2]))
    if k == 'app':
        return '(%s %s)' % (ty[1], ' '.join(tstr(a) for a in ty[2]))
    if k == 'name':
        return ty[1]
    if k == 'unit':
        return 'Unit'
    if k == 'sort':
        return 'Type'
    return '<%s>' % ty[1]


def norm_name(n):
    for p in ('Aeneas.Std.', 'Aeneas.', 'Std.'):
        if n.startswith(p):
            return n[len(p):]
    return n


def tnorm(ty):
    """Normal form for comparisons: library prefixes removed, so that a dumped library type and an emitted type
    print the same."""
    if ty is None:
        return None
    k = ty[0]
    if k == 'arrow':
        return ('arrow', tnorm(ty[1]), tnorm(ty[2]))
    if k == 'prod':
        return ('prod', tnorm(ty[1]), tnorm(ty[2]))
    if k == 'app':
        return ('app', norm_name(ty[1]), tuple(tnorm(a) for a in ty[2]))
    if k == 'name':
        return ('name', norm_name(ty[1]))
    return ty


class Sig:
    """A callee signature: explicit parameter types, the result type, whether it has a Lean body."""
    __slots__ = ('name', 'params', 'implicit', 'result', 'bodiless', 'src', 'tvars', 'llbc')

    def __init__(self, name, ty, bodiless, src):
        self.name, self.bodiless, self.src = name, bodiless, src
        self.llbc = None   # set from the LLBC: dict(mut, ref_mut, ret_unit, rust), or 'loop'
        self.params, self.implicit, self.tvars = [], 0, set()
        while ty is not None and ty[0] == 'arrow':
            if len(ty) > 4 and ty[1] is not None and (ty[1][0] == 'sort' or (ty[1][0] == 'app' and ty[1][1] == '<expr>'
                                                                         and ty[1][2] and ty[1][2][0] == ('sort',))):
                self.tvars.add(ty[4])   # a type variable
            if ty[3] == 'explicit':
                self.params.append(ty[1])
            else:
                self.implicit += 1
            ty = ty[2]
        self.result = ty


def unify(p, a, tv, sub):
    """First-order matching of a declared parameter type against an argument type, binding type variables."""
    if p is None or a is None:
        return
    if p[0] == 'name' and p[1] in tv:
        sub.setdefault(p[1], a)
        return
    if p[0] == 'app' and a[0] == 'app' and norm_name(p[1]) == norm_name(a[1]) and len(p[2]) == len(a[2]):
        for x, y in zip(p[2], a[2]):
            unify(x, y, tv, sub)
    elif p[0] == 'prod' and a[0] == 'prod':
        unify(p[1], a[1], tv, sub); unify(p[2], a[2], tv, sub)
    elif p[0] == 'arrow' and a[0] == 'arrow':
        unify(p[1], a[1], tv, sub); unify(p[2], a[2], tv, sub)


def subst(ty, sub):
    if ty is None or not sub:
        return ty
    k = ty[0]
    if k == 'name':
        return sub.get(ty[1], ty)
    if k == 'app':
        return ('app', ty[1], [subst(x, sub) for x in ty[2]])
    if k == 'prod':
        return ('prod', subst(ty[1], sub), subst(ty[2], sub))
    if k == 'arrow':
        return ('arrow', subst(ty[1], sub), subst(ty[2], sub), ty[3]) + tuple(ty[4:])
    return ty


def strip_result(ty):
    if ty is not None and ty[0] == 'app' and norm_name(ty[1]) == 'Result' and len(ty[2]) == 1:
        return ty[2][0], True
    return ty, False


def is_fun(ty):
    return ty is not None and ty[0] == 'arrow'


def has_fun(ty):
    if ty is None:
        return False
    if ty[0] == 'arrow':
        return True
    if ty[0] == 'prod':
        return has_fun(ty[1]) or has_fun(ty[2])
    return False


def is_back(ty):
    """A backward function: a function type whose final codomain is not `Result _`. In Aeneas 0d21a9ec backward
    functions are pure (`let bytes1 := index_mut_back s2`; no `<-` application of a backward function occurs in the
    three emissions), while a Rust callable that is a Lean function value (a fn item used as a closure state) has
    codomain `Result _` and is not a give-back."""
    if ty is None or ty[0] != 'arrow':
        return False
    return not strip_result(fun_codomain(ty))[1]


def has_back(ty):
    if ty is None:
        return False
    if ty[0] == 'arrow':
        return is_back(ty)
    if ty[0] == 'prod':
        return has_back(ty[1]) or has_back(ty[2])
    return False


def fun_codomain(ty):
    while ty is not None and ty[0] == 'arrow':
        ty = ty[2]
    return ty


def prod_leaves(ty):
    if ty is not None and ty[0] == 'prod':
        return prod_leaves(ty[1]) + prod_leaves(ty[2])
    return [ty]


def type_names(ty, acc=None):
    acc = set() if acc is None else acc
    if ty is None:
        return acc
    k = ty[0]
    if k == 'arrow':
        type_names(ty[1], acc); type_names(ty[2], acc)
    elif k == 'prod':
        type_names(ty[1], acc); type_names(ty[2], acc)
    elif k == 'app':
        acc.add(norm_name(ty[1]))
        for a in ty[2]:
            type_names(a, acc)
    elif k == 'name':
        acc.add(norm_name(ty[1]))
    return acc


# ============================================================================ declarations (top level)
DECL_START = {'def', 'axiom', 'structure', 'inductive', 'abbrev', 'theorem', 'instance', 'impl_def', 'opaque'}


def split_decls(toks):
    """Top-level chunks: a declaration starts at a column-0 keyword (attributes are skipped)."""
    chunks, cur = [], None
    i = 0
    after_attr = False
    attr_start = 0
    while i < len(toks):
        t = toks[i]
        if after_attr and not t.bol:
            # `@[attr] def x ...` on one line: the declaration starts here
            after_attr = False
            if t.k == 'kw' and t.v in ('noncomputable', 'private', 'partial', 'public') and i + 1 < len(toks) \
                    and toks[i + 1].v in DECL_START:
                i += 1
                t = toks[i]
            if t.k == 'kw' and t.v in DECL_START:
                cur = [t.v, [], t.start]
                chunks.append(cur)
                i += 1
                continue
        after_attr = False
        if t.bol and t.col == 0:
            if t.v == '@[':
                attr_start = t.start
                depth, j = 1, i + 1
                while depth:
                    depth += toks[j].v in ('[', '@[', '#[')
                    depth -= toks[j].v == ']'
                    j += 1
                i = j
                after_attr = True
                continue
            if t.v in ('partial_fixpoint', 'termination_by', 'decreasing_by'):
                # a clause after the body, not part of the term
                j = i + 1
                while j < len(toks) and not (toks[j].bol and toks[j].col == 0):
                    j += 1
                cur = None
                i = j
                continue
            if t.k == 'kw' and t.v in ('noncomputable', 'private', 'partial', 'public') and i + 1 < len(toks) \
                    and toks[i + 1].v in DECL_START:
                attr_start = t.start
                i += 1
                continue
            if t.k == 'kw' and t.v in DECL_START:
                cur = [t.v, [], t.start]
                chunks.append(cur)
                i += 1
                continue
            if t.k == 'kw' and t.v in ('namespace', 'end', 'open', 'set_option', 'section', 'module', 'import',
                                       'public', 'noncomputable', 'mutual'):
                cur = None
                j = i + 1
                while j < len(toks) and not (toks[j].bol and toks[j].col == 0):
                    j += 1
                chunks.append(['meta', toks[i:j], toks[i].start])
                i = j
                continue
        if cur is not None:
            cur[1].append(t)
        i += 1
    return chunks


def split_header(toks):
    """name, binder tokens, type tokens, body tokens (after := ; `do` removed)."""
    name = toks[0].v
    i, depth = 1, 0
    colon = assign = None
    while i < len(toks):
        v = toks[i].v
        if v in ('(', '{', '[', '⦃', '⟨', '@[', '#['):
            depth += 1
        elif v in (')', '}', ']', '⦄', '⟩'):
            depth -= 1
        elif depth == 0 and v == ':' and colon is None:
            colon = i
        elif depth == 0 and v == ':=':
            assign = i
            break
        elif depth == 0 and v == 'where' and toks[i].k == 'kw':
            assign = i
            break
        i += 1
    binders = toks[1:colon if colon is not None else (assign if assign is not None else len(toks))]
    tytoks = toks[colon + 1:assign if assign is not None else len(toks)] if colon is not None else []
    body = toks[assign + 1:] if assign is not None else None
    return name, binders, tytoks, body


def binders_to_type(binders, tytoks):
    """Re-assemble `(a : A) {T : Type} ... : R` as a pi type and parse it."""
    parts = []
    i = 0
    while i < len(binders):
        t = binders[i]
        if t.v in ('(', '{', '[', '⦃'):
            close = {'(': ')', '{': '}', '[': ']', '⦃': '⦄'}[t.v]
            depth, j, colon = 0, i, None
            while j < len(binders):
                v = binders[j].v
                if v in ('(', '{', '[', '⦃'):
                    depth += 1
                elif v in (')', '}', ']', '⦄'):
                    depth -= 1
                    if depth == 0:
                        break
                elif v == ':' and depth == 1 and colon is None:
                    colon = j
                j += 1
            if colon is None:
                inner = binders[i + 1:j]
                parts.append(('[' if t.v == '[' else t.v, ['_inst'], inner))
            else:
                parts.append((t.v, [x.v for x in binders[i + 1:colon]], binders[colon + 1:j]))
            i = j + 1
        else:
            parts.append(('(', [t.v], None))  # an untyped binder
            i += 1
    res = parse_type_from_toks(tytoks) if tytoks else ('other', 'notype')
    for kind, names, ttoks in reversed(parts):
        dom = parse_type_from_toks(ttoks) if ttoks else ('other', 'untyped')
        for nm in reversed(names):
            res = ('arrow', dom, res, {'(': 'explicit', '{': 'implicit', '[': 'inst', '⦃': 'implicit'}[kind], nm)
    return res, parts


def parse_type_from_toks(ttoks):
    p = TParser(ttoks)
    ty = p.parse()
    if p.i != len(ttoks):
        raise SyntaxError('type: trailing tokens at line %d: %r' % (ttoks[p.i].line, ttoks[p.i:p.i + 4]))
    return ty


# ============================================================================ term parser (layout aware)
class Parser:
    STOPV = {')', ']', '}', '⟩', ',', ':=', '←', '<-', '=>', '|', 'then', 'else', 'with', ':', ';'}
    OPS = {'+', '-', '*', '/', '%', '<', '>', '<=', '>=', '==', '!=', '=', '&&&', '|||', '^^^', '<<<', '>>>', '&&',
           '||', '++', '::', '∘', '≠', '≤', '≥', '∧', '∨', '<|', '|>', '$', '^', '&', '×', '→'}
    PREFIX = {'!', '~~~', '-', '¬', '↑'}

    def __init__(self, toks):
        self.t, self.i, self.lim = toks, 0, -1

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else None

    def at_stop(self):
        t = self.peek()
        return t is None or (t.bol and t.col <= self.lim)

    def expect(self, v):
        t = self.peek()
        if t is None or t.v != v:
            raise SyntaxError('expected %r at %r' % (v, t))
        self.i += 1
        return t

    # ---- blocks: a sequence of items at one column; `let` items scope over the rest
    def block(self):
        t = self.peek()
        if t is None:
            raise SyntaxError('empty block')
        C = t.col
        saved = self.lim
        items = []
        while True:
            self.lim = C
            t = self.peek()
            if t is not None and t.k == 'kw' and t.v == 'let':
                self.i += 1
                pat = self.pattern()
                tt = self.peek()
                if tt.v == ':':  # let x : T := e
                    self.i += 1
                    depth = 0
                    while not (depth == 0 and self.peek().v in (':=', '←')):
                        depth += self.peek().v in ('(', '[', '{')
                        depth -= self.peek().v in (')', ']', '}')
                        self.i += 1
                    tt = self.peek()
                if tt.v in ('←', '<-'):
                    mon = True
                elif tt.v == ':=':
                    mon = False
                else:
                    raise SyntaxError('let: expected := or <- at %r' % tt)
                self.i += 1
                rhs = self.expr()
                items.append(('let', pat, rhs, mon, t.line))
            else:
                e = self.expr()
                items.append(('stmt', e, t.line if t else 0))
            n = self.peek()
            self.lim = saved
            if n is not None and n.v == ';':
                self.i += 1
                continue
            if n is not None and n.bol and n.col == C and not (n.k == 'kw' and n.v in ('then', 'else', 'with')) \
                    and n.v != '|' and n.v not in (')', ']', '}'):
                continue
            break
        self.lim = saved
        if items[-1][0] != 'stmt':
            raise SyntaxError('block ends with a let at line %d' % items[-1][4])
        return ('block', items[:-1], items[-1][1])

    def body(self):
        """After `=>`, `then`, `else`: a do-sequence when it starts on a new line, else a term."""
        t = self.peek()
        if t is not None and t.bol:
            return self.block()
        return self.expr()

    # ---- patterns
    def pattern(self):
        p = self.pattern_atom()
        t = self.peek()
        if p[0] == 'pctor' and not p[2]:
            args = []
            while True:
                t = self.peek()
                if t is None or t.v in ('=>', ',', ')', ':=', '←', '<-', '|', ':', '⟩') or self.at_stop():
                    break
                args.append(self.pattern_atom())
            if args:
                return ('pctor', p[1], args)
            if not self.is_ctor_name(p[1]):
                return ('pvar', p[1], p[3])
        return p

    @staticmethod
    def is_ctor_name(n):
        return '.' in n or n in ('none', 'some', 'true', 'false', 'unit', 'done', 'cont', 'ok', 'fail', 'div')

    def pattern_atom(self):
        t = self.peek()
        self.i += 1
        if t.v == '_':
            return ('pwild', t.line, t.col)
        if t.k == 'id':
            return ('pctor', t.v, [], t)
        if t.k in ('num', 'str', 'char'):
            return ('plit', t.v)
        if t.v == '(':
            if self.peek().v == ')':
                self.i += 1
                return ('plit', '()')
            ps = [self.pattern()]
            while self.peek().v == ',':
                self.i += 1
                ps.append(self.pattern())
            if self.peek().v == ':':  # (x : T)
                depth = 0
                while not (depth == 0 and self.peek().v == ')'):
                    depth += self.peek().v in ('(', '[', '{')
                    depth -= self.peek().v in (')', ']', '}')
                    self.i += 1
            self.expect(')')
            return ps[0] if len(ps) == 1 else ('ptuple', ps)
        if t.v == '⟨':
            ps = []
            if self.peek().v != '⟩':
                ps.append(self.pattern())
                while self.peek().v == ',':
                    self.i += 1
                    ps.append(self.pattern())
            self.expect('⟩')
            return ('ptuple', ps) if len(ps) != 1 else ps[0]
        if t.v == '-' and self.peek().k == 'num':
            self.i += 1
            return ('plit', '-' + self.t[self.i - 1].v)
        raise SyntaxError('pattern: unexpected %r' % t)

    # ---- expressions
    def expr(self):
        t = self.peek()
        if t is None:
            raise SyntaxError('unexpected end')
        if t.k == 'kw':
            if t.v == 'fun' or t.v == 'λ':
                return self.lam()
            if t.v == 'let':
                return self.block()
            if t.v == 'match':
                return self.match()
            if t.v == 'if':
                return self.ifte()
            if t.v == 'do':
                self.i += 1
                return self.block()
        if t.v == 'λ':
            return self.lam()
        return self.opexpr()

    def opexpr(self):
        parts = [self.app()]
        while True:
            t = self.peek()
            if t is None or self.at_stop() or t.k == 'kw':
                break
            if t.k == 'sym' and t.v in self.OPS:
                self.i += 1
                nt = self.peek()
                if nt is not None and nt.k == 'kw' and nt.v in ('fun', 'match', 'if', 'do', 'let'):
                    parts.append(self.expr())
                else:
                    parts.append(self.app())
                continue
            break
        return parts[0] if len(parts) == 1 else ('ops', parts)

    def app(self):
        head = self.postfix()
        args = []
        while True:
            t = self.peek()
            if t is None or self.at_stop() or t.v in self.STOPV or (t.k == 'sym' and t.v in self.OPS):
                break
            if t.k == 'kw':
                if t.v in ('fun', 'do', 'λ'):
                    args.append(self.expr())
                    continue
                break
            a = self.postfix()
            if a is None:
                break
            args.append(a)
        if not args:
            return head
        return ('app', head, args)

    def postfix(self):
        a = self.atom()
        while True:
            t = self.peek()
            if t is not None and t.k == 'id' and t.v.startswith('.') and self.t[self.i - 1].end == t.start:
                self.i += 1
                a = ('proj', a, t.v[1:])
                continue
            break
        return a

    def atom(self):
        t = self.peek()
        if t is None:
            raise SyntaxError('unexpected end')
        if t.k == 'id':
            self.i += 1
            return ('var', t.v, t)
        if t.k in ('num', 'str', 'char'):
            self.i += 1
            return ('lit', t.v)
        if t.v in self.PREFIX:
            self.i += 1
            return ('ops', [self.postfix()])
        if t.v == '@':
            self.i += 1
            return self.atom()
        if t.v == '(':
            return self.paren()
        if t.v in ('[', '#['):
            return self.seq_bracket(t.v, ']', 'array')
        if t.v == '⟨':
            return self.seq_bracket('⟨', '⟩', 'tuple')
        if t.v == '{':
            return self.struct()
        if t.v == '·':
            self.i += 1
            return ('lit', '·')
        raise SyntaxError('atom: unexpected %r' % t)

    def inside(self, f):
        saved = self.lim
        self.lim = -1
        try:
            return f()
        finally:
            self.lim = saved

    def paren(self):
        self.expect('(')
        if self.peek().v == ')':
            self.i += 1
            return ('lit', '()')

        def body():
            items = [self.expr()]
            if self.peek().v == ':':  # (e : T)
                self.i += 1
                depth = 0
                while not (depth == 0 and self.peek().v == ')'):
                    depth += self.peek().v in ('(', '[', '{')
                    depth -= self.peek().v in (')', ']', '}')
                    self.i += 1
            while self.peek().v == ',':
                self.i += 1
                items.append(self.expr())
            self.expect(')')
            return items[0] if len(items) == 1 else ('tuple', items)
        return self.inside(body)

    def seq_bracket(self, open_, close, kind):
        self.i += 1

        def body():
            items = []
            if self.peek().v != close:
                items.append(self.expr())
                while self.peek().v == ',':
                    self.i += 1
                    if self.peek().v == close:
                        break
                    items.append(self.expr())
            self.expect(close)
            return (kind, items)
        return self.inside(body)

    def struct(self):
        self.expect('{')

        def body():
            base = None
            fields = []
            # `{ e with f := v, .. }` or `{ f := v, .. }`
            j = self.i
            depth = 0
            has_with = False
            while j < len(self.t):
                v = self.t[j].v
                if v in ('(', '[', '{', '⟨', '#['):
                    depth += 1
                elif v in (')', ']', '}', '⟩'):
                    if depth == 0:
                        break
                    depth -= 1
                elif v == 'with' and depth == 0:
                    has_with = True
                    break
                elif v == ':=' and depth == 0:
                    break
                j += 1
            if has_with:
                base = self.expr()
                self.expect('with')
            while self.peek().v != '}':
                f = self.peek()
                self.i += 1
                if self.peek().v in (',', '}') or (self.peek().bol and self.peek().col <= f.col):
                    fields.append((f.v, ('var', f.v, f)))   # punned field `{ a, b }`
                else:
                    self.expect(':=')
                    saved = self.lim
                    self.lim = f.col
                    fields.append((f.v, self.expr()))
                    self.lim = saved
                if self.peek().v == ',':
                    self.i += 1
            self.expect('}')
            return ('struct', base, fields)
        return self.inside(body)

    def lam(self):
        self.i += 1
        pats = []
        while self.peek().v != '=>':
            t = self.peek()
            if t.v in ('{', '['):  # implicit binder with type: skip
                close = '}' if t.v == '{' else ']'
                depth = 0
                while True:
                    v = self.peek().v
                    self.i += 1
                    depth += v == t.v
                    depth -= v == close
                    if depth == 0:
                        break
                continue
            pats.append(self.pattern_atom_fun())
        self.expect('=>')
        body = self.expr()
        return ('fun', pats, body)

    def pattern_atom_fun(self):
        p = self.pattern_atom()
        if p[0] == 'pctor' and not p[2]:
            return ('pvar', p[1], p[3])
        return p

    def match(self):
        mt = self.peek()
        self.i += 1
        scruts = [self.inside_until_with()]
        while self.peek().v == ',':
            self.i += 1
            scruts.append(self.inside_until_with())
        self.expect('with')
        colmin = self.lim
        alts = []
        while True:
            t = self.peek()
            if t is None or t.v != '|' or (t.bol and t.col < colmin) or (t.bol and t.col <= colmin and colmin < 0):
                break
            if t.bol and t.col < max(colmin, 0):
                break
            self.i += 1
            saved = self.lim
            self.lim = -1
            pats = [self.pattern()]
            while self.peek().v == ',':
                self.i += 1
                pats.append(self.pattern())
            self.expect('=>')
            self.lim = saved
            body = self.body()
            alts.append((pats, body, t.line))
        if not alts:
            raise SyntaxError('match without alternatives at line %d' % mt.line)
        return ('match', scruts, alts, mt.line)

    def inside_until_with(self):
        return self.opexpr()

    def ifte(self):
        it = self.peek()
        self.i += 1
        saved = self.lim
        cond = self.opexpr() if not (self.peek().k == 'id' and self.t[self.i + 1].v == ':') else None
        if cond is None:  # if h : c then
            self.i += 2
            cond = self.opexpr()
        self.lim = saved
        self.expect('then')
        th = self.body()
        self.lim = saved
        self.expect('else')
        el = self.body()
        return ('if', cond, th, el, it.line)


# ============================================================================ LLBC signatures (exact give-backs, rule B)
# Charon 454586e9 hash-conses types, spans and other values in separate tables with overlapping ids. A type id is
# resolved through the table of payloads whose single key is a type constructor (the method of X7's
# fv_emit_gate_types.py); function spans in this LLBC are untagged values.
LLBC_TY_KEYS = {'Adt', 'TypeVar', 'Literal', 'Never', 'Ref', 'RawPtr', 'TraitType', 'DynTrait', 'FnPtr', 'FnDef',
                'PtrMetadata', 'Array', 'Slice', 'Error'}


class LLBCSigs:
    """For every function of the LLBC: its source span, the last identifier of its name, which inputs hold a
    mutable borrow, and whether its output is unit. A parameter `holds a mutable borrow` when its type contains
    `&mut` anywhere, or an ADT instantiated with a region (e.g. IterMut<'a, T>, AccountInfo<'a>, Ref<'b, T>): the
    second is an over-approximation, so that no give-back of a borrow hidden in a type is missed."""

    def __init__(self, path):
        import json
        doc = json.load(open(path))
        tr = doc.get('translated', doc)
        self.TY = {}
        stack = [doc]
        while stack:
            v = stack.pop()
            if isinstance(v, dict):
                for k, w in v.items():
                    if k in ('HashConsedValue', 'Value') and isinstance(w, list) and len(w) == 2 and isinstance(w[0], int):
                        pl = w[1]
                        if isinstance(pl, dict) and len(pl) == 1 and next(iter(pl)) in LLBC_TY_KEYS:
                            self.TY.setdefault(w[0], pl)
                    stack.append(w)
            elif isinstance(v, list):
                stack.extend(v)
        files = {}
        for f in tr.get('files', []):
            n = f['name']
            files[f['id']] = n.get('Local') or n.get('Virtual') or str(n)
        self.by_key = defaultdict(list)
        self.count = 0
        for f in tr.get('fun_decls', []):
            if not f:
                continue
            self.count += 1
            meta = f['item_meta']
            sp = meta.get('span', {})
            sp = sp.get('Untagged', sp)
            data = sp.get('data', {}) if isinstance(sp, dict) else {}
            if 'file_id' not in data:
                continue
            last = meta['name'][-1].get('Ident', [None])[0] if meta['name'] else None
            key = (files.get(data['file_id']), data['beg']['line'], data['beg']['col'], data['end']['line'],
                   data['end']['col'], last)
            gen = sp.get('generated_from_span') if isinstance(sp, dict) else None
            if isinstance(gen, dict) and 'file_id' in gen:
                # a macro-generated item: Aeneas prints the macro body's span as `Source` and this item's own span as
                # the invocation site
                key = (files.get(gen['file_id']), gen['beg']['line'], gen['beg']['col'], gen['end']['line'],
                       gen['end']['col'], last) + key[:5]
            sig = f['signature']
            ins = sig.get('inputs', [])
            self.by_key[key].append(dict(
                name=meta['name'], n_inputs=len(ins),
                mut=[i for i, t in enumerate(ins) if self.holds_mut(t)],
                ref_mut=[i for i, t in enumerate(ins) if self.holds_mut(t, adt_regions=False)],
                ret_unit=self.is_unit(sig.get('output')), ret_tuple=self.tuple_arity(sig.get('output'))))

    def res(self, t):
        seen = 0
        while isinstance(t, dict) and seen < 1000:
            seen += 1
            if 'Deduplicated' in t and len(t) == 1:
                t = self.TY.get(t['Deduplicated'])
            elif 'Value' in t and len(t) == 1 and isinstance(t['Value'], list):
                t = t['Value'][1]
            elif 'HashConsedValue' in t and len(t) == 1:
                t = t['HashConsedValue'][1]
            else:
                return t
        return t

    def holds_mut(self, t, adt_regions=True, depth=0):
        t = self.res(t)
        if not isinstance(t, dict) or depth > 200:
            return False
        if 'Ref' in t:
            r = t['Ref']
            return r[2] == 'Mut' or self.holds_mut(r[1], adt_regions, depth + 1)
        if 'Adt' in t:
            g = t['Adt'].get('generics', {})
            if adt_regions and any(r != 'Erased' and r != {'Erased': None} for r in g.get('regions', [])):
                return True
            return any(self.holds_mut(x, adt_regions, depth + 1) for x in g.get('types', []))
        if 'Array' in t:
            a = t['Array']
            return self.holds_mut(a[0] if isinstance(a, list) else a, adt_regions, depth + 1)
        if 'Slice' in t:
            a = t['Slice']
            return self.holds_mut(a[0] if isinstance(a, list) else a, adt_regions, depth + 1)
        if 'RawPtr' in t:
            return False
        return False

    @staticmethod
    def _is_tuple(a):
        return a.get('builtin') == 'Tuple' or a.get('id') == 'Tuple' or a.get('id') == {'Tuple': None}

    def tuple_arity(self, t):
        t = self.res(t)
        if isinstance(t, dict) and 'Adt' in t and self._is_tuple(t['Adt']):
            return len(t['Adt'].get('generics', {}).get('types', []))
        return None

    def is_unit(self, t):
        t = self.res(t)
        if isinstance(t, dict) and 'Adt' in t:
            a = t['Adt']
            return self._is_tuple(a) and not a.get('generics', {}).get('types')
        return False

    def lookup(self, key):
        return self.by_key.get(key, [])


DOC_RE = re.compile(r"/--\s*(?:Trait implementation: )?\[(?P<rust>.*?)\]:?(?P<kind>[^\n]*)\n(?P<rest>.*?)-/", re.S)
SRC_RE = re.compile(r"Source: '(?P<file>[^']*)', lines (?P<a>\d+):(?P<b>\d+)-(?P<c>\d+):(?P<d>\d+)")
GEN_RE = re.compile(r"generated from a macro invocation at: '(?P<file>[^']*)', lines (?P<a>\d+):(?P<b>\d+)-(?P<c>\d+):(?P<d>\d+)")


def rust_last_ident(rust):
    """The last `::` segment of a printed Rust name, outside braces and angle brackets."""
    depth, cur, segs, i = 0, '', [], 0
    while i < len(rust):
        ch = rust[i]
        if ch in '{<([':
            depth += 1
        elif ch in '}>)]':
            depth -= 1
        if depth == 0 and rust.startswith('::', i):
            segs.append(cur); cur = ''; i += 2; continue
        cur += ch
        i += 1
    segs.append(cur)
    return segs[-1]


def docstring_before(text, start):
    """The `/-- .. -/` block that ends right before the declaration keyword at `start`, with only whitespace,
    attribute blocks `@[..]` and modifiers between, or None."""
    j = text.rfind('-/', 0, start)
    if j < 0:
        return None
    between = re.sub(r'"(?:\\.|[^"\\])*"', '""', text[j + 2:start])
    if not re.fullmatch(r'\s*(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable|private|partial|public)\s+)*', between):
        return None
    i = text.rfind('/--', 0, j)
    return text[i:j + 2] if i >= 0 else None


# ============================================================================ environment of callee signatures
class Env:
    def __init__(self, args):
        self.sigs = {}         # short name -> Sig (Funs.lean and the external templates: names relative to NS)
        self.lib = {}          # full library name -> (kind, type text)
        self.libsig = {}       # cache
        self.opaque_types = set()
        self.structs = {}      # type name -> list of field types (Types.lean structures, inductive ctor args)
        self.struct_fields = {}  # type name -> {field: type}
        self.aliases = {}      # type name -> type (Types.lean @[reducible] defs)
        self.ctors = set()
        self.globals = set()
        self.ns = None
        self.parse_errors = []
        self.llbc = LLBCSigs(args.llbc) if getattr(args, 'llbc', None) else None
        self.llbc_report = []       # (kind, Lean name, detail): LLBC and Lean disagree, or no LLBC function found
        self.llbc_stats = defaultdict(int)
        self.load_lib(args.lib_types)
        for f in (args.types_external or []):
            self.load_types(f, external=True)
        for f in (args.types or []):
            self.load_types(f, external=False)
        for f in (args.funs_external or []):
            self.load_funs(f, external=True)

    def exported(self, name):
        """A class method exported to the namespace (`export Discriminant (read_discriminant)`): the unique library
        constant `Aeneas.Std.<Class>.<name>`."""
        if '.' in name or not self.lib:
            return ()
        if not hasattr(self, '_suffix'):
            self._suffix = defaultdict(list)
            for full in self.lib:
                parts = full.split('.')
                if len(parts) == 4 and full.startswith('Aeneas.Std.'):
                    self._suffix[parts[-1]].append(full)
        c = self._suffix.get(name, [])
        return tuple(c) if len(c) == 1 else ()

    def load_lib(self, path):
        for line in open(path, encoding='utf-8'):
            if not line.startswith('T\t'):
                continue
            _, name, kind, ty = line.rstrip('\n').split('\t', 3)
            self.lib[name] = (kind, ty)
            short = norm_name(name)
            self.globals.add(short)
            if kind in ('axiom', 'opaque') and re.search(r'(^|→ )(Type|Sort)( [^→]*)?$', ty.strip()):
                self.opaque_types.add(short)

    def lib_lookup(self, name):
        for cand in ('Aeneas.Std.' + name, 'Aeneas.' + name, name, 'Aeneas.Std.Result.' + name,
                     'Aeneas.Std.ControlFlow.' + name, 'Aeneas.Std.Error.' + name) + self.exported(name):
            if cand in self.lib:
                if cand not in self.libsig:
                    kind, ty = self.lib[cand]
                    try:
                        t = parse_type_text(ty)
                    except (SyntaxError, IndexError) as ex:
                        self.parse_errors.append('library type of %s: %s' % (cand, ex))
                        t = None
                    self.libsig[cand] = Sig(cand, t, kind in ('axiom', 'opaque'), 'library:' + kind) if t else None
                return self.libsig[cand]
        return None

    def load_types(self, path, external):
        text = open(path, encoding='utf-8').read()
        toks = tokenize(text)
        for kind, ctoks, cstart in split_decls(toks):
            if kind == 'meta' or not ctoks:
                continue
            name = ctoks[0].v
            if kind == 'axiom':
                self.opaque_types.add(name)
                self.globals.add(name)
            elif kind == 'structure':
                self.globals.add(name)
                # fields: lines `name : type` after `where`
                j = next((k for k, t in enumerate(ctoks) if t.v == 'where'), None)
                fields = {}
                if j is not None:
                    k = j + 1
                    while k < len(ctoks):
                        if ctoks[k].k == 'id' and k + 1 < len(ctoks) and ctoks[k + 1].v == ':':
                            fname = ctoks[k].v
                            m = k + 2
                            while m < len(ctoks) and not (ctoks[m].bol and m + 1 < len(ctoks) and ctoks[m + 1].v == ':'
                                                          and ctoks[m].k == 'id' and ctoks[m].col <= ctoks[k].col):
                                m += 1
                            try:
                                fields[fname] = parse_type_from_toks(ctoks[k + 2:m])
                            except SyntaxError as ex:
                                self.parse_errors.append('field %s.%s: %s' % (name, fname, ex))
                                fields[fname] = None
                            self.globals.add(name + '.' + fname)
                            k = m
                        else:
                            k += 1
                self.struct_fields[name] = fields
                self.structs[name] = [t for t in fields.values() if t is not None]
            elif kind == 'inductive':
                self.globals.add(name)
                args = []
                for k, t in enumerate(ctoks):
                    if t.v == '|' and k + 1 < len(ctoks):
                        cname = ctoks[k + 1].v
                        self.ctors.add(name + '.' + cname)
                        self.globals.add(name + '.' + cname)
                # constructor argument types: `(x : T)` groups between `|` and `:`
                k = 0
                while k < len(ctoks):
                    if ctoks[k].v == '(':
                        depth, m, colon = 0, k, None
                        while m < len(ctoks):
                            depth += ctoks[m].v == '('
                            depth -= ctoks[m].v == ')'
                            if ctoks[m].v == ':' and depth == 1 and colon is None:
                                colon = m
                            if depth == 0:
                                break
                            m += 1
                        if colon is not None:
                            try:
                                args.append(parse_type_from_toks(ctoks[colon + 1:m]))
                            except SyntaxError:
                                pass
                        k = m + 1
                    else:
                        k += 1
                self.structs[name] = args
            elif kind == 'def':
                nm, binders, tytoks, body = split_header(ctoks)
                self.globals.add(nm)
                if body and not binders:
                    try:
                        self.aliases[nm] = parse_type_from_toks(body)
                    except SyntaxError:
                        pass

    def load_funs(self, path, external):
        text = open(path, encoding='utf-8').read()
        toks = tokenize(text)
        decls = []
        for kind, ctoks, cstart in split_decls(toks):
            if kind == 'meta':
                if ctoks and ctoks[0].v == 'namespace' and len(ctoks) > 1:
                    self.ns = ctoks[1].v
                continue
            if kind not in ('def', 'axiom', 'impl_def', 'abbrev', 'opaque') or not ctoks:
                continue
            nm, binders, tytoks, body = split_header(ctoks)
            try:
                ty, parts = binders_to_type(binders, tytoks)
            except SyntaxError as ex:
                self.parse_errors.append('signature of %s (%s): %s' % (nm, path, ex))
                ty, parts = None, []
            self.globals.add(nm)
            if ty is not None:
                self.sigs[nm] = Sig(nm, ty, kind in ('axiom', 'opaque'), ('external' if external else 'funs') + ':' + kind)
                self.attach_llbc(self.sigs[nm], text, cstart, nm)
            decls.append((kind, nm, parts, ty, body, ctoks[0].line))
        return decls

    def attach_llbc(self, sig, text, cstart, nm):
        """Find the callee's LLBC function through the docstring Aeneas writes before every definition and axiom
        (Rust name and source span), and record which explicit Lean parameters hold a mutable borrow."""
        if self.llbc is None or sig is None:
            return
        doc = docstring_before(text, cstart)
        if doc is None:
            self.llbc_stats['Lean declarations without a docstring'] += 1
            return
        i = doc.find('[')
        depth, j = 0, i
        while j < len(doc):
            depth += doc[j] == '['
            depth -= doc[j] == ']'
            if depth == 0:
                break
            j += 1
        rust = doc[i + 1:j]
        if doc[3:i].strip().startswith('Trait implementation'):
            self.llbc_stats['trait implementation blocks (instances, not functions)'] += 1
            return
        nl = doc.find('\n', j)
        head = doc[j + 1:nl if nl >= 0 else len(doc)]
        if 'loop' in head:
            sig.llbc = 'loop'
            self.llbc_stats['Lean loop functions (no LLBC function: the type rule applies)'] += 1
            return
        m = SRC_RE.search(doc)
        if not m:
            self.llbc_report.append(('no source span in the docstring', nm, rust))
            return
        key = (m.group('file'), int(m.group('a')), int(m.group('b')), int(m.group('c')), int(m.group('d')),
               rust_last_ident(rust))
        mg = GEN_RE.search(doc)
        if mg:
            key = key + (mg.group('file'), int(mg.group('a')), int(mg.group('b')), int(mg.group('c')), int(mg.group('d')))
        cands = self.llbc.lookup(key)
        if len(cands) != 1:
            self.llbc_report.append(('%d LLBC functions at the docstring span and name' % len(cands), nm,
                                     '%s @ %s %s:%s-%s:%s' % ((rust,) + key[:5])))
            return
        f = cands[0]
        k, n = f['n_inputs'], len(sig.params)
        if n < k:
            self.llbc_report.append(('the Lean definition has fewer explicit parameters (%d) than the LLBC inputs '
                                     '(%d)' % (n, k), nm, rust))
            return
        off = n - k
        sig.llbc = dict(mut=set(off + x for x in f['mut']), ref_mut=set(off + x for x in f['ref_mut']),
                        ret_unit=f['ret_unit'], ret_tuple=f['ret_tuple'], rust=rust)
        self.llbc_stats['Lean declarations matched to their LLBC function'] += 1

    def is_ctor(self, name):
        """A pattern identifier is a constructor only if it names one; otherwise it binds a variable."""
        if name in self.ctors:
            return True
        for cand in ('Aeneas.Std.' + name, 'Aeneas.' + name, name):
            if cand in self.lib and self.lib[cand][0] == 'ctor':
                return True
        return False

    def callee(self, name):
        if name in self.sigs:
            return self.sigs[name]
        return self.lib_lookup(name)

    def is_global(self, name):
        if name in self.globals or name in self.sigs:
            return True
        if self.lib_lookup(name) is not None:
            return True
        for cand in ('Aeneas.Std.' + name, 'Aeneas.' + name, name):
            if cand in self.lib:
                return True
        # a prefix that is a library namespace or a constructor of a known inductive
        base = name.rsplit('.', 1)[0] if '.' in name else None
        return base is not None and (base in self.globals or base in self.structs)

    def expand(self, ty):
        if ty is not None and ty[0] == 'name' and ty[1] in self.aliases:
            return self.aliases[ty[1]]
        return ty

    def contains_opaque(self, ty, seen=None):
        seen = set() if seen is None else seen
        for n in type_names(ty):
            if n in seen:
                continue
            seen.add(n)
            if n in self.opaque_types:
                return n
            if n in self.structs:
                for ft in self.structs[n]:
                    r = self.contains_opaque(ft, seen)
                    if r:
                        return r
            if n in self.aliases:
                r = self.contains_opaque(self.aliases[n], seen)
                if r:
                    return r
        return None


# ============================================================================ analysis of one definition
LEAN_BUILTINS = {'none', 'some', 'true', 'false', 'Unit', 'unit', 'id', 'Option', 'Prod', 'Bool', 'Nat', 'Int',
                 'String', 'List', 'Array', 'Fin', 'And', 'Or', 'Not', 'Eq', 'Ne', 'decide', 'not', 'max', 'min',
                 'Function.comp', 'Nat.succ', 'Prod.fst', 'Prod.snd', 'Sum', 'Except', 'pure', 'bind', 'Type',
                 'sorry'}
FAIL_HEADS = {'fail', 'Result.fail', '.fail', 'div', 'Result.div'}


class Binding:
    __slots__ = ('bid', 'name', 'ty', 'kind', 'line', 'order')

    def __init__(self, bid, name, ty, kind, line, order):
        self.bid, self.name, self.ty, self.kind, self.line, self.order = bid, name, ty, kind, line, order


class Analyzer:
    """Pass 1 (walk): binding ids, types, the alias graph, the calls that give back into their arguments, and the
    drop candidates. Pass 2 (evaluate): the rules A, B, U on the candidates."""

    def __init__(self, env, decl_name, params, line):
        self.env, self.decl, self.line0 = env, decl_name, line
        self.binds = []
        self.uses = defaultdict(list)
        self.edges = defaultdict(set)
        self.hits, self.excused = [], []
        self.unresolved = []
        self.stats = defaultdict(int)
        self.order = 0
        self.params = params
        self.writes = []         # (order, set of bids given back into)
        self.cands = []
        self._pat_bid, self._var_bid, self._sub_cache, self._site_range = {}, {}, {}, {}
        self.cur = -1

    # ------------------------------------------------------------ bindings
    def new(self, name, ty, kind, line):
        b = Binding(len(self.binds), name, ty, kind, line, self.order)
        self.order += 1
        self.binds.append(b)
        return b.bid

    def link(self, a, bs):
        for b in bs:
            if b != a:
                self.edges[a].add(b)
                self.edges[b].add(a)

    def resolve_var(self, name, scope, tok):
        root = name.split('.')[0]
        if root in scope:
            return scope[root]
        if name.startswith('.') or name == '_':
            return None
        if self.env.is_global(name) or name in LEAN_BUILTINS or root in LEAN_BUILTINS:
            return None
        self.unresolved.append((name, tok.line if tok else 0))
        return None

    def bind_pattern(self, pat, scope, kind, line):
        k = pat[0]
        if k == 'pvar' or (k == 'pctor' and not pat[2] and not Parser.is_ctor_name(pat[1])
                           and not self.env.is_ctor(pat[1])):
            bid = self.new(pat[1], None, kind, line)
            scope[pat[1]] = bid
            self._pat_bid[id(pat)] = bid
        elif k == 'ptuple':
            for p in pat[1]:
                self.bind_pattern(p, scope, kind, line)
        elif k == 'pctor':
            for p in pat[2]:
                self.bind_pattern(p, scope, kind, line)

    def pattern_bids(self, pat):
        out = []
        if id(pat) in self._pat_bid:
            out.append(self._pat_bid[id(pat)])
        if pat[0] == 'ptuple':
            for p in pat[1]:
                out += self.pattern_bids(p)
        elif pat[0] == 'pctor':
            for p in pat[2]:
                out += self.pattern_bids(p)
        return out

    # ------------------------------------------------------------ lexical resolution (binding ids for every use)
    def resolve(self, e, scope):
        k = e[0]
        if k == 'var':
            bid = self.resolve_var(e[1], scope, e[2])
            if bid is not None:
                self._var_bid[id(e)] = bid
                self.uses[bid].append(e[2].line)
        elif k == 'app':
            self.resolve(e[1], scope)
            for a in e[2]:
                self.resolve(a, scope)
        elif k in ('ops', 'tuple', 'array'):
            for a in e[1]:
                self.resolve(a, scope)
        elif k == 'proj':
            self.resolve(e[1], scope)
        elif k == 'struct':
            if e[1] is not None:
                self.resolve(e[1], scope)
            for _, v in e[2]:
                self.resolve(v, scope)
        elif k == 'fun':
            sc = dict(scope)
            for p in e[1]:
                self.bind_pattern(p, sc, 'lambda', 0)
            self.resolve(e[2], sc)
        elif k == 'block':
            sc = dict(scope)
            for it in e[1]:
                if it[0] == 'let':
                    self.resolve(it[2], sc)
                    start = self.order
                    self.bind_pattern(it[1], sc, 'let', it[4])
                    self._site_range[id(it)] = (start, self.order)
                else:
                    self.resolve(it[1], sc)
            self.resolve(e[2], sc)
        elif k == 'match':
            for s in e[1]:
                self.resolve(s, scope)
            for pats, body, line in e[2]:
                sc = dict(scope)
                for p in pats:
                    self.bind_pattern(p, sc, 'match', line)
                self.resolve(body, sc)
        elif k == 'if':
            for x in e[1:4]:
                self.resolve(x, scope)

    def subtree_uses(self, e):
        key = id(e)
        r = self._sub_cache.get(key)
        if r is not None:
            return r
        res = set()
        k = e[0]
        if k == 'var':
            b = self._var_bid.get(key)
            if b is not None:
                res.add(b)
        elif k == 'app':
            res |= self.subtree_uses(e[1])
            for a in e[2]:
                res |= self.subtree_uses(a)
        elif k in ('ops', 'tuple', 'array'):
            for a in e[1]:
                res |= self.subtree_uses(a)
        elif k == 'proj':
            res |= self.subtree_uses(e[1])
        elif k == 'struct':
            if e[1] is not None:
                res |= self.subtree_uses(e[1])
            for _, v in e[2]:
                res |= self.subtree_uses(v)
        elif k == 'fun':
            res |= self.subtree_uses(e[2])
        elif k == 'block':
            for it in e[1]:
                res |= self.subtree_uses(it[2] if it[0] == 'let' else it[1])
            res |= self.subtree_uses(e[2])
        elif k == 'match':
            for s in e[1]:
                res |= self.subtree_uses(s)
            for _, body, _ in e[2]:
                res |= self.subtree_uses(body)
        elif k == 'if':
            for x in e[1:4]:
                res |= self.subtree_uses(x)
        self._sub_cache[key] = res
        return res

    def cont_uses(self, items, k, final):
        res = set()
        for it in items[k:]:
            res |= self.subtree_uses(it[2] if it[0] == 'let' else it[1])
        return res | self.subtree_uses(final)

    # ------------------------------------------------------------ path summaries
    # The set of (drop used, R used) pairs over the paths through an expression that can return ok (a path that
    # ends in an explicit `fail` is not one). Sequencing ORs the pairs, branching unions the sets. A let right-hand
    # side that branches (match / if / block) is followed branch by branch.
    # Third bit (escape): the path hands a value of the set F on, through its final expression (the value the
    # definition returns on that path) or as an argument of a local function (a backward function) applied on it.
    @staticmethod
    def _seq(A, B):
        return set((a0 or b0, a1 or b1, a2 or b2) for a0, a1, a2 in A for b0, b1, b2 in B)

    def local_apps(self, e, out):
        k = e[0]
        if k == 'app':
            if e[1][0] == 'var' and id(e[1]) in self._var_bid and '.' not in e[1][1]:
                u = set()
                for a in e[2]:
                    u |= self.subtree_uses(a)
                out.append(u)
            self.local_apps(e[1], out)
            for a in e[2]:
                self.local_apps(a, out)
        elif k in ('ops', 'tuple', 'array'):
            for a in e[1]:
                self.local_apps(a, out)
        elif k == 'proj':
            self.local_apps(e[1], out)
        elif k == 'struct':
            if e[1] is not None:
                self.local_apps(e[1], out)
            for _, v in e[2]:
                self.local_apps(v, out)
        elif k == 'fun':
            self.local_apps(e[2], out)
        elif k == 'block':
            for it in e[1]:
                self.local_apps(it[2] if it[0] == 'let' else it[1], out)
            self.local_apps(e[2], out)
        elif k == 'match':
            for x in e[1]:
                self.local_apps(x, out)
            for _, b, _ in e[2]:
                self.local_apps(b, out)
        elif k == 'if':
            for x in e[1:4]:
                self.local_apps(x, out)
        return out

    def esc_mid(self, e, F):
        return bool(F) and any(u & F for u in self.local_apps(e, []))

    def paths(self, e, drop, R, F=frozenset(), leaf=True):
        if self.is_fail(e):
            return set()
        k = e[0]
        if k == 'block':
            return self.seq_paths(e[1], 0, e[2], drop, R, F, leaf)
        if k == 'match':
            u = set()
            for x in e[1]:
                u |= self.subtree_uses(x)
            res = set()
            for _, body, _ in e[2]:
                res |= self.paths(body, drop, R, F, leaf)
            return self._seq({(drop in u, bool(u & R), False)}, res)
        if k == 'if':
            u = self.subtree_uses(e[1])
            return self._seq({(drop in u, bool(u & R), False)},
                             self.paths(e[2], drop, R, F, leaf) | self.paths(e[3], drop, R, F, leaf))
        u = self.subtree_uses(e)
        esc = (leaf and bool(u & F)) or self.esc_mid(e, F)
        return {(drop in u, bool(u & R), esc)}

    def seq_paths(self, items, k, final, drop, R, F=frozenset(), leaf=True):
        acc = {(False, False, False)}
        for it in items[k:]:
            acc = self._seq(acc, self.paths(it[2] if it[0] == 'let' else it[1], drop, R, F, False))
            if not acc:
                return acc
        return self._seq(acc, self.paths(final, drop, R, F, leaf))

    # ------------------------------------------------------------ must-use on every path that returns ok
    @staticmethod
    def is_fail(e):
        if e[0] == 'app' and e[1][0] == 'var' and e[1][1] in FAIL_HEADS:
            return True
        return e[0] == 'var' and e[1] in FAIL_HEADS

    def must_use(self, bid, items, k, final):
        for it in items[k:]:
            if bid in self.subtree_uses(it[2] if it[0] == 'let' else it[1]):
                return True
        return self.must_use_expr(bid, final)

    def must_use_expr(self, bid, e):
        if self.is_fail(e):
            return True
        k = e[0]
        if k == 'block':
            return self.must_use(bid, e[1], 0, e[2])
        if k == 'match':
            if any(bid in self.subtree_uses(s) for s in e[1]):
                return True
            return all(self.must_use_expr(bid, body) for _, body, _ in e[2])
        if k == 'if':
            if bid in self.subtree_uses(e[1]):
                return True
            return self.must_use_expr(bid, e[2]) and self.must_use_expr(bid, e[3])
        return bid in self.subtree_uses(e)

    # ------------------------------------------------------------ types
    def type_of(self, e, scope):
        k = e[0]
        if k == 'var':
            parts = e[1].split('.')
            if parts[0] in scope:
                ty = self.binds[scope[parts[0]]].ty
                for f in parts[1:]:
                    ty = self.field_type(ty, f)
                return ty
            sig = self.env.callee(e[1])
            if sig is not None and not sig.params:
                return sig.result
            return None
        if k == 'tuple':
            ts = [self.type_of(x, scope) for x in e[1]]
            if any(t is None for t in ts):
                return None
            res = ts[-1]
            for t in reversed(ts[:-1]):
                res = ('prod', t, res)
            return res
        if k == 'lit':
            return ('unit',) if e[1] == '()' else None
        if k == 'proj':
            return self.field_type(self.type_of(e[1], scope), e[2])
        return None

    def field_type(self, ty, f):
        ty = self.env.expand(ty)
        if ty is None:
            return None
        if f.isdigit() and ty[0] == 'prod':
            return [ty[1], ty[2]][int(f) - 1] if int(f) in (1, 2) else None
        if ty[0] in ('name', 'app'):
            head = norm_name(ty[1])
            fs = self.env.struct_fields.get(head)
            if fs and f in fs:
                return fs[f]
            sig = self.env.lib_lookup(head + '.' + f)
            if sig is not None and sig.params:
                return sig.result
        return None

    def call_of(self, e, scope):
        """(callee name, Sig or None, [args], local root bid or None, lifted) or None."""
        lifted = False
        if e[0] == 'app' and e[1][0] == 'var' and e[1][1] == 'lift' and len(e[2]) == 1:
            e, lifted = e[2][0], True
        if e[0] == 'app' and e[1][0] == 'var':
            name, args = e[1][1], e[2]
        elif e[0] == 'var':
            name, args = e[1], []
        else:
            return None
        parts = name.split('.')
        if parts[0] in scope:
            bid = scope[parts[0]]
            if len(parts) == 1:
                if not args:
                    return None   # a local named on its own is a value, not a call
                return ('<local>', None, args, bid, lifted)
            ty = self.binds[bid].ty
            for f in parts[1:-1]:
                ty = self.field_type(ty, f)
            ty = self.env.expand(ty)
            if ty is not None and ty[0] in ('name', 'app'):
                head = norm_name(ty[1])
                sig = self.env.lib_lookup(head + '.' + parts[-1])
                if sig is not None:
                    s = Sig(name, None, False, 'field:' + sig.src)
                    s.params, s.implicit, s.result = sig.params[1:], sig.implicit, sig.result
                    return (name, s, args, bid, lifted)
                ft = self.env.struct_fields.get(head, {}).get(parts[-1])
                if ft is not None:
                    return (name, Sig(name, ft, False, 'field'), args, bid, lifted)
            return (name, None, args, bid, lifted)
        return (name, self.env.callee(name), args, None, lifted)

    def substitution(self, sig, args, scope):
        """The callee's type variables instantiated from the known argument types; a type variable that stays
        unknown becomes a placeholder private to this call (it can equal only itself)."""
        if sig is None or not sig.tvars:
            return {}
        sub = {}
        for pt, a in zip(sig.params, args):
            unify(pt, self.env.expand(self.type_of(a, scope)), sig.tvars, sub)
        for v in sig.tvars:
            sub.setdefault(v, ('other', 'type variable %s of %s' % (v, sig.name)))
        return sub

    def instantiate(self, sig, args, scope, rty):
        return subst(rty, self.substitution(sig, args, scope))

    @staticmethod
    def result_after(sig, nargs):
        if sig is None:
            return None
        if nargs == len(sig.params):
            return sig.result
        if nargs < len(sig.params):
            res = sig.result
            for p in reversed(sig.params[nargs:]):
                res = ('arrow', p, res, 'explicit')
            return res
        res = sig.result
        for _ in range(nargs - len(sig.params)):
            if res is None or res[0] != 'arrow':
                return None
            res = res[2]
        return res

    def align(self, pat, ty, out, path='', unaligned=False):
        k = pat[0]
        if k == 'ptuple':
            ps = pat[1]
            cur = self.env.expand(ty)
            for idx, p in enumerate(ps):
                sub = path + '.%d' % (idx + 1)
                if idx == len(ps) - 1:
                    self.align(p, cur, out, sub, unaligned)
                elif cur is not None and cur[0] == 'prod':
                    self.align(p, cur[1], out, sub, unaligned)
                    cur = self.env.expand(cur[2])
                else:
                    unaligned = True
                    self.align(p, None, out, sub, True)
                    cur = None
            return
        if k == 'pctor' and pat[2]:
            for idx, p in enumerate(pat[2]):
                self.align(p, None, out, path + '.%s#%d' % (pat[1], idx + 1), unaligned)
            return
        out.append((pat, ty, path or '.', unaligned))

    def infer(self, e, scope, mon):
        k = e[0]
        if k in ('var', 'tuple', 'lit', 'proj'):
            return self.type_of(e, scope)
        if k == 'app':
            if e[1][0] == 'var' and e[1][1] == 'ok' and len(e[2]) == 1:
                return self.infer(e[2][0], scope, False)
            call = self.call_of(e, scope)
            if call is None or call[0] == '<local>':
                return None
            rty = self.instantiate(call[1], call[2], scope, self.result_after(call[1], len(call[2])))
            if mon and not call[4]:
                rty, ok = strip_result(rty)
                return rty if ok else None
            return rty
        if k == 'match':
            for _, body, _ in e[2]:
                t = self.infer_leaf(body, scope)
                if t is not None:
                    return t
            return None
        if k == 'if':
            return self.infer_leaf(e[2], scope) or self.infer_leaf(e[3], scope)
        return None

    def infer_leaf(self, e, scope):
        if e[0] == 'app' and e[1][0] == 'var' and e[1][1] == 'ok' and len(e[2]) == 1:
            return self.type_of(e[2][0], scope)
        return None

    # ------------------------------------------------------------ pass 1
    def run(self, body):
        scope = {}
        pbids = []
        for name, ty in self.params:
            bid = self.new(name, ty, 'param', self.line0)
            scope[name] = bid
            pbids.append(bid)
        self.resolve(body, scope)
        self.walk(body, scope)
        for bid in pbids:
            b = self.binds[bid]
            if has_back(self.env.expand(b.ty)):
                self.stats['backward-function parameters'] += 1
                if any(not du for du, _, _ in self.paths(body, bid, frozenset())):
                    self.hit('A', b.line, '<parameter>', 'parameter %s : %s' % (b.name, tstr(b.ty)),
                             'a backward-function parameter is not used on every ok path', '', '')
        self.evaluate()

    def walk(self, e, scope):
        k = e[0]
        if k in ('var', 'lit'):
            return
        if k == 'app':
            self.nested_write(e, scope)
            self.walk(e[1], scope)
            for a in e[2]:
                self.walk(a, scope)
            return
        if k in ('ops', 'tuple', 'array'):
            for a in e[1]:
                self.walk(a, scope)
            return
        if k == 'proj':
            self.walk(e[1], scope)
            return
        if k == 'struct':
            if e[1] is not None:
                self.walk(e[1], scope)
                self.writes.append((self.cur, set(self.subtree_uses(e[1])), 'struct'))   # `{ v with .. }` rebuilds v
            for _, v in e[2]:
                self.walk(v, scope)
            return
        if k == 'fun':
            sc = dict(scope)
            for p in e[1]:
                for bid in self.pattern_bids(p):
                    sc[self.binds[bid].name] = bid
            self.walk(e[2], sc)
            return
        if k == 'match':
            for s in e[1]:
                self.walk(s, scope)
            sfv = set()
            for s in e[1]:
                sfv |= self.subtree_uses(s)
            stys = [self.type_of(s, scope) for s in e[1]]
            for pats, body, line in e[2]:
                sc = dict(scope)
                for p, sty in zip(pats, stys):
                    self.match_pattern_types(p, sty, line)
                    for bid in self.pattern_bids(p):
                        sc[self.binds[bid].name] = bid
                        self.link(bid, sfv)
                self.walk(body, sc)
            return
        if k == 'if':
            for x in e[1:4]:
                self.walk(x, scope)
            return
        if k == 'block':
            sc = dict(scope)
            items, final = e[1], e[2]
            for idx, it in enumerate(items):
                if it[0] == 'stmt':
                    self.walk(it[1], sc)
                    continue
                _, pat, rhs, mon, line = it
                start, end = self._site_range[id(it)]
                self.cur = start - 0.5
                self.walk(rhs, sc)
                self.binding_site(pat, rhs, mon, line, sc, items, idx + 1, final, start, end)
                self.cur = start + 0.25
                for bid in self.pattern_bids(pat):
                    sc[self.binds[bid].name] = bid
            self.walk(final, sc)
            return
        raise AssertionError(k)

    def nested_write(self, e, scope):
        """A call in any position whose result gives back into an argument: a write into that argument."""
        call = self.call_of(e, scope)
        if call is None or call[1] is None or call[0] == '<local>' or self.not_a_call(call[0]):
            return
        sig, args = call[1], call[2]
        if len(args) != len(sig.params):
            return
        inner, _ = strip_result(sig.result)
        ptypes = [tnorm(self.env.expand(t)) for t in sig.params]
        comps = prod_leaves(self.env.expand(inner))
        if any(is_back(c) for c in comps):
            gb = set()
            for c in comps:
                if is_back(c):
                    for i in range(len(args)):
                        gb |= self.subtree_uses(args[i])
            self.writes.append((self.cur, gb, 'back'))
        else:
            for c in comps:
                if c is not None and tnorm(self.env.expand(c)) in ptypes:
                    for i, pt in enumerate(ptypes):
                        if pt == tnorm(self.env.expand(c)):
                            kind = 'value-opaque' if self.env.contains_opaque(self.env.expand(c)) else 'value'
                            self.writes.append((self.cur, set(self.subtree_uses(args[i])), kind))

    def not_a_call(self, name):
        """Monadic return and lifting, failure, and constructors are not calls of Rust functions."""
        if name in ('ok', 'lift', 'fail', 'pure', 'Result.ok', 'Result.fail', 'div') or name in LEAN_BUILTINS:
            return True
        return self.env.is_ctor(name)

    def match_pattern_types(self, pat, sty, line):
        if pat[0] != 'pctor':
            return
        sty = self.env.expand(sty)
        ptys = None
        if sty is not None and sty[0] == 'app':
            h = norm_name(sty[1])
            if h == 'Option' and pat[1] == 'some':
                ptys = [sty[2][0]]
            elif h == 'core.result.Result' and pat[1].endswith('.Ok'):
                ptys = [sty[2][0]]
            elif h == 'core.result.Result' and pat[1].endswith('.Err') and len(sty[2]) > 1:
                ptys = [sty[2][1]]
            elif h == 'core.ops.control_flow.ControlFlow' and len(sty[2]) == 2 and pat[1].endswith('.Continue'):
                ptys = [sty[2][1]]
            elif h == 'core.ops.control_flow.ControlFlow' and len(sty[2]) == 2 and pat[1].endswith('.Break'):
                ptys = [sty[2][0]]
        for idx, p in enumerate(pat[2]):
            pty = ptys[idx] if ptys and idx < len(ptys) else None
            if p[0] == 'pwild':
                if pty is None:
                    self.stats['match payloads dropped, type not established (counted, not flagged)'] += 1
                elif has_back(self.env.expand(pty)):
                    self.hit('A', line, '<match>', 'payload of %s : %s' % (pat[1], tstr(pty)),
                             'a match drops a payload that carries a backward function', '', '')
            elif id(p) in self._pat_bid:
                self.binds[self._pat_bid[id(p)]].ty = pty

    def binding_site(self, pat, rhs, mon, line, scope, items, k, final, site_order, site_end):
        self.stats['binding sites'] += 1
        call = self.call_of(rhs, scope)
        argfv, sig, callee, rty = [], None, '<expr>', None
        if call is not None:
            callee, sig, args, lroot, lifted = call
            argfv = [self.subtree_uses(a) for a in args]
            if callee == '<local>':
                rty = self.binds[lroot].ty
                for _ in args:
                    rty = rty[2] if rty is not None and rty[0] == 'arrow' else None
                callee = self.binds[lroot].name + ' (local function)'
            else:
                rty = self.instantiate(sig, args, scope, self.result_after(sig, len(args)))
                if sig is None:
                    callee = callee + ' (type unknown)'
            if mon and not lifted:
                rty, ok = strip_result(rty)
                if not ok:
                    rty = None
        else:
            rty = self.infer(rhs, scope, mon)
        leaves = []
        self.align(pat, rty, leaves)
        rhs_fv = self.subtree_uses(rhs)
        for p, ty, path, un in leaves:
            if id(p) in self._pat_bid:
                self.binds[self._pat_bid[id(p)]].ty = None if un else ty
        sub = self.substitution(sig, call[2], scope) if (call is not None and sig is not None) else {}
        ptypes = [tnorm(self.env.expand(subst(t, sub))) for t in (sig.params if sig is not None else [])]
        real_call = call is not None and sig is not None and not callee.endswith('(local function)')
        comps = []
        for p, ty, path, un in leaves:
            ety = self.env.expand(ty)
            if un or ty is None:
                cls = 'UNKNOWN'
            elif has_back(ety):
                cls = 'FUN'
            elif real_call and tnorm(ety) in ptypes:
                cls = 'PARAMTYPE'
            else:
                cls = 'VALUE'
            comps.append((p, ty, path, un, cls))

        # Exact give-backs from the LLBC signature (rule B): a component is a give-back only if the callee has a
        # parameter holding a mutable borrow and the component is in a give-back position of the result (every
        # component when the Rust function returns unit; otherwise every component after the first). Its targets
        # are the parameters holding a mutable borrow whose Lean type it carries. A component in the return
        # position, or of a callee without such a parameter, is a returned value and cannot carry a lost write.
        L = sig.llbc if (real_call and sig is not None and isinstance(sig.llbc, dict)) else None
        ovr = {}
        if L is not None:
            mutp = set(i for i in L['mut'] if i < len(ptypes))
            # which top-level positions of the Lean result are give-backs: all when the Rust function returns
            # unit; otherwise none when the result is the return value alone (not a product, or exactly the
            # Rust return tuple), else every position after the first
            Rr = self.env.expand(rty)
            if not mutp:
                gb_from = None
            elif L['ret_unit']:
                gb_from = 1
            elif Rr is None or Rr[0] != 'prod':
                gb_from = None
            elif L['ret_tuple'] is not None and len(prod_leaves(Rr)) == L['ret_tuple'] and not (
                    self.env.expand(Rr[1]) is not None and self.env.expand(Rr[1])[0] == 'prod'):
                gb_from = None
            else:
                gb_from = 2
            new = []
            for p, ty, path, un, cls in comps:
                if cls in ('PARAMTYPE', 'VALUE'):
                    top = path.split('.')[1] if path != '.' else ''
                    pos = int(top) if top.isdigit() else None
                    is_gb = gb_from is not None and (pos is None or pos >= gb_from)
                    if is_gb:
                        leaves_t = set(tnorm(self.env.expand(x)) for x in prod_leaves(self.env.expand(ty)))
                        leaves_t.add(tnorm(self.env.expand(ty)))
                        tg = sorted(i for i in mutp if ptypes[i] in leaves_t and i < len(argfv))
                        if not tg:
                            self.env.llbc_report.append(('a give-back position of the result has no parameter '
                                                         'holding a mutable borrow of its type', self.decl,
                                                         'line %d %s component %s : %s' % (line, callee, path, tstr(ty))))
                            tg = sorted(i for i in mutp if i < len(argfv))
                        ovr[id(p)] = tg
                        cls = 'PARAMTYPE'
                        self.stats['components classified by the LLBC: give-back of a mutable-borrow parameter'] += 1
                    else:
                        if cls == 'PARAMTYPE':
                            self.stats['components of a parameter type that the LLBC shows are returned values'] += 1
                        cls = 'VALUE'
                elif cls == 'FUN' and not mutp:
                    self.env.llbc_report.append(('a backward function in the result, but no parameter holds a '
                                                 'mutable borrow', self.decl, 'line %d %s component %s' % (line, callee, path)))
                new.append((p, ty, path, un, cls))
            comps = new
        elif real_call and any(c[4] == 'PARAMTYPE' for c in comps):
            self.stats['call sites typed by the type rule only (no LLBC function: loop, library or primitive)'] += 1

        def targets_of(cls, ty, p=None):
            if not real_call:
                return []
            if p is not None and id(p) in ovr:
                return ovr[id(p)]
            if cls == 'PARAMTYPE':
                return [i for i, pt in enumerate(ptypes) if pt == tnorm(self.env.expand(ty)) and i < len(argfv)]
            if cls == 'FUN':
                tg = set()
                for fl in prod_leaves(self.env.expand(ty)):
                    if not is_back(fl):
                        continue
                    for c in prod_leaves(self.env.expand(fun_codomain(fl))):
                        for i, pt in enumerate(ptypes):
                            if i < len(argfv) and pt == tnorm(self.env.expand(c)):
                                tg.add(i)
                if L is not None and tg and not (tg & L['mut']):
                    self.env.llbc_report.append(('a backward function gives back into a parameter that holds no '
                                                 'mutable borrow', self.decl, 'line %d %s' % (line, callee)))
                elif L is not None:
                    tg &= L['mut']
                return sorted(tg)
            return []

        all_args = set().union(*argfv) if argfv else set()
        borrow_call = any(c[4] == 'FUN' for c in comps)
        fun_targets = set()
        for c in comps:
            if c[4] == 'FUN':
                fun_targets |= set(targets_of('FUN', c[1], c[0]))
        # the forward borrows of a call that returns backward functions (its non-function components), for the
        # escape test of a dropped backward function
        site_fwd = set(self._pat_bid[id(c[0])] for c in comps if id(c[0]) in self._pat_bid and c[4] != 'FUN') \
            if borrow_call else set()
        for p, ty, path, un, cls in comps:
            bid = self._pat_bid.get(id(p))
            if bid is None:
                continue
            if not real_call or cls == 'UNKNOWN':
                self.link(bid, rhs_fv)
            elif borrow_call:
                self.link(bid, set().union(*[argfv[i] for i in fun_targets]) if fun_targets else all_args)
            elif cls == 'PARAMTYPE':
                tg = targets_of('PARAMTYPE', ty, p)
                self.link(bid, set().union(*[argfv[i] for i in tg]) if tg else set())
        # calls that give back into their arguments
        if real_call and not self.not_a_call(callee):
            for c in comps:
                if c[4] == 'PARAMTYPE':
                    kind = 'value-opaque' if self.env.contains_opaque(self.env.expand(c[1])) else 'value'
                    for i in targets_of('PARAMTYPE', c[1], c[0]):
                        self.writes.append((site_order, set(argfv[i]), kind))
                elif c[4] == 'FUN':
                    tg = targets_of('FUN', c[1], c[0])
                    gb = set()
                    for i in (tg if tg else range(len(argfv))):
                        gb |= argfv[i]
                    self.writes.append((site_order, gb, 'back'))
        if borrow_call:
            self.stats['binding sites with a backward-function component'] += 1
        # the result of applying a backward function is the rebuilt target: dropping it while the target (what the
        # backward function was linked to) is used afterwards loses the write (rule A, applied result)
        if call is not None and callee.endswith('(local function)') and is_back(self.env.expand(self.binds[call[3]].ty)):
            for p, ty, path, un, cls in comps:
                if p[0] == 'pwild' or (id(p) in self._pat_bid and not self.uses[self._pat_bid[id(p)]]):
                    how = 'bound to _' if p[0] == 'pwild' else 'bound to %s, never used' % p[1]
                    self.cands.append(dict(rule='A', line=line, callee=callee, path=path, ty=ty,
                                           how=how + ' (result of a backward-function application)',
                                           site_order=site_order, site_end=site_end, dropped=self._pat_bid.get(id(p)),
                                           targets={call[3]}, tg_found=True, siblings=set(), F0=set(),
                                           scope=(items, k, final), rty=rty, un=un, call=True, sig=True))
            return
        # drop candidates
        for p, ty, path, un, cls in comps:
            if p[0] == 'pwild':
                how = 'bound to _'
            elif id(p) in self._pat_bid:
                bid = self._pat_bid[id(p)]
                if cls == 'FUN':
                    if all(du for du, _, _ in self.seq_paths(items, k, final, bid, frozenset())):
                        continue
                    how = ('bound to %s, not used on every ok path' % p[1]) if self.uses[bid] else \
                        ('bound to %s, never used' % p[1])
                elif not self.uses[bid]:
                    how = 'bound to %s, never used' % p[1]
                else:
                    continue
            else:
                continue
            if cls == 'VALUE':
                self.stats['dropped components that are plain values by type'] += 1
                continue
            cand = dict(rule={'FUN': 'A', 'PARAMTYPE': 'B', 'UNKNOWN': 'U'}[cls], line=line, callee=callee,
                        path=path, ty=ty, how=how, site_order=site_order, site_end=site_end,
                        dropped=self._pat_bid.get(id(p)),
                        targets=None, scope=(items, k, final), rty=rty, un=un, call=call is not None,
                        sig=sig is not None)
            if cls == 'PARAMTYPE':
                self.stats['B candidates decided by the LLBC' if L is not None else
                           'B candidates decided by the type rule (no LLBC function: loop, library or primitive)'] += 1
            if cls in ('FUN', 'PARAMTYPE'):
                tg = targets_of(cls, ty, p)
                cand['targets'] = set().union(*[argfv[i] for i in tg]) if tg else set()
                cand['tg_found'] = bool(tg)
                # the other give-backs of this call into the same arguments (new versions of the target)
                sib = set()
                for c2 in comps:
                    b2 = self._pat_bid.get(id(c2[0]))
                    if b2 is None or c2[0] is p or c2[4] not in ('FUN', 'PARAMTYPE'):
                        continue
                    if set(targets_of(c2[4], c2[1], c2[0])) & set(tg):
                        sib.add(b2)   # another backward function, or (no backward function in the call) updated value
                cand['siblings'] = sib
                # F0: the call's other give-backs into the same arguments (new versions of the target) and, for a
                # dropped backward function, the forward borrows that it would take back
                cand['F0'] = sib | (site_fwd if cls == 'FUN' else set())
                if cls == 'FUN' and not tg:
                    cods = [self.env.expand(fun_codomain(fl)) for fl in prod_leaves(self.env.expand(ty)) if is_back(fl)]
                    cand['unit_cod'] = bool(cods) and all(c is not None and c[0] == 'unit' for c in cods)
                    cand['fwd'] = [self._pat_bid[id(c[0])] for c in comps
                                   if c[4] != 'FUN' and id(c[0]) in self._pat_bid]
            self.cands.append(cand)

    # ------------------------------------------------------------ pass 2
    def component(self, start, exclude, max_order=None):
        seen = set(b for b in start if b != exclude)
        todo = list(seen)
        while todo:
            b = todo.pop()
            for n in self.edges[b]:
                if n in seen or n == exclude:
                    continue
                if max_order is not None and self.binds[n].order > max_order:
                    continue
                seen.add(n)
                todo.append(n)
        return seen

    def descendants(self, start, exclude, min_order):
        """The alias component of `start` among the variables bound at or after `min_order` (parts and versions of
        the forward values, not the arguments they were borrowed from)."""
        seen = set(b for b in start if b != exclude)
        todo = list(seen)
        while todo:
            b = todo.pop()
            for n in self.edges[b]:
                if n in seen or n == exclude or self.binds[n].order < min_order:
                    continue
                seen.add(n)
                todo.append(n)
        return seen

    def names(self, bids):
        return ','.join(sorted(set(self.binds[b].name for b in bids)))

    def evaluate(self):
        for c in self.cands:
            rule, line, callee = c['rule'], c['line'], c['callee']
            what = 'component %s : %s %s' % (c['path'], tstr(c['ty']), c['how'])
            if rule == 'U':
                if c['un'] and c['rty'] is not None:
                    why = 'the pattern does not align with the callee result type %s' % tstr(c['rty'])
                elif c['call'] and not c['sig']:
                    why = 'callee type unknown'
                else:
                    why = 'type not established'
                self.hit('U', line, callee, what, why, '', '')
                continue
            if rule == 'A' and not c['tg_found']:
                if c.get('unit_cod'):
                    fwd = c['fwd']
                    comp_ = self.descendants(set(fwd), c['dropped'], c['site_order']) if fwd else set()
                    w = [o for o, gb, kind in self.writes if o > c['site_order'] and gb & comp_
                         and kind in ('back', 'struct', 'value-opaque')]
                    if not fwd:
                        self.hit(rule, line, callee, what, 'codomain Unit (a give-back to nowhere) and no forward '
                                 'value is bound', '', '')
                    elif w:
                        self.hit(rule, line, callee, what, 'codomain Unit (a give-back to nowhere) and a forward '
                                 'value is written through later', self.names(fwd), self.names(comp_))
                    else:
                        self.excuse(rule, line, callee, what, 'codomain Unit; nothing linked to the forward values '
                                    '(%s) is written through later' % self.names(comp_))
                    continue
                self.hit(rule, line, callee, what, 'no argument has the type of the backward function codomain',
                         '', '')
                continue
            tv = c['targets']
            if not tv:
                self.excuse(rule, line, callee, what, 'the target arguments contain no local variable (literals or '
                            'constants: nothing to give back into)')
                continue
            # R: the targets and everything linked to them before the binding, and this call's other give-backs
            # into the same arguments (new versions of the target)
            # R: the targets and their aliases bound before the call: any later use on a dropping path observes
            # the target without the write. F: the values this call hands out and what is derived from them: on a
            # dropping path they must not escape (be returned, or handed to a backward function) without the
            # give-back.
            R = self.component(tv, c['dropped'], max_order=c['site_order'] - 1)
            F = self.descendants(set(c['F0']) - {c['dropped']}, c['dropped'], c['site_order'])
            items, k, final = c['scope']
            ps = self.seq_paths(items, k, final, c['dropped'], frozenset(R), frozenset(F))
            bad = [x for x in ps if not x[0] and (x[1] or x[2])]
            if bad:
                why = []
                if any(x[1] for x in bad):
                    why.append('the target is used afterwards on a path that drops the give-back')
                if any(x[2] for x in bad):
                    why.append('a value handed out by the call escapes on a path that drops the give-back')
                live = set()
                for it in items[k:]:
                    live |= self.subtree_uses(it[2] if it[0] == 'let' else it[1]) & (R | F)
                live |= self.subtree_uses(final) & (R | F)
                self.hit(rule, line, callee, what, '; '.join(why), self.names(tv), self.names(live))
            else:
                self.excuse(rule, line, callee, what, 'on every path that drops it, nothing linked to the target is '
                            'used (%s) and nothing the call handed out escapes (%s)' % (self.names(R), self.names(F)))

    def hit(self, rule, line, callee, what, why, targets, live):
        self.hits.append((rule, self.decl, line, callee, what, why, targets, live))

    def excuse(self, rule, line, callee, what, why):
        self.excused.append((rule, self.decl, line, callee, what, why))


# ============================================================================ C and D: calls to bodiless callees
def iter_calls(e, out):
    k = e[0]
    if k == 'app':
        out.append(e)
        if e[1][0] != 'var':
            iter_calls(e[1], out)
        for a in e[2]:
            iter_calls(a, out)
    elif k == 'var':
        out.append(e)
    elif k in ('ops', 'tuple', 'array'):
        for a in e[1]:
            iter_calls(a, out)
    elif k == 'proj':
        iter_calls(e[1], out)
    elif k == 'struct':
        if e[1] is not None:
            iter_calls(e[1], out)
        for _, v in e[2]:
            iter_calls(v, out)
    elif k == 'fun':
        iter_calls(e[2], out)
    elif k == 'block':
        for it in e[1]:
            iter_calls(it[2] if it[0] == 'let' else it[1], out)
        iter_calls(e[2], out)
    elif k == 'match':
        for s in e[1]:
            iter_calls(s, out)
        for _, b, _ in e[2]:
            iter_calls(b, out)
    elif k == 'if':
        for x in e[1:4]:
            iter_calls(x, out)


def list_bodiless(env, an, ast):
    out = []
    calls = []
    iter_calls(ast, calls)
    seen = set()
    for c in calls:
        if c[0] == 'app':
            head = c[1]
            if head[0] != 'var':
                continue
            name, args, tok = head[1], c[2], head[2]
            if id(head) in an._var_bid:
                continue
        else:
            if id(c) in an._var_bid:
                continue
            name, args, tok = c[1], [], c[2]
        if name in ('lift', 'ok') or (tok.line, tok.col) in seen:
            continue
        seen.add((tok.line, tok.col))
        sig = env.callee(name)
        if sig is None or not sig.bodiless:
            continue
        if c[0] == 'var' and sig.params:
            continue  # named as a value (passed on), not called here
        inner, _ = strip_result(sig.result)
        comps = prod_leaves(env.expand(inner))
        ncomps = set(tnorm(env.expand(x)) for x in comps)
        funcods = set()
        for x in comps:
            if is_fun(x):
                for cc in prod_leaves(env.expand(fun_codomain(x))):
                    funcods.add(tnorm(env.expand(cc)))
        for i, pt in enumerate(sig.params[:len(args)]):
            op = env.contains_opaque(env.expand(pt))
            if op:
                npt = tnorm(env.expand(pt))
                if npt not in ncomps and npt not in funcods:
                    out.append(('C', an.decl, tok.line, name, 'argument %d : %s (contains opaque %s)' % (i + 1, tstr(pt), op),
                                'no updated value and no backward function into it' +
                                ('; backward function codomain Unit' if any(
                                    is_fun(x) and env.expand(fun_codomain(x)) == ('unit',) for x in comps) else '')))
        ei = env.expand(inner)
        if ei is not None and (ei[0] == 'unit' or (ei[0] == 'app' and norm_name(ei[1]) == 'core.result.Result'
                                                   and ei[2] and env.expand(ei[2][0]) == ('unit',))):
            out.append(('D', an.decl, tok.line, name, 'result %s' % tstr(sig.result), 'effect-only bodiless call'))
    return out


# ============================================================================ driver
def analyse(env, path):
    text = open(path, encoding='utf-8').read()
    toks = tokenize(text)
    chunks = split_decls(toks)
    R = dict(hits=[], listed=[], excused=[], unresolved=[], stats=defaultdict(int), parse_fail=[], defs=0, ns=None)
    decls = []
    for kind, ctoks, cstart in chunks:
        if kind == 'meta':
            if ctoks and ctoks[0].v == 'namespace' and len(ctoks) > 1:
                R['ns'] = ctoks[1].v
            continue
        if kind not in ('def', 'impl_def', 'abbrev', 'axiom', 'opaque', 'instance') or not ctoks:
            continue
        nm, binders, tytoks, body = split_header(ctoks)
        try:
            ty, parts = binders_to_type(binders, tytoks)
        except SyntaxError as ex:
            R['parse_fail'].append((nm, ctoks[0].line, 'signature: %s' % ex))
            continue
        env.globals.add(nm)
        env.sigs[nm] = Sig(nm, ty, kind in ('axiom', 'opaque'), 'funs:' + kind)
        env.attach_llbc(env.sigs[nm], text, cstart, nm)
        decls.append((kind, nm, parts, ty, body, ctoks[0].line))
    for kind, nm, parts, ty, body, line in decls:
        if kind not in ('def', 'abbrev') or not body:
            continue
        R['defs'] += 1
        btoks = body[1:] if body[0].v == 'do' else body
        if not btoks:
            continue
        try:
            p = Parser(btoks)
            ast = p.block()
            if p.i != len(btoks):
                raise SyntaxError('trailing tokens at line %d: %r' % (btoks[p.i].line, btoks[p.i:p.i + 5]))
        except (SyntaxError, IndexError, AttributeError) as ex:
            R['parse_fail'].append((nm, line, str(ex)))
            continue
        params = []
        for bkind, names, ttoks in parts:
            pty = None
            if bkind == '(' and ttoks:
                try:
                    pty = parse_type_from_toks(ttoks)
                except SyntaxError:
                    pty = None
            for n in names:
                params.append((n, pty if bkind == '(' else ('other', 'implicit')))
        an = Analyzer(env, nm, params, line)
        an.run(ast)
        R['hits'] += an.hits
        R['excused'] += an.excused
        R['listed'] += list_bodiless(env, an, ast)
        R['unresolved'] += [(nm,) + u for u in an.unresolved]
        for kk, v in an.stats.items():
            R['stats'][kk] += v
    return R


def sha256(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--funs', required=True)
    ap.add_argument('--funs-external', action='append')
    ap.add_argument('--types', action='append')
    ap.add_argument('--types-external', action='append')
    ap.add_argument('--lib-types', required=True)
    ap.add_argument('--boundary', default='')
    ap.add_argument('--label', default='')
    ap.add_argument('--out', default=None)
    ap.add_argument('--llbc', default=None, help="Charon's LLBC of the emission: exact give-backs for rule B")
    args = ap.parse_args()
    env = Env(args)
    R = analyse(env, args.funs)
    boundary = set(x for x in args.boundary.split(',') if x)

    def in_boundary(decl, callee):
        c = callee.split(' ')[0]
        return decl in boundary or c in boundary

    inputs = [('funs', args.funs)] + [('funs-external', f) for f in args.funs_external or []] + \
        [('types', f) for f in args.types or []] + [('types-external', f) for f in args.types_external or []] + \
        [('lib-types', args.lib_types)] + ([('llbc', args.llbc)] if args.llbc else [])
    hits_out = [h for h in R['hits'] if not in_boundary(h[1], h[3])]
    hits_in = [h for h in R['hits'] if in_boundary(h[1], h[3])]
    lines = []
    lines.append('gate (ix) dropped give-back, label %s' % (args.label or args.funs))
    lines.append('script sha256 %s' % sha256(__file__))
    for k, f in inputs:
        lines.append('input %s %s sha256 %s' % (k, f, sha256(f)))
    lines.append('definitions analysed %d; parse failures %d; unresolved local-looking names %d; '
                 'library/type parse errors %d' % (R['defs'], len(R['parse_fail']), len(R['unresolved']),
                                                   len(env.parse_errors)))
    for k in sorted(R['stats']):
        lines.append('count: %s %d' % (k, R['stats'][k]))
    byrule = defaultdict(int)
    for h in R['hits']:
        byrule[h[0]] += 1
    lines.append('hits A %d, B %d, U %d (outside the boundary list %d, inside %d); excused %d' % (
        byrule['A'], byrule['B'], byrule['U'], len(hits_out), len(hits_in), len(R['excused'])))
    lc = defaultdict(int)
    for x in R['listed']:
        lc[x[0]] += 1
    lines.append('listed C %d sites (%d callees), D %d sites (%d callees)' % (
        lc['C'], len(set(x[3] for x in R['listed'] if x[0] == 'C')), lc['D'],
        len(set(x[3] for x in R['listed'] if x[0] == 'D'))))
    if env.llbc is not None:
        lines.append('LLBC: %d functions; %s; LLBC/Lean disagreements and unmatched declarations %d' % (
            env.llbc.count, '; '.join('%s %d' % (k, v) for k, v in sorted(env.llbc_stats.items())),
            len(env.llbc_report)))
    for nm, line, msg in R['parse_fail'][:50]:
        lines.append('PARSE FAILURE %s line %d: %s' % (nm, line, msg[:300]))
    for u in R['unresolved'][:50]:
        lines.append('UNRESOLVED %s: %s line %d' % u)
    for e in env.parse_errors[:20]:
        lines.append('TYPE PARSE ERROR %s' % e[:300])
    selfcheck = not R['parse_fail'] and not R['unresolved']
    verdict = 'pass' if (not hits_out and selfcheck) else 'FAIL'
    lines.append('gate (ix) %s: %s (A/B/U hits outside the boundary list: %d; parse self-check %s)' % (
        args.label or args.funs, verdict, len(hits_out), 'ok' if selfcheck else 'FAILED'))
    if args.out:
        with open(args.out + '.hits.tsv', 'w') as f:
            f.write('rule\tfunction\tline\tcallee\twhat\twhy\ttargets\tlive afterwards\tin boundary list\n')
            for h in sorted(R['hits'], key=lambda h: (h[1], h[2])):
                f.write('\t'.join(str(x) for x in h) + '\t%s\n' % ('yes' if in_boundary(h[1], h[3]) else 'no'))
        with open(args.out + '.excused.tsv', 'w') as f:
            f.write('rule\tfunction\tline\tcallee\twhat\twhy excused\n')
            for h in sorted(R['excused'], key=lambda h: (h[1], h[2])):
                f.write('\t'.join(str(x) for x in h) + '\n')
        with open(args.out + '.listed.tsv', 'w') as f:
            f.write('rule\tfunction\tline\tcallee\twhat\twhy\n')
            for h in sorted(R['listed'], key=lambda h: (h[0], h[3], h[1], h[2])):
                f.write('\t'.join(str(x) for x in h) + '\n')
        if env.llbc is not None:
            with open(args.out + '.llbc.tsv', 'w') as f:
                f.write('kind\tLean name\tdetail\n')
                for r in env.llbc_report:
                    f.write('\t'.join(str(x) for x in r) + '\n')
        with open(args.out + '.summary.txt', 'w') as f:
            f.write('\n'.join(lines) + '\n')
    print('\n'.join(lines))
    return 0


if __name__ == '__main__':
    sys.exit(main())
