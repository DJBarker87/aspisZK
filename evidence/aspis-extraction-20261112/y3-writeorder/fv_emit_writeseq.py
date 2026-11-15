#!/usr/bin/env python3
"""Y3: the account-write sequences of each handler of an Aeneas Lean emission, by path. A tool record, not a proof.

Question answered: from a handler root, on every path, which write-boundary calls run, in which order, on which
account (an index into the root's `accounts`) and which byte range. Nothing in this file names a Pool function: the
boundary names and the roots are arguments.

Method (symbolic execution of the emitted text; definitions are parsed by `fv_emit_read_after_write.parse_items`):
1. A definition "may write" if it calls a boundary or a definition that may write (fixed point over the text).
2. From the root, statements run in order with an environment of symbolic values. A call of a definition that may
   write is inlined (its explicit parameters bound to the arguments). Any other call returns an opaque value named
   by the definition and its arguments; a call of a boundary records a write event and returns an opaque result.
3. `match` on a constructor value takes its arm; on an opaque value it forks, one path per arm, recording the arm's
   constructor as a constraint on that value (and binding the payload as a projection of it). `if` on an opaque
   condition forks the same way. `CoreOpsTry.branch r` is read as `Continue v` iff `r = Ok v`. A path ends at the
   root's return (ok or error) or at `fail`.
4. At the end of a path every account index and range bound of its write events is reduced: an opaque value of an
   emitted definition is forced, i.e. that definition is executed on its arguments under the path's constraints,
   and each result consistent with the constraints continues as its own path (bounded depth). Constants are emitted
   definitions without parameters and are evaluated. Integer arithmetic is affine (`+`, `*` by a constant, the
   `wrapping_*` and cast functions); overflow is not modelled.
   Definitions named by --no-force are never forced: the reference names values from their results (the frozen
   derivation records them as `opaque_producers`), so their results keep the reference's names.
5. An account is reported as `accounts[n]`, or `accounts[@name]` where the index stays symbolic: `name` is the last
   field name (`marker_index`) or `Variant.binder` for a value bound by a match arm (`Rollover.next_index`). Range
   bounds are affine forms over such names.
Limits: the text is read, not elaborated terms; library functions without an emitted body are opaque; a path through
an index out of bounds is not distinguished (the instruction aborts); loops are not unrolled (a `loop` call is
opaque, and a boundary call inside a loop body stops the tool).

usage: fv_emit_writeseq.py --funs F [--funs F ...] --types TYPES.lean --write NAME[,..] --root NAME[,..] [--json OUT]
"""
import argparse
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fv_emit_read_after_write import parse_items, body_to_lines, Line  # noqa: E402

MAX_PATHS = 50000
FORCE_DEPTH = 6


class Unsupported(Exception):
    pass


class Inconsistent(Exception):
    pass


# ------------------------------------------------------------------ statements (indentation parser, arms kept)
CONT = re.compile(r"^(then|else|\|)(\s|$)")


def parse_block(lines, i, j):
    out, k = [], i
    if i >= j:
        return out
    base = lines[i].indent
    while k < j:
        m = k + 1
        while m < j and (lines[m].indent > base or (lines[m].indent == base and CONT.match(lines[m].text))):
            m += 1
        out.append(parse_stmt(lines, k, m))
        k = m
    return out


def parse_stmt(lines, k, m):
    for h in range(k, m):
        t = lines[h].text
        if re.search(r"(^|\s|\()match\b.*\bwith$", t) and not CONT.match(t):
            arms_idx = [a for a in range(h + 1, m) if lines[a].text.startswith("|")]
            if not arms_idx:
                break
            ai = lines[arms_idx[0]].indent
            arms_idx = [a for a in arms_idx if lines[a].indent == ai]
            head = " ".join(l.text for l in lines[k:h + 1])
            arms = []
            for x, a in enumerate(arms_idx):
                b = arms_idx[x + 1] if x + 1 < len(arms_idx) else m
                # the pattern may run over several lines up to '=>'
                pat_lines, a2 = [lines[a].text], a
                while "=>" not in " ".join(pat_lines) and a2 + 1 < b:
                    a2 += 1
                    pat_lines.append(lines[a2].text)
                ptxt = " ".join(pat_lines)
                pat, inline = ptxt[1:].split("=>", 1)
                sub = []
                if inline.strip():
                    sub.append(Line(lines[a2 + 1].indent if a2 + 1 < b else lines[a].indent + 2, inline.strip(),
                                    lines[a].no))
                sub.extend(lines[a2 + 1:b])
                arms.append((pat.strip(), parse_block(sub, 0, len(sub)), lines[a].no))
            return ("match", head, arms, lines[k].no)
        if CONT.match(t):
            break
    for h in range(k, m):
        t = lines[h].text
        if re.search(r"(^|\s|←\s*|:=\s*)if\b", t):
            then_line = else_line = None
            if re.search(r"\bthen$", t):
                then_line = h
            for x in range(h + 1, m):
                tx = lines[x].text
                if then_line is None and re.match(r"^then(\s|$)", tx):
                    then_line = x
                    continue
                if then_line is not None and re.match(r"^else(\s|$)", tx) and \
                        lines[x].indent == (lines[then_line].indent if then_line != h else lines[h].indent):
                    else_line = x
                    break
            if then_line is None or else_line is None:
                break
            head = " ".join(l.text for l in lines[k:h + 1])
            if then_line == h:
                head = re.sub(r"\bthen$", "", head).strip()
            else:
                head = (head + " " + " ".join(l.text for l in lines[h + 1:then_line])).strip()
            tl = lines[then_line].text
            rest = re.sub(r"^then", "", tl).strip() if then_line != h else ""
            tsub = []
            if rest:
                tsub.append(Line(lines[then_line].indent + 2, rest, lines[then_line].no))
            tsub.extend(lines[then_line + 1:else_line])
            el = lines[else_line]
            rest = re.sub(r"^else", "", el.text).strip()
            esub = []
            if rest:
                esub.append(Line(el.indent + 2, rest, el.no))
            esub.extend(lines[else_line + 1:m])
            return ("if", head, parse_block(tsub, 0, len(tsub)), parse_block(esub, 0, len(esub)), lines[k].no)
        if CONT.match(t):
            break
    for h in range(k, m):
        if re.search(r"(←|:=)\s*do$", lines[h].text) and h + 1 < m:
            return ("letdo", " ".join(l.text for l in lines[k:h + 1]), parse_block(lines, h + 1, m), lines[k].no)
    return ("atom", " ".join(l.text for l in lines[k:m]), lines[k].no)


# ------------------------------------------------------------------ expressions
TOK = re.compile(r"\s*(«[^»]*»(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*|[A-Za-z_][A-Za-z0-9_'!?]*(?:\.(?:[A-Za-z_][A-Za-z0-9_'!?]*|«[^»]*»|\d+))*"
                 r"|\d+#[A-Za-z0-9]+|\d+|\.[A-Za-z_][A-Za-z0-9_]*|<<<|>>>|&&&|\|\|\||\^\^\^|:=|<=|>=|!=|==|&&|\|\||=>|"
                 r"←|→|×|[-+*/%<>=(){}\[\],:|¬↑#!])")


def tokenize(s):
    out, i = [], 0
    s = s.strip()
    while i < len(s):
        m = TOK.match(s, i)
        if not m:
            if s[i:].strip() == "":
                break
            raise Unsupported("token at %r" % s[i:i + 30])
        out.append(m.group(1))
        i = m.end()
    return out


BINOPS = [("×", "→"), ("||",), ("&&",), ("=", "!=", "==", "<", "<=", ">", ">="), ("|||", "^^^", "&&&"), ("<<<", ">>>"),
          ("+", "-"), ("*", "/", "%")]


class Parser:
    def __init__(self, toks):
        self.t, self.i = toks, 0

    def peek(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else None

    def take(self, want=None):
        x = self.peek()
        if want is not None and x != want:
            raise Unsupported("expected %s, found %s" % (want, x))
        self.i += 1
        return x

    def expr(self, level=0):
        if level == len(BINOPS):
            return self.unary()
        a = self.expr(level + 1)
        while self.peek() in BINOPS[level]:
            op = self.take()
            b = self.expr(level + 1)
            a = ("bin", op, a, b)
        return a

    def unary(self):
        if self.peek() in ("¬", "↑", "!"):
            op = self.take()
            return ("un", op, self.unary())
        if self.peek() == "-" :
            self.take()
            return ("bin", "-", ("num", 0), self.unary())
        return self.app()

    def app(self):
        if self.peek() == "fun":
            self.i = len(self.t)
            return ("lam",)
        if self.peek() == "if":
            self.take()
            c = self.expr()
            self.take("then")
            a = self.expr()
            self.take("else")
            b = self.expr()
            return ("if", c, a, b)
        f = self.atom()
        args = []
        while self.peek() is not None and self.peek() not in (")", "]", "}", ",", ":", ":=", "then", "else",
                                                              "with", "=>", "|") \
                and not any(self.peek() in ops for ops in BINOPS):
            if self.peek() == "fun":
                self.i = len(self.t)
                args.append(("lam",))
                break
            args.append(self.atom())
        return ("app", f, args) if args else f

    def atom(self):
        x = self.take()
        if x is None:
            raise Unsupported("unexpected end")
        if x == "(":
            if self.peek() == ")":
                self.take()
                return ("unit",)
            items = [self.expr()]
            if self.peek() == ":":     # type ascription
                depth = 0
                while not (self.peek() == ")" and depth == 0):
                    y = self.take()
                    depth += y in ("(", "[", "{")
                    depth -= y in (")", "]", "}")
                self.take(")")
                return items[0]
            while self.peek() == ",":
                self.take()
                items.append(self.expr())
            self.take(")")
            return items[0] if len(items) == 1 else ("tuple", items)
        if x == "{":
            fields = []
            while self.peek() != "}":
                nm = self.take()
                if self.peek() == ":=":
                    self.take()
                    fields.append((nm.strip("«»"), self.expr()))
                else:
                    fields.append((nm.strip("«»"), ("name", nm)))
                if self.peek() == ",":
                    self.take()
            self.take("}")
            return ("rec", fields)
        if x == "[":
            items = []
            while self.peek() != "]":
                items.append(self.expr())
                if self.peek() == ",":
                    self.take()
            self.take("]")
            return ("list", items)
        if x == "#" and self.peek() == "[":
            return self.atom()
        if re.fullmatch(r"\d+#[A-Za-z0-9]+|\d+", x):
            return ("num", int(x.split("#")[0]))
        if x.startswith(".") and len(x) > 1:
            return ("dot", x[1:])
        if re.match(r"[A-Za-z_«]", x):
            return ("name", x)
        raise Unsupported("atom %s" % x)


def parse_expr(text):
    p = Parser(tokenize(text))
    e = p.expr()
    if p.peek() is not None:
        raise Unsupported("trailing %s in %r" % (p.t[p.i:p.i + 5], text[:80]))
    return e


# ------------------------------------------------------------------ values
def aff(d):
    return ("aff", tuple(sorted(((k, v) for k, v in d.items() if v != 0), key=lambda kv: repr(kv[0]))))


def I(n):
    return aff({"": n})


def aff_d(v):
    return dict(v[1])


def aff_const(v):
    d = aff_d(v)
    return d.get("", 0) if set(d) <= {""} else None


UNIT = ("unit",)
OKN, ERRN = "core.result.Result.Ok", "core.result.Result.Err"
CONT_N, BREAK_N = "core.ops.control_flow.ControlFlow.Continue", "core.ops.control_flow.ControlFlow.Break"
CORE_CTORS = {OKN, ERRN, CONT_N, BREAK_N, "core.option.Option.some", "core.option.Option.none", "none", "some"}


def short(name):
    return name.split(".")[-1]


def sym(t):
    return ("sym", t)


class State:
    __slots__ = ("cons", "subst", "writes", "trace", "nbres")

    def __init__(self):
        self.cons, self.subst, self.writes, self.trace, self.nbres = {}, {}, [], [], 0

    def copy(self):
        s = State()
        s.cons, s.subst, s.writes, s.trace, s.nbres = dict(self.cons), dict(self.subst), list(self.writes), \
            list(self.trace), self.nbres
        return s


class Engine:
    def __init__(self, files, types_file, writes):
        self.items = parse_items(files)
        self.writes = set(writes)
        self.ctors = set(CORE_CTORS)
        for m in re.finditer(r"^inductive\s+(\S+)\s+where\s*\n((?:\|[^\n]*\n(?:\s+[^\n]*\n)*)*)",
                             Path(types_file).read_text(), re.M):
            for c in re.findall(r"^\|\s*([A-Za-z_][A-Za-z0-9_']*)", m.group(2), re.M):
                self.ctors.add(m.group(1) + "." + c)
        self.params = {}
        self.trees = {}
        for n, it in self.items.items():
            if it.instance_of:
                continue
            self.params[n] = self.explicit_params(it.header, n)
            ls = body_to_lines(it)
            self.trees[n] = parse_block(ls, 0, len(ls))
        # may write: fixed point over name occurrences
        self.may_write = set()
        calls = {n: set(re.findall(r"[A-Za-z_][A-Za-z0-9_'!?.]*", " ".join(it.body_lines)))
                 for n, it in self.items.items()}
        changed = True
        while changed:
            changed = False
            for n, cs in calls.items():
                if n not in self.may_write and (cs & self.writes or cs & self.may_write):
                    self.may_write.add(n)
                    changed = True
        for n, it in self.items.items():
            if it.instance_of and calls[n] & (self.may_write | self.writes):
                raise Unsupported("a trait instance %s names a writing definition" % n)
        # the form of each boundary, from the arity of its bodiless declaration: D (account, start, end, bytes):
        # those bytes at [start, end) of the data; Z (account): the whole data set to zero; L (account, value): the
        # lamports set to the value
        self.bform = {}
        for f in files:
            for m in re.finditer(r"^axiom\s+(\S+)\s*((?:.|\n)*?)(?=^\S|\Z)", Path(f).read_text(), re.M):
                if m.group(1) in self.writes:
                    ty = m.group(2).strip()
                    ty = ty[1:] if ty.startswith(":") else ty
                    depth, n = 0, 0
                    for c in ty:
                        depth += c in "([{"
                        depth -= c in ")]}"
                        n += c == "→" and depth == 0
                    self.bform[m.group(1)] = {4: "D", 1: "Z", 2: "L"}.get(n)
        for b in self.writes:
            if not self.bform.get(b):
                raise Unsupported("boundary %s: no bodiless declaration of a known form (arity 4, 1 or 2)" % b)
        self.const_cache = {}
        self.paths = 0
        self.visited = set()     # writing definitions inlined so far
        self.no_force = set()    # definitions (by last name segment) whose results stay opaque (see --no-force)
        self.dropped = []        # paths removed because no result of a forced definition is consistent with them

    @staticmethod
    def explicit_params(header, name):
        h = header.split(name, 1)[1] if name in header else header
        out, i, depth = [], 0, 0
        # binders before the final ':' at depth 0
        last = None
        for k, c in enumerate(h):
            if c in "([{⦃":
                depth += 1
            elif c in ")]}⦄":
                depth -= 1
            elif c == ":" and depth == 0 and h[k:k + 2] != ":=":
                last = k
        h = h[:last] if last is not None else h
        for m in re.finditer(r"\(([^():]+?)\s*:", h):
            # only top-level groups
            pre = h[:m.start()]
            if pre.count("(") - pre.count(")") != 0:
                continue
            out.extend(m.group(1).split())
        return out

    # ---------------------------------------------------------- evaluation of pure expressions
    def ev(self, e, env, st):
        k = e[0]
        if k == "num":
            return I(e[1])
        if k == "unit":
            return UNIT
        if k == "lam":
            return sym(("lam",))
        if k == "dot":
            return sym(("dot", e[1]))
        if k == "tuple":
            return ("tuple", tuple(self.ev(x, env, st) for x in e[1]))
        if k == "list":
            return ("list", tuple(self.ev(x, env, st) for x in e[1]))
        if k == "rec":
            return ("rec", tuple(sorted((f, self.ev(x, env, st)) for f, x in e[1])))
        if k == "bin":
            return self.binop(e[1], self.ev(e[2], env, st), self.ev(e[3], env, st))
        if k == "un":
            v = self.ev(e[2], env, st)
            if e[1] == "¬" and v[0] == "bool":
                return ("bool", not v[1])
            return v if e[1] == "↑" else sym(("un", e[1], v))
        if k == "if":
            c = self.resolve(self.ev(e[1], env, st), st)
            if c[0] == "bool":
                return self.ev(e[2] if c[1] else e[3], env, st)
            raise Unsupported("if-expression on an opaque condition")
        if k == "name":
            return self.name(e[1], env, st)
        if k == "app":
            return self.apply(e, env, st, pure=True)
        raise Unsupported("expression %s" % k)

    def name(self, n, env, st):
        n0 = n.strip("«»") if n.startswith("«") and "." not in n else n
        if n0 in env:
            return env[n0]
        head, *rest = n.split(".")
        h0 = head.strip("«»")
        if h0 in env:
            v = env[h0]
            for f in rest:
                v = self.field(v, f.strip("«»"))
            return v
        if n in ("true", "True"):
            return ("bool", True)
        if n in ("false", "False"):
            return ("bool", False)
        if n in self.ctors:
            return ("ctor", n, ())
        if n in self.items and not self.params.get(n) and n not in self.writes:
            return self.constant(n, st)
        return sym(("glob", n))

    def constant(self, n, st):
        if n in self.const_cache:
            return self.const_cache[n]
        try:
            res = self.run_def(n, [], State(), 0)
            vals = {v for s, kind, v in res if kind == "ok"}
            v = vals.pop() if len(vals) == 1 and len(res) == 1 else sym(("glob", n))
        except Unsupported:
            v = sym(("glob", n))
        self.const_cache[n] = v
        return v

    def field(self, v, f):
        if v[0] == "rec":
            d = dict(v[1])
            if f in d:
                return d[f]
            raise Unsupported("no field %s" % f)
        if v[0] == "tuple" and f.isdigit():
            return v[1][int(f) - 1]
        return sym(("field", v, f))

    def binop(self, op, a, b):
        if a[0] == "aff" and b[0] == "aff":
            da, db = aff_d(a), aff_d(b)
            if op == "+":
                return aff({k: da.get(k, 0) + db.get(k, 0) for k in set(da) | set(db)})
            if op == "-":
                return aff({k: da.get(k, 0) - db.get(k, 0) for k in set(da) | set(db)})
            if op == "*":
                ca, cb = aff_const(a), aff_const(b)
                if cb is not None:
                    return aff({k: v * cb for k, v in da.items()})
                if ca is not None:
                    return aff({k: v * ca for k, v in db.items()})
            ca, cb = aff_const(a), aff_const(b)
            if ca is not None and cb is not None:
                r = {"<": ca < cb, "<=": ca <= cb, ">": ca > cb, ">=": ca >= cb, "=": ca == cb, "==": ca == cb,
                     "!=": ca != cb}.get(op)
                if r is not None:
                    return ("bool", r)
        if a[0] == "bool" and b[0] == "bool" and op in ("&&", "||"):
            return ("bool", (a[1] and b[1]) if op == "&&" else (a[1] or b[1]))
        return sym(("bin", op, a, b))

    def as_aff(self, v):
        if v[0] == "aff":
            return v
        return aff({("@", v): 1})

    # ---------------------------------------------------------- calls
    def apply(self, e, env, st, pure=False):
        f, args = e[1], e[2]
        if f[0] != "name":
            raise Unsupported("application of a non-name")
        fn = f[1]
        av = [self.ev(a, env, st) for a in args]
        if fn == "lift":
            return av[0] if len(av) == 1 else sym(("app", "lift", tuple(av)))
        if fn in ("Array.to_slice", "core.array.Array.to_slice"):
            return av[0]
        if fn in ("Slice.index_usize", "Array.index_usize"):
            return sym(("index", av[0], av[1]))
        if re.fullmatch(r"(Std\.)?(Usize|U8|U16|U32|U64|U128)\.wrapping_(add|mul|sub)", fn) and len(av) == 2:
            op = {"add": "+", "mul": "*", "sub": "-"}[fn.rsplit("_", 1)[1]]
            return self.binop(op, self.to_aff(av[0]), self.to_aff(av[1]))
        if re.fullmatch(r"core\.convert\.num\.From\w+\.from", fn) and len(av) == 1:
            return av[0]
        if fn in ("UScalar.cast", "IScalar.cast", "UScalar.hcast") and len(av) == 2:
            return av[1]
        if fn == "core.result.Result.Insts.CoreOpsTry.branch":
            r = self.resolve(av[0], st)
            if r[0] == "ctor" and r[1] == OKN:
                return ("ctor", CONT_N, r[2])
            if r[0] == "ctor" and r[1] == ERRN:
                return ("ctor", BREAK_N, (r,))
            return sym(("branch", av[0]))
        if fn == "core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual":
            return ("ctor", ERRN, (sym(("app", "residual", tuple(av))),))
        if fn in self.ctors:
            return ("ctor", fn, tuple(av))
        if fn in self.writes:
            raise Unsupported("boundary call in a pure position")
        head = fn.split(".")[0]
        if head in env and "." in fn:      # a method through a value (trait instance parameter, or a field)
            return sym(("app", fn, tuple(av)))
        if fn in self.items and fn not in self.may_write:
            if not self.params.get(fn) and not av:
                return self.constant(fn, st)
            return sym(("opq", fn, tuple(av)))
        if fn in self.may_write:
            raise Unsupported("writing definition %s in a pure position" % fn)
        return sym(("app", fn, tuple(av)))

    def to_aff(self, v):
        r = v
        if r[0] == "aff":
            return r
        return aff({("@", r): 1})

    # ---------------------------------------------------------- resolution under the path's forcing and constraints
    def resolve(self, v, st, depth=0):
        if depth > 60:
            return v
        k = v[0]
        if k == "sym":
            t = v[1]
            tk = t[0]
            if tk == "opq" and t in st.subst:
                return self.resolve(st.subst[t], st, depth + 1)
            if tk == "proj":
                b = self.resolve(t[1], st, depth + 1)
                if b[0] == "tuple":
                    return self.resolve(b[1][t[2]], st, depth + 1)
                return sym(("proj", b, t[2])) if b != t[1] else v
            if tk == "field":
                b = self.resolve(t[1], st, depth + 1)
                if b[0] == "rec":
                    return self.resolve(dict(b[1])[t[2]], st, depth + 1)
                return sym(("field", b, t[2])) if b != t[1] else v
            if tk == "payload":
                b = self.resolve(t[1], st, depth + 1)
                if b[0] == "ctor":
                    if short(b[1]) != short(t[2]):
                        raise Inconsistent()
                    return self.resolve(b[2][t[3]], st, depth + 1)
                return sym(("payload", b, t[2], t[3], t[4])) if b != t[1] else v
            if tk == "index":
                return sym(("index", self.resolve(t[1], st, depth + 1), self.resolve(t[2], st, depth + 1)))
            if tk == "branch":
                b = self.resolve(t[1], st, depth + 1)
                if b[0] == "ctor" and b[1] == OKN:
                    return ("ctor", CONT_N, b[2])
                if b[0] == "ctor" and b[1] == ERRN:
                    return ("ctor", BREAK_N, (b,))
                return sym(("branch", b)) if b != t[1] else v
            if tk == "bin":
                a, b = self.resolve(t[2], st, depth + 1), self.resolve(t[3], st, depth + 1)
                return self.binop(t[1], a, b)
            return v
        if k == "aff":
            d = {}
            for key, c in v[1]:
                if isinstance(key, tuple) and key[0] == "@":
                    r = self.resolve(key[1], st, depth + 1)
                    rd = aff_d(r) if r[0] == "aff" else {("@", r): 1}
                    for k2, c2 in rd.items():
                        d[k2] = d.get(k2, 0) + c * c2
                else:
                    d[key] = d.get(key, 0) + c
            return aff(d)
        if k == "tuple":
            return ("tuple", tuple(self.resolve(x, st, depth + 1) for x in v[1]))
        if k == "rec":
            return ("rec", tuple((f, self.resolve(x, st, depth + 1)) for f, x in v[1]))
        if k == "ctor":
            return ("ctor", v[1], tuple(self.resolve(x, st, depth + 1) for x in v[2]))
        return v

    def constrain(self, st, v, c):
        """record that value v has constructor / boolean c; raises Inconsistent"""
        r = self.resolve(v, st)
        if r[0] == "ctor":
            if c[0] == "ctor" and short(r[1]) != short(c[1]):
                raise Inconsistent()
            if c[0] == "not" and short(r[1]) in c[1]:
                raise Inconsistent()
            return
        if r[0] == "bool":
            if c[0] == "bool" and r[1] != c[1]:
                raise Inconsistent()
            return
        old = st.cons.get(r)
        if old is not None:
            if old[0] == "ctor" and c[0] == "ctor" and short(old[1]) != short(c[1]):
                raise Inconsistent()
            if old[0] == "bool" and c[0] == "bool" and old[1] != c[1]:
                raise Inconsistent()
            if old[0] == "not" and c[0] == "ctor" and short(c[1]) in old[1]:
                raise Inconsistent()
            if old[0] == "ctor" and c[0] == "not" and short(old[1]) in c[1]:
                raise Inconsistent()
            if old[0] == "ctor" or old[0] == "bool":
                return
        st.cons[r] = c

    def recheck(self, st):
        cons, st.cons = st.cons, {}
        for v, c in cons.items():
            self.constrain(st, v, c)

    def known(self, st, v):
        r = self.resolve(v, st)
        if r[0] in ("ctor", "bool"):
            return r
        c = st.cons.get(r)
        return c if c and c[0] in ("ctor", "bool") else None

    # ---------------------------------------------------------- statements
    def run_def(self, n, args, st, depth):
        """execute definition n on argument values: [(state, 'ok'|'fail', value)]"""
        if n not in self.trees:
            raise Unsupported("no body for %s" % n)
        ps = self.params[n]
        if len(args) != len(ps):
            raise Unsupported("%s: %d arguments for %d parameters" % (n, len(args), len(ps)))
        env = dict(zip(ps, args))
        return self.block(self.trees[n], env, st, n, depth)

    def block(self, stmts, env, st, owner, depth):
        """[(state, kind, value)] for a block whose last statement gives its value"""
        if not stmts:
            raise Unsupported("empty block in %s" % owner)
        return self.seq(stmts, 0, env, st, owner, depth)

    def seq(self, stmts, i, env, st, owner, depth):
        s = stmts[i]
        last = i == len(stmts) - 1
        kind = s[0]
        if kind == "match":
            outs = self.do_match(s, env, st, owner, depth)
            if not last:
                raise Unsupported("match not in tail position in %s" % owner)
            return outs
        if kind == "if":
            head = s[1]
            m = re.match(r"^let\s+(.+?)\s*(←|:=)\s*if\s+(.*)$", head)
            if m:
                cond = m.group(3)
                outs = self.do_if(cond, s[2], s[3], env, st, owner, depth)
                res = []
                for st2, k2, v2 in outs:
                    if k2 == "fail":
                        res.append((st2, k2, v2))
                        continue
                    e2 = dict(env)
                    self.bind(m.group(1), v2, e2)
                    res.extend(self.seq(stmts, i + 1, e2, st2, owner, depth))
                return res
            cond = re.sub(r"^if\s+", "", head)
            if not last:
                raise Unsupported("if not in tail position in %s" % owner)
            return self.do_if(cond, s[2], s[3], env, st, owner, depth)
        if kind == "letdo":
            m = re.match(r"^let\s+(.+?)\s*(←|:=)\s*do$", s[1])
            outs = self.block(s[2], dict(env), st, owner, depth)
            res = []
            for st2, k2, v2 in outs:
                if k2 == "fail":
                    res.append((st2, k2, v2))
                    continue
                e2 = dict(env)
                self.bind(m.group(1), v2, e2)
                res.extend(self.seq(stmts, i + 1, e2, st2, owner, depth))
            return res
        text = s[1]
        m = re.match(r"^let\s+(.+?)\s*(←|:=)\s*(.*)$", text, re.S)
        if m:
            if last:
                raise Unsupported("let in tail position in %s" % owner)
            outs = self.action(m.group(3), env, st, owner, depth, s[2], monadic=m.group(2) == "←")
            res = []
            for st2, k2, v2 in outs:
                if k2 == "fail":
                    res.append((st2, k2, v2))
                    continue
                e2 = dict(env)
                self.bind(m.group(1), v2, e2)
                res.extend(self.seq(stmts, i + 1, e2, st2, owner, depth))
            return res
        if not last:
            # an action whose value is discarded
            outs = self.action(text, env, st, owner, depth, s[2], monadic=True)
            res = []
            for st2, k2, v2 in outs:
                if k2 == "fail":
                    res.append((st2, k2, v2))
                    continue
                res.extend(self.seq(stmts, i + 1, env, st2, owner, depth))
            return res
        return self.action(text, env, st, owner, depth, s[2], monadic=True, tail=True)

    def bind(self, pat, v, env):
        pat = pat.strip()
        if pat.startswith("(") or pat.startswith("⟨"):
            names = [x.strip() for x in pat.strip("()⟨⟩").split(",")]
            for k, nm in enumerate(names):
                if nm != "_":
                    env[nm.strip("«»")] = v[1][k] if v[0] == "tuple" else sym(("proj", v, k))
            return
        if pat != "_":
            env[pat.strip("«»")] = v

    def action(self, text, env, st, owner, depth, line, monadic, tail=False):
        if re.search(r"(^|[\s(])fun\b", text):
            names = set(re.findall(r"[A-Za-z_][A-Za-z0-9_'!?.]*", text))
            if names & (self.writes | self.may_write):
                raise Unsupported("a write inside a function value (loop or closure) at %s line %d" % (owner, line))
        e = parse_expr(text)
        if e[0] == "app" and e[1][0] == "name":
            fn = e[1][1]
            if fn == "ok":
                return [(st, "ok", self.ev(e[2][0], env, st))]
            if fn in ("fail", "Result.fail"):
                return [(st, "fail", None)]
            if fn == "lift":
                return [(st, "ok", self.ev(e[2][0], env, st))]
            if fn in self.writes:
                av = [self.ev(a, env, st) for a in e[2]]
                form = self.bform[fn]
                if len(av) != {"D": 4, "Z": 1, "L": 2}[form]:
                    raise Unsupported("boundary call with %d arguments at %s line %d" % (len(av), owner, line))
                st = st.copy()
                st.nbres += 1
                res = sym(("bres", len(st.writes), line))
                w = {"form": form, "account": av[0], "def": owner, "line": line, "result": res}
                if form == "D":
                    w.update(start=av[1], end=av[2], bytes=av[3])
                elif form == "Z":
                    w.update(start=I(0), end=None, bytes=I(0))
                else:
                    w.update(value=av[1])
                st.writes.append(w)
                return [(st, "ok", res)]
            if fn in self.may_write:
                if depth > 40:
                    raise Unsupported("inlining depth")
                av = [self.ev(a, env, st) for a in e[2]]
                self.visited.add(fn)
                return self.run_def(fn, av, st, depth + 1)
        if e[0] == "name" and e[1] in self.may_write:
            return self.run_def(e[1], [], st, depth + 1)
        if e[0] == "name" and e[1] == "fail":
            return [(st, "fail", None)]
        v = self.ev(e, env, st)
        return [(st, "ok", v)]

    def do_if(self, cond, tb, eb, env, st, owner, depth):
        c = self.ev(parse_expr(cond), env, st)
        k = self.known(st, c)
        if k is not None and k[0] == "bool":
            return self.block(tb if k[1] else eb, env, st, owner, depth)
        out = []
        for val, br in ((True, tb), (False, eb)):
            s2 = st.copy()
            try:
                self.constrain(s2, c, ("bool", val))
            except Inconsistent:
                continue
            out.extend(self.block(br, dict(env), s2, owner, depth))
        return out

    def pattern(self, pat):
        pat = pat.strip()
        if pat == "_":
            return None, []
        toks = []
        i = 0
        while i < len(pat):
            if pat[i].isspace():
                i += 1
                continue
            if pat[i] == "(":
                j = pat.index(")", i)
                toks.append(pat[i:j + 1])
                i = j + 1
                continue
            m = re.match(r"«[^»]*»|[^\s()]+", pat[i:])
            toks.append(m.group(0))
            i += m.end()
        return toks[0], toks[1:]

    def do_match(self, s, env, st, owner, depth):
        head, arms = s[1], s[2]
        m = re.match(r"^match\s+(.*)\s+with$", head)
        if not m:
            raise Unsupported("match head %r" % head)
        v = self.ev(parse_expr(m.group(1)), env, st)
        r = self.resolve(v, st)
        out = []
        branch_of = r[1][1] if r[0] == "sym" and r[1][0] == "branch" else None
        known = self.known(st, r) if branch_of is None else None
        seen = []
        for pat, body, ln in arms:
            ctor, binders = self.pattern(pat)
            lit = re.fullmatch(r"(\d+)#\w+", ctor) if ctor else None
            if lit:      # an integer literal pattern: a constructor named by its value
                ctor, binders = "lit:%s" % lit.group(1), []
                if r[0] == "aff" and aff_const(r) is not None:
                    if aff_const(r) != int(lit.group(1)):
                        seen.append(ctor)
                        continue
                    out.extend(self.block(body, dict(env), st.copy(), owner, depth))
                    return out
            elif r[0] == "aff" and aff_const(r) is not None and ctor is None:
                out.extend(self.block(body, dict(env), st.copy(), owner, depth))
                return out
            if ctor is not None and not ctor.startswith("lit:") and ctor not in self.ctors and \
                    not ctor.endswith((".Ok", ".Err", ".Continue", ".Break", ".some", ".none")):
                raise Unsupported("pattern %r at %s line %d" % (pat, owner, ln))
            s2 = st.copy()
            e2 = dict(env)
            try:
                if r[0] == "ctor":
                    if ctor is not None and short(ctor) != short(r[1]):
                        continue
                    if ctor is None and short(r[1]) in seen:
                        continue
                    for k, b in enumerate(binders):
                        self.bind(b, r[2][k], e2)
                elif branch_of is not None:
                    if ctor is None:
                        raise Unsupported("wildcard on branch")
                    want = OKN if short(ctor) == "Continue" else ERRN
                    self.constrain(s2, branch_of, ("ctor", want))
                    pv = sym(("payload", branch_of, want, 0, binders[0] if binders else "_"))
                    if binders:
                        self.bind(binders[0], pv if want == OKN else ("ctor", ERRN, (pv,)), e2)
                else:
                    if known is not None and known[0] == "ctor":
                        if ctor is not None and short(ctor) != short(known[1]):
                            continue
                    if ctor is None:
                        self.constrain(s2, r, ("not", frozenset(seen)))
                    else:
                        self.constrain(s2, r, ("ctor", ctor))
                        for k, b in enumerate(binders):
                            self.bind(b, sym(("payload", r, ctor, k, b.strip("()«»"))), e2)
            except Inconsistent:
                if ctor is not None:
                    seen.append(short(ctor))
                continue
            if ctor is not None:
                seen.append(short(ctor))
            out.extend(self.block(body, e2, s2, owner, depth))
        return out

    # ---------------------------------------------------------- forcing at the end of a path
    def opaques(self, v, acc):
        """opaque calls on the spine of an index or range value: through projections, record fields, Ok/Continue
        payloads and arithmetic, but not into the payload of a program-defined variant (a value bound by a match
        arm keeps the arm's binder as its name)"""
        if v[0] == "aff":
            for key, _ in v[1]:
                if isinstance(key, tuple) and key[0] == "@":
                    self.opaques(key[1], acc)
            return acc
        if v[0] != "sym":
            return acc
        t = v[1]
        if t[0] == "opq":
            acc.append(t)
        elif t[0] in ("proj", "field"):
            self.opaques(t[1], acc)
        elif t[0] == "payload" and short(t[2]) in ("Ok", "Continue", "some"):
            self.opaques(t[1], acc)
        elif t[0] == "bin":
            self.opaques(t[2], acc)
            self.opaques(t[3], acc)
        elif t[0] == "index":
            self.opaques(t[2], acc)
        return acc

    def finalize(self, st, root_accounts, depth=0):
        """[(state, [write records])] with every account and range reduced as far as forcing allows"""
        todo = []
        for w in st.writes:
            for k in ("account", "start", "end"):
                if w.get(k) is None:
                    continue
                r = self.resolve(w[k], st)
                if k == "account":
                    if not (r[0] == "sym" and r[1][0] == "index"):
                        raise Unsupported("boundary account is not an index of a slice: %s" % (r,))
                    r = r[1][2]
                todo.extend(o for o in self.opaques(r, []) if o not in st.subst and o[1] in self.trees
                            and short(o[1]) not in self.no_force)
        if todo and depth < FORCE_DEPTH:
            o = todo[0]
            out = []
            try:
                res = self.run_def(o[1], list(o[2]), st.copy(), 0)
            except Unsupported as ex:
                res = None
                st.trace.append("not forced: %s (%s)" % (o[1], ex))
            if res is not None:
                for s2, kind, v in res:
                    if kind != "ok":
                        continue
                    s2.subst[o] = v
                    try:
                        self.recheck(s2)
                        for w in s2.writes:
                            self.resolve(w["account"], s2)
                    except Inconsistent:
                        continue
                    s2.trace.append("forced %s" % short(o[1]))
                    out.extend(self.finalize(s2, root_accounts, depth + 1))
                if not out:
                    self.dropped.append("forcing %s: no result consistent with the path (%d results, %d writes)" % (
                        short(o[1]), len(res), len(st.writes)))
                return out
        recs = []
        for w in st.writes:
            acc = self.resolve(w["account"], st)
            arr, idx = acc[1][1], acc[1][2]
            rec = {"account": "accounts[%s]" % self.canon_index(idx) if arr == root_accounts else
                   "OTHER[%s]" % self.canon(arr), "where": "%s line %d" % (w["def"], w["line"])}
            if w["form"] == "L":
                rec.update(lamports=True, value=self.canon(self.resolve(w["value"], st))[:80])
            elif w["form"] == "Z":
                rec.update(range=["0", "len"], bytes="0 (whole data)")
            else:
                rec.update(range=[self.canon_aff(self.to_aff(self.resolve(w["start"], st))),
                                  self.canon_aff(self.to_aff(self.resolve(w["end"], st)))],
                           bytes=self.canon(self.resolve(w["bytes"], st))[:80])
            recs.append(rec)
        return [(st, recs)]

    def canon_index(self, idx):
        a = self.to_aff(idx)
        c = aff_const(a)
        return str(c) if c is not None else "@" + self.canon_aff(a)

    def canon_aff(self, a):
        d = aff_d(a)
        parts = []
        for k in sorted((k for k in d if k != ""), key=lambda k: self.canon(k[1])):
            nm = self.canon(k[1])
            parts.append(nm if d[k] == 1 else "%d*%s" % (d[k], nm))
        c = d.get("", 0)
        if c or not parts:
            parts.insert(0, str(c))
        return " + ".join(parts)

    def canon(self, v):
        if v[0] == "aff":
            return self.canon_aff(v)
        if v[0] == "ctor":
            return short(v[1]) + ("(%s)" % ", ".join(self.canon(x) for x in v[2]) if v[2] else "")
        if v[0] != "sym":
            return str(v[0])
        t = v[1]
        tk = t[0]
        if tk == "param":
            return t[1]
        if tk == "field":
            inner = t[1]
            if inner[0] == "sym" and inner[1][0] in ("payload", "field") and not (
                    inner[1][0] == "payload" and short(inner[1][2]) in ("Ok", "Continue", "some")):
                return self.canon(inner) + "." + t[2]
            return t[2]
        if tk == "payload":
            if short(t[2]) in ("Ok", "Continue", "some"):
                return self.canon(t[1])
            return "%s.%s" % (short(t[2]), re.sub(r"\d+$", "", t[4]))
        if tk == "proj":
            return "%s#%d" % (self.canon(t[1]), t[2])
        if tk == "opq":
            return short(t[1]) + "()"
        if tk == "app":
            return short(t[1]) + "(..)"
        if tk == "glob":
            return short(t[1])
        if tk == "index":
            return "%s[%s]" % (self.canon(t[1]), self.canon(t[2]))
        return tk


def wkey(w):
    """the comparison key of one write: account and byte range, or account and lamports"""
    if w.get("lamports"):
        return "%s lamports" % w["account"]
    return "%s [%s, %s)" % (w["account"], w["range"][0], w["range"][1])


def outcome(engine, st, v):
    r = engine.resolve(v, st)
    if r[0] == "tuple":
        r = r[1][0]
    if r[0] == "ctor":
        return "ok" if short(r[1]) == "Ok" else ("err" if short(r[1]) == "Err" else "unknown")
    c = st.cons.get(r)
    if c and c[0] == "ctor":
        return "ok" if short(c[1]) == "Ok" else "err"
    if r[0] == "sym" and r[1][0] == "bres":
        return "ok-or-last-write-err"
    return "unknown"


def run_root(engine, root):
    if root not in engine.trees:
        raise Unsupported("root %s not found" % root)
    args = [sym(("param", p)) for p in engine.params[root]]
    if "accounts" not in engine.params[root]:
        raise Unsupported("root %s has no parameter named accounts" % root)
    accounts = sym(("param", "accounts"))
    engine.visited.add(root)
    res = engine.run_def(root, args, State(), 0)
    if len(res) > MAX_PATHS:
        raise Unsupported("more than %d paths" % MAX_PATHS)
    out = []
    for st, kind, v in res:
        oc = "fail" if kind == "fail" else outcome(engine, st, v)
        for st2, recs in engine.finalize(st, accounts):
            labels = sorted({short(c[1]) for c in st2.cons.values() if c[0] == "ctor"})
            out.append({"outcome": oc, "writes": recs, "constructors": labels, "trace": st2.trace})
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--funs", action="append", required=True)
    ap.add_argument("--types", required=True)
    ap.add_argument("--write", required=True)
    ap.add_argument("--root", required=True)
    ap.add_argument("--json")
    ap.add_argument("--no-force", default="", help="definitions whose results stay opaque (last name segment)")
    a = ap.parse_args()
    eng = Engine(a.funs, a.types, a.write.split(","))
    eng.no_force = set(x for x in a.no_force.split(",") if x)
    allres = {}
    for root in a.root.split(","):
        paths = run_root(eng, root)
        allres[root] = paths
        seqs = {}
        for p in paths:
            key = (p["outcome"], tuple(wkey(w) for w in p["writes"]))
            seqs.setdefault(key, []).append(p)
        print("== %s: %d paths, %d distinct (outcome, write sequence)" % (root, len(paths), len(seqs)))
        for (oc, seq), ps in sorted(seqs.items()):
            labs = sorted({"/".join(p["constructors"]) for p in ps})
            print("  %-22s x%-4d %s" % (oc, len(ps), "; ".join(seq) if seq else "(no write)"))
    if a.json:
        Path(a.json).write_text(json.dumps(allres, indent=1, default=str))


if __name__ == "__main__":
    main()
