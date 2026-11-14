#!/usr/bin/env python3
"""Y3: the account-write sequence of each deployed Pool handler, read from the frozen source text (3d700effcab).
A tool record, not a proof.

What it derives. For each of the four deployed Pool handlers (the dispatch targets of AS8I, AS8C, AS8D, ASQ8), every
path through the handler's write region and, on each path, the account writes in program order. A write is an
account (an index into the handler's `accounts`), a byte range, or lamports. Nothing from any emission is read.

How. The source is read as text with a small fixed grammar (no Rust parser, no compiler):
1. Comments are blanked; functions are located by `fn NAME`; `#[cfg(test)]` modules and items whose `cfg` is false
   at the deployed features are skipped.
2. Every non-test site of `try_borrow_mut_data`, `try_borrow_mut_lamports`, `.data.borrow_mut()`,
   `.lamports.borrow_mut()` in the Pool sources is listed with its function. Each must lie in one of the handlers'
   write functions, or in a function named in EXCLUDED (with the reason), or the script stops.
3. The write function of a handler is the handler itself if it borrows mutably, else the one function it calls that
   does. Its body is split into statements. Before the first mutable borrow only bindings of account references are
   read (`&accounts[E]`, `accounts.get(E).ok_or(..)?`, `accounts.first().ok_or(..)?`, `&accounts[A..B]`, an account
   variable, or a `match` whose arms end in one of these). From the first mutable borrow to the end of the function
   every statement must be one of: a guard (`let mut G = A.try_borrow_mut_data()?;`, or a `Vec` filled by a `for` of
   `push(X.try_borrow_mut_data()?)`), a write (`G.copy_from_slice(S)`, `G[A..B].copy_from_slice(S)`, `G[K] = V`,
   `G.fill(0)`), a `for` over a constant range or over `R.iter().enumerate()` with a literal slice `R` (unrolled),
   a `match` (one path per arm; an earlier binding by a `match` on the same scrutinee text takes that arm's value), a
   call of a function whose first parameter is `&mut [u8]` (inlined), `debug_assert*!` (compiled out in the release
   build), `set_return_data(..)` (not an account write), `Ok(())`, or another call statement whose text contains no
   write form (recorded as "other": a CPI or a check). Anything else stops the script.
4. A whole-guard `copy_from_slice(S)` writes `0..len(S)` (it panics unless the lengths are equal); `len(S)` is the
   array length in the type of S: the return type of the function that produced it, of the method called, or of the
   struct field, read from the source. Constants are evaluated from `const` items of the Pool and statement crates.

Normalisation (stated, and printed beside the raw sequence; the gate compares against the normalised form):
 N1  `fill(0)` of an account that the frozen handler has checked entirely zero earlier on the same path is a no-op on
     the account's bytes. Applied only where the arm or the layout planner of that path calls one of ZERO_CHECKS on
     that account (checked textually; the call sites are printed).
 N2  A run of consecutive writes to one account, with no other statement between them, following N1 on that account,
     writes bytes that were zero; the run equals one write of its hull [0, max end) with the written bytes and zero
     elsewhere. (X2c, write-boundary.md, "What differs" item 2: the fresh page prefix.)
No other rule is applied. Same-page appends, lane, master, checkpoint and marker writes are compared raw.

usage: y3_frozen_writes.py <tree> <out.json> [source label]
       (<tree> holds programs/aspis-pool/{src,Cargo.toml} and crates/aspis-statement/src)
"""
import json
import re
import sys
from pathlib import Path

# The Pool's configured features (X7 config fv_emit_cfg_pool.json); the resolved set is their closure under the
# [features] table of programs/aspis-pool/Cargo.toml in the tree read (set in main()).
CONFIGURED_FEATURES = ["r1-split-checkpoint", "pair-forest-source-invariant-audit",
                       "pair-forest-source-result-invariant-audit"]
DEPLOYED_FEATURES = set()


def resolve_features(cargo_toml):
    text = Path(cargo_toml).read_text()
    sec = re.search(r"^\[features\]\s*$(.*?)(?=^\[|\Z)", text, re.M | re.S).group(1)
    sec = re.sub(r"#[^\n]*", "", sec)
    table = {m.group(1): re.findall(r'"([^"]+)"', m.group(2))
             for m in re.finditer(r"^([A-Za-z0-9_-]+)\s*=\s*\[(.*?)\]", sec, re.M | re.S)}
    out, todo = set(), list(CONFIGURED_FEATURES)
    while todo:
        f = todo.pop()
        if f in out:
            continue
        if f not in table:
            raise Stop("feature %s not in %s" % (f, cargo_toml))
        out.add(f)
        todo.extend(x for x in table[f] if "/" not in x and not x.startswith("dep:"))
    return out
# The four handlers the deployed dispatch calls (processor.rs `dispatch_pool_instruction_v1`), with their tags.
HANDLERS = [("AS8I", "process_pair_forest_initialize_with_runtime_v1"),
            ("AS8C", "process_pair_forest_checkpoint_with_runtime_v1"),
            ("AS8D", "process_pair_forest_deposit_with_runtime_v1"),
            ("ASQ8", "process_pair_forest_terminal_v1")]
# Mutable-borrow sites outside the handlers, and why they are not part of a deployed handler.
EXCLUDED = {
    "process_pair_private_transfer_with_verifier_v1":
        "legacy pair_processor.rs route, reached only under feature pair-afterstate-evidence (off at deployment); "
        "no emitted definition (X2c emission check a)",
    "process_pair_withdrawal_with_verifier_v1":
        "legacy pair_processor.rs route, reached only under feature pair-afterstate-evidence (off at deployment); "
        "no emitted definition (X2c emission check a)",
}
ZERO_CHECKS = ("require_program_owned_zeroed", "account_is_zeroed_program_page")
MUT_SITES = re.compile(r"try_borrow_mut_data\s*\(|try_borrow_mut_lamports\s*\(|\.data\.borrow_mut\s*\(|"
                       r"\.lamports\.borrow_mut\s*\(")
WRITE_FORMS = re.compile(r"copy_from_slice|\.fill\s*\(|try_borrow_mut|borrow_mut\s*\(|"
                         r"^\s*[A-Za-z_][A-Za-z0-9_.]*\s*\[[^\]]*\]\s*=[^=]|^\s*\*+\s*[A-Za-z_(]", re.M)


class Stop(Exception):
    pass


# ---------------------------------------------------------------- source text
def blank_comments(t):
    out, i, n = list(t), 0, len(t)
    while i < n:
        c = t[i]
        if c == '"' or (c == 'b' and i + 1 < n and t[i + 1] == '"'):
            j = i + (2 if c == 'b' else 1)
            while j < n and t[j] != '"':
                j += 2 if t[j] == '\\' else 1
            i = j + 1
            continue
        if t.startswith("//", i):
            j = t.find("\n", i)
            j = n if j < 0 else j
            for k in range(i, j):
                out[k] = " "
            i = j
            continue
        if t.startswith("/*", i):
            j = t.find("*/", i) + 2
            for k in range(i, j):
                if out[k] != "\n":
                    out[k] = " "
            i = j
            continue
        i += 1
    return "".join(out)


def match_close(t, i):
    """index of the bracket closing the one at t[i]"""
    pairs = {"(": ")", "[": "]", "{": "}"}
    stack = [pairs[t[i]]]
    j = i + 1
    while j < len(t):
        c = t[j]
        if c == '"':
            j += 1
            while t[j] != '"':
                j += 2 if t[j] == "\\" else 1
        elif c in pairs:
            stack.append(pairs[c])
        elif c in ")]}":
            if c != stack.pop():
                raise Stop("unbalanced bracket at %d" % j)
            if not stack:
                return j
        j += 1
    raise Stop("no closing bracket")


def cfg_true(expr):
    expr = expr.strip()
    m = re.fullmatch(r'feature\s*=\s*"([^"]+)"', expr)
    if m:
        return m.group(1) in DEPLOYED_FEATURES
    if expr == "test":
        return False
    m = re.fullmatch(r'(not|any|all)\s*\((.*)\)', expr, re.S)
    if m:
        parts, depth, cur = [], 0, ""
        for c in m.group(2):
            if c == "," and depth == 0:
                parts.append(cur)
                cur = ""
                continue
            depth += c == "("
            depth -= c == ")"
            cur += c
        if cur.strip():
            parts.append(cur)
        vals = [cfg_true(p) for p in parts]
        return {"not": lambda v: not v[0], "any": any, "all": all}[m.group(1)](vals)
    m = re.fullmatch(r'target_os\s*=\s*"([^"]+)"', expr)
    if m:
        return m.group(1) == "solana"   # the deployed build
    raise Stop("cfg not understood: %s" % expr)


class Src:
    def __init__(self, path, rel):
        self.rel = rel
        self.raw = Path(path).read_text()
        self.t = blank_comments(self.raw)
        self.excluded = []        # (start, end) of cfg(test) / false-cfg items
        for m in re.finditer(r"#\[cfg\((.*?)\)\]\s*(?:#\[[^\]]*\]\s*)*(?:pub(?:\([^)]*\))?\s+)?"
                             r"(mod|fn|impl|const|static|struct|enum|use)\b", self.t, re.S):
            try:
                ok = cfg_true(m.group(1))
            except Stop:
                ok = True
            if ok:
                continue
            k = self.t.find("{", m.end())
            semi = self.t.find(";", m.end())
            end = match_close(self.t, k) if (k >= 0 and (semi < 0 or k < semi or m.group(2) in ("mod", "fn", "impl")))\
                else semi
            self.excluded.append((m.start(), end))
        self.fns = {}
        for m in re.finditer(r"\bfn\s+([A-Za-z_][A-Za-z0-9_]*)\s*(<[^{;]*?>)?\s*\(", self.t):
            if self.is_excluded(m.start()):
                continue
            p = m.end() - 1
            pe = match_close(self.t, p)
            b, j = None, pe + 1
            while j < len(self.t):      # the body's '{', or a ';' (a declaration), at bracket depth 0
                c = self.t[j]
                if c in "([":
                    j = match_close(self.t, j) + 1
                    continue
                if c == "{":
                    b = j
                    break
                if c == ";":
                    break
                j += 1
            if b is None:
                continue
            be = match_close(self.t, b)
            self.fns.setdefault(m.group(1), []).append(
                {"name": m.group(1), "start": m.start(), "params": self.t[p + 1:pe], "sig": self.t[pe + 1:b],
                 "body": (b + 1, be), "src": self})

    def is_excluded(self, pos):
        return any(a <= pos <= b for a, b in self.excluded)

    def line(self, pos):
        return self.t.count("\n", 0, pos) + 1


# ---------------------------------------------------------------- statements
BLOCK_KW = re.compile(r"(for|while|loop|if|match|unsafe)\b")


def split_stmts(t, a, b):
    """statements of the block body t[a:b]: (text, start, end); attributes are kept with their statement"""
    out, i = [], a
    while True:
        while i < b and t[i].isspace():
            i += 1
        if i >= b:
            return out
        s = i
        while t.startswith("#[", i):
            i = match_close(t, i + 1) + 1
            while i < b and t[i].isspace():
                i += 1
        if BLOCK_KW.match(t, i) or t[i] == "{":
            # a block statement: up to its last closing brace (for if: through else chains)
            j = i
            while True:
                k = t.find("{", j)
                e = match_close(t, k)
                j = e + 1
                m = re.match(r"\s*else\b", t[j:b])
                if t.startswith("if", i) and m:
                    j += m.end()
                    continue
                break
            m = re.match(r"\s*;", t[j:b])
            if m:
                j += m.end()
            out.append((t[s:j], s, j))
            i = j
            continue
        j, depth = i, 0
        while j < b:
            c = t[j]
            if c in "([{":
                j = match_close(t, j) + 1
                continue
            if c == '"':
                j += 1
                while t[j] != '"':
                    j += 2 if t[j] == "\\" else 1
            if c == ";":
                break
            j += 1
        out.append((t[s:j + 1] if j < b else t[s:b], s, min(j + 1, b)))
        i = j + 1


def strip_attrs(text):
    attrs = []
    text = text.strip()
    while text.startswith("#["):
        e = match_close(text, 1)
        attrs.append(text[2:e])
        text = text[e + 1:].strip()
    for a in attrs:
        m = re.fullmatch(r"cfg\((.*)\)", a.strip(), re.S)
        if m and not cfg_true(m.group(1)):
            return None
    return text


def parse_match(text):
    """match SCRUT { arms } -> (scrut, [(pattern, body_text, is_block)])"""
    m = re.match(r"match\s+", text)
    k = text.find("{", m.end())
    scrut = text[m.end():k].strip()
    e = match_close(text, k)
    body = text[k + 1:e]
    arms, i = [], 0
    while True:
        while i < len(body) and (body[i].isspace() or body[i] == ","):
            i += 1
        if i >= len(body):
            return scrut, arms
        j = body.find("=>", i)
        pat = body[i:j].strip()
        i = j + 2
        while body[i].isspace():
            i += 1
        if body[i] == "{":
            e2 = match_close(body, i)
            arms.append((pat, body[i + 1:e2], True))
            i = e2 + 1
        else:
            j, depth = i, 0
            while j < len(body):
                c = body[j]
                if c in "([{":
                    j = match_close(body, j) + 1
                    continue
                if c == ",":
                    break
                j += 1
            arms.append((pat, body[i:j], False))
            i = j + 1


def pattern_variants(pat):
    """[(variant short name, {bound name: canonical symbol})] for `A::V { x, .. } | A::W(y)`"""
    out = []
    for alt in re.split(r"\s\|\s", pat):
        alt = alt.strip()
        m = re.match(r"([A-Za-z_][A-Za-z0-9_:]*)\s*(.*)$", alt, re.S)
        v = m.group(1).split("::")[-1]
        rest = m.group(2).strip()
        binds = {}
        if rest.startswith("{"):
            for f in rest[1:-1].split(","):
                f = f.strip()
                if not f or f == "..":
                    continue
                if ":" in f:
                    fld, nm = [x.strip() for x in f.split(":", 1)]
                else:
                    fld = nm = f
                if nm != "_":
                    binds[nm] = "%s.%s" % (v, fld)
        elif rest.startswith("("):
            for nm in rest[1:-1].split(","):
                nm = nm.strip()
                if nm and nm != "_" and nm != "..":
                    binds[nm] = "%s.%s" % (v, nm)
        out.append((v, binds))
    return out


# ---------------------------------------------------------------- values
class Aff:
    """affine integer expression: {atom: coeff}, '' is the constant"""

    def __init__(self, d=None):
        self.d = {k: v for k, v in (d or {}).items() if v != 0}

    @staticmethod
    def c(n):
        return Aff({"": n})

    @staticmethod
    def atom(a):
        return Aff({a: 1})

    def const(self):
        return self.d.get("", 0) if set(self.d) <= {""} else None

    def __add__(self, o):
        d = dict(self.d)
        for k, v in o.d.items():
            d[k] = d.get(k, 0) + v
        return Aff(d)

    def __sub__(self, o):
        return self + Aff({k: -v for k, v in o.d.items()})

    def __mul__(self, o):
        if o.const() is not None:
            return Aff({k: v * o.const() for k, v in self.d.items()})
        if self.const() is not None:
            return o * self
        raise Stop("non-affine product")

    def __str__(self):
        parts = []
        for k in sorted(k for k in self.d if k):
            v = self.d[k]
            parts.append(k if v == 1 else "%d*%s" % (v, k))
        c = self.d.get("", 0)
        if c or not parts:
            parts.insert(0, str(c))
        return " + ".join(parts)


class Ctx:
    def __init__(self, srcs):
        self.srcs = srcs
        self.consts = {}
        for s in srcs:
            for m in re.finditer(r"\bconst\s+([A-Z_][A-Z0-9_]*)\s*:\s*([^=]+?)=\s*([^;]+);", s.t):
                if s.is_excluded(m.start()):
                    continue
                self.consts.setdefault(m.group(1), []).append((m.group(3).strip(), s.rel, s.line(m.start())))
        self.cache = {}
        self.used_consts = {}

    def const(self, name):
        if name in self.cache:
            return self.cache[name]
        defs = self.consts.get(name)
        if not defs:
            raise Stop("constant %s not found" % name)
        vals = set()
        for e, rel, ln in defs:
            try:
                vals.add(self.eval_int(e).const())
            except Stop:
                pass
        vals.discard(None)
        if len(vals) != 1:
            raise Stop("constant %s: values %s" % (name, vals))
        v = vals.pop()
        self.cache[name] = v
        self.used_consts[name] = (v, ["%s:%d" % (rel, ln) for _, rel, ln in defs])
        return v

    def eval_int(self, e, env=None):
        toks = re.findall(r"0x[0-9a-fA-F_]+|\d[\d_]*(?:usize|u64|u32|u16|u8)?|[A-Za-z_][A-Za-z0-9_]*(?:::[A-Za-z_][A-Za-z0-9_]*)*"
                          r"(?:\.[A-Za-z_][A-Za-z0-9_]*)*|<<|>>|[-+*/()]|\S", e)
        pos = [0]

        def peek():
            return toks[pos[0]] if pos[0] < len(toks) else None

        def take():
            pos[0] += 1
            return toks[pos[0] - 1]

        def atom():
            t = take()
            if t == "(":
                v = expr()
                take()
                return v
            if re.fullmatch(r"0x[0-9a-fA-F_]+", t):
                return Aff.c(int(t.replace("_", ""), 16))
            if re.fullmatch(r"\d[\d_]*(?:usize|u64|u32|u16|u8)?", t):
                return Aff.c(int(re.sub(r"(usize|u64|u32|u16|u8)$", "", t).replace("_", "")))
            if t in ("usize::from", "u64::from", "u32::from"):
                take()
                v = expr()
                take()
                return v
            if env is not None and t.split(".")[0] in env:
                head, *fields = t.split(".")
                v = env[head]
                if isinstance(v, Aff) and not fields:
                    return v
                if isinstance(v, str):     # a symbol: field access extends its name
                    return Aff.atom(".".join([v] + fields))
                raise Stop("value of %s not an integer" % t)
            if re.fullmatch(r"[A-Z_][A-Z0-9_]*", t.split("::")[-1]) and "." not in t:
                return Aff.c(self.const(t.split("::")[-1]))
            raise Stop("cannot evaluate %r in %r" % (t, e))

        def postfix():
            v = atom()
            while peek() == "as":
                take()
                take()
            return v

        def term():
            v = postfix()
            while peek() in ("*",):
                take()
                v = v * postfix()
            return v

        def shift():
            v = sum_()
            while peek() in ("<<",):
                take()
                r = sum_()
                v = Aff.c(v.const() << r.const())
            return v

        def sum_():
            v = term()
            while peek() in ("+", "-"):
                op = take()
                r = term()
                v = v + r if op == "+" else v - r
            return v

        expr = shift
        v = expr()
        if pos[0] != len(toks):
            raise Stop("trailing tokens in %r" % e)
        return v

    def fn(self, name):
        cands = [f for s in self.srcs for f in s.fns.get(name, [])]
        if len(cands) != 1:
            raise Stop("function %s: %d definitions" % (name, len(cands)))
        return cands[0]

    def array_len_of_type(self, ty, index=None):
        ty = ty.strip()
        m = re.match(r"Result\s*<(.*)>$", ty, re.S)
        if m:
            inner, depth, cut = m.group(1), 0, None
            for k, c in enumerate(inner):
                depth += c in "<(["
                depth -= c in ">)]"
                if c == "," and depth == 0:
                    cut = k
            ty = inner[:cut] if cut is not None else inner
            ty = ty.strip()
        if ty.startswith("(") and index is not None:
            parts, depth, cur = [], 0, ""
            for c in ty.strip()[1:-1]:
                if c == "," and depth == 0:
                    parts.append(cur)
                    cur = ""
                    continue
                depth += c in "<(["
                depth -= c in ">)]"
                cur += c
            if cur.strip():
                parts.append(cur)
            ty = parts[index].strip()
        m = re.search(r"\[u8;\s*([A-Za-z0-9_:]+)\s*\]", ty)
        if not m:
            raise Stop("no byte array in type %s" % ty)
        return self.const(m.group(1).split("::")[-1]), m.group(1).split("::")[-1]

    def src_len(self, src, fnrec):
        """array length of the bytes source expression of a whole-guard copy, with the evidence used"""
        e = src.strip()
        e = re.sub(r"^&\s*", "", e)
        e = re.sub(r"\.as_ref\(\)$", "", e)
        body = fnrec["src"].t[fnrec["body"][0]:fnrec["body"][1]]
        m = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\[[^\]]+\]", e)
        if m:   # element of a Vec filled by push(CALL(..)?)
            v = m.group(1)
            pm = re.search(r"\b%s\.push\(\s*([A-Za-z_][A-Za-z0-9_]*)\s*\(" % v, body)
            if not pm:
                raise Stop("no push into %s" % v)
            f = self.fn(pm.group(1))
            n, c = self.array_len_of_type(re.sub(r"^\s*->", "", f["sig"]).strip())
            return n, "%s: element pushed from %s() -> ...[u8; %s] (%s:%d)" % (e, pm.group(1), c, f["src"].rel,
                                                                                f["src"].line(f["start"]))
        m = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\.([A-Za-z_][A-Za-z0-9_]*)\(\)", e)
        if m:   # method call: every method of that name must give the same length
            fs = [f for s in self.srcs for f in s.fns.get(m.group(2), [])]
            lens = {self.array_len_of_type(re.sub(r"^\s*->", "", f["sig"]).strip()) for f in fs}
            if len(lens) != 1:
                raise Stop("method %s: lengths %s" % (m.group(2), lens))
            n, c = lens.pop()
            return n, "%s: method %s() -> [u8; %s] (%s)" % (e, m.group(2), c, ", ".join(
                "%s:%d" % (f["src"].rel, f["src"].line(f["start"])) for f in fs))
        m = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\.([A-Za-z_][A-Za-z0-9_]*)", e)
        if m:   # struct field: every declaration of a field of that name
            decls = []
            for s in self.srcs:
                for dm in re.finditer(r"(?:pub(?:\([^)]*\))?\s+)?\b%s\s*:\s*([^,\n}]+)" % m.group(2), s.t):
                    if "[u8;" in dm.group(1) and not s.is_excluded(dm.start()):
                        decls.append((dm.group(1), s.rel, s.line(dm.start())))
            lens = {self.array_len_of_type(d[0]) for d in decls}
            if len(lens) != 1:
                raise Stop("field %s: types %s" % (m.group(2), decls))
            n, c = lens.pop()
            return n, "%s: field %s: [u8; %s] (%s)" % (e, m.group(2), c, ", ".join("%s:%d" % d[1:] for d in decls))
        m = re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", e)
        if m:   # a local bound by let NAME = CALL(..)? or let (.., NAME, ..) = CALL(..)?
            for lm in re.finditer(r"let\s+(\(?[^=]*?\)?)\s*=\s*([A-Za-z_][A-Za-z0-9_]*)\s*\(", body):
                names = [x.strip() for x in lm.group(1).strip("() ").split(",")]
                names = [re.sub(r"^mut\s+", "", x) for x in names]
                if e in names:
                    f = self.fn(lm.group(2))
                    idx = names.index(e) if lm.group(1).strip().startswith("(") else None
                    n, c = self.array_len_of_type(re.sub(r"^\s*->", "", f["sig"]).strip(), idx)
                    return n, "%s: bound from %s() -> ...[u8; %s]%s (%s:%d)" % (
                        e, lm.group(2), c, "" if idx is None else " (tuple item %d)" % idx, f["src"].rel,
                        f["src"].line(f["start"]))
            raise Stop("no binding for %s" % e)
        raise Stop("bytes source not understood: %s" % src)


# ---------------------------------------------------------------- the interpreter
class Path_:
    def __init__(self):
        self.choice = {}       # match scrutinee text -> (variant, binds)
        self.events = []       # ('write', acct, start Aff, end Aff or 'len', bytes, where) | ('other', text, where)
        self.label = []

    def fork(self):
        p = Path_()
        p.choice = dict(self.choice)
        p.events = list(self.events)
        p.label = list(self.label)
        return p


class Handler:
    def __init__(self, ctx, fnrec, tag, root):
        self.ctx, self.f, self.tag, self.root = ctx, fnrec, tag, root
        self.s = fnrec["src"]
        self.acc = {}         # name -> account value: int Aff, symbol str, or ('match', scrut, {variant: value})
        self.slices = {}      # name -> (start int, end int)
        self.syms = {}        # name -> the function whose result it is (opaque records such as `layout`)
        self.used_syms = {}   # those of them a write's account or range is named from
        self.guards = {}      # guard name -> account value
        self.gvecs = {}       # vec name -> [account value]
        self.zero_checks = {}  # (scrut, variant) or None -> [account names checked zero]

    def where(self, pos):
        return "%s:%d" % (self.s.rel, self.s.line(pos))

    def acct_expr(self, e, local=None):
        e = e.strip()
        env = dict(self.acc)
        if local:
            env.update(local)
        m = re.fullmatch(r"&\s*accounts\s*\[(.*)\]", e, re.S)
        if m and ".." not in m.group(1):
            return self.index_value(m.group(1), local)
        m = re.fullmatch(r"accounts\s*\.\s*get\s*\((.*?)\)\s*\.\s*ok_or\(.*\)\s*\?", e, re.S)
        if m:
            return self.index_value(m.group(1), local)
        if re.fullmatch(r"accounts\s*\.\s*first\s*\(\s*\)\s*\.\s*ok_or\(.*\)\s*\?", e, re.S):
            return Aff.c(0)
        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", e) and e in env:
            return env[e]
        return None

    def index_value(self, e, local=None):
        e = e.strip()
        loc = dict(local or {})
        for nm, prefix in self.syms.items():
            if re.match(r"%s\.[A-Za-z_]" % nm, e):
                self.used_syms[nm] = prefix
                return Aff.atom(e.split(".", 1)[1])     # a field of an opaque record: named by the field
        return self.ctx.eval_int(e, loc)

    def read_bindings(self, a, b):
        """bindings of account references before the write region (top level of the function body)"""
        for text, s, e in split_stmts(self.s.t, a, b):
            t = strip_attrs(text)
            if t is None:
                continue
            m = re.match(r"let\s+(mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.*);$", t, re.S)
            if not m:
                continue
            name, rhs = m.group(2), m.group(3).strip()
            sm = re.fullmatch(r"&\s*accounts\s*\[(.*)\.\.(.*)\]", rhs, re.S)
            if sm:
                try:
                    self.slices[name] = (self.ctx.eval_int(sm.group(1)).const(),
                                         self.ctx.eval_int(sm.group(2)).const())
                except Stop:
                    pass            # a slice with a data-dependent bound (token accounts): never written
                continue
            if rhs.startswith("match "):
                scrut, arms = parse_match(rhs)
                vals = {}
                for pat, body, blk in arms:
                    tail, local, zc = body.strip(), {}, []
                    for v, binds in pattern_variants(pat):
                        local.update({k: s2 for k, s2 in binds.items()})
                    if blk:
                        bs = self.s.t.find(body)
                        st = split_stmts(body, 0, len(body))
                        for t2, _, _ in st[:-1]:
                            m2 = re.match(r"let\s+(mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.*);$", t2.strip(), re.S)
                            if m2:
                                v2 = self.acct_expr(m2.group(3), local)
                                if v2 is not None:
                                    local[m2.group(2)] = v2
                            for zm in re.finditer(r"\b(%s)\s*\(\s*([A-Za-z_][A-Za-z0-9_]*)" % "|".join(ZERO_CHECKS),
                                                  t2):
                                zc.append((zm.group(1), zm.group(2)))
                        tail = st[-1][0].strip() if st else ""
                    v = self.acct_expr(tail, {k: (Aff.atom(x) if isinstance(x, str) else x)
                                              for k, x in local.items()})
                    if v is None:
                        vals = None
                        break
                    for var, _ in pattern_variants(pat):
                        vals[var] = v
                        self.zero_checks[(scrut, var)] = [(fnm, self.acc_name(a2, local)) for fnm, a2 in zc]
                if vals is not None:
                    self.acc[name] = ("match", scrut, vals)
                continue
            try:
                v = self.acct_expr(rhs)
            except Stop:
                v = None
            if v is not None:
                self.acc[name] = v
                continue
            cm = re.match(r"([A-Za-z_][A-Za-z0-9_]*)\s*\(", rhs)
            if cm and rhs.endswith("?"):
                self.syms[name] = cm.group(1)        # an opaque record produced by a call (e.g. the layout)

    def acc_name(self, nm, local):
        v = local.get(nm, self.acc.get(nm))
        return acct_str(v) if v is not None else nm

    def resolve(self, v, path):
        if isinstance(v, tuple) and v[0] == "match":
            if v[1] not in path.choice:
                raise Stop("account depends on the match on %s, which this path has not taken" % v[1])
            return v[2][path.choice[v[1]][0]]
        return v

    def run(self, a, b):
        stmts = split_stmts(self.s.t, a, b)
        first = next(k for k, (t, _, _) in enumerate(stmts) if "try_borrow_mut" in t)
        self.read_bindings(a, stmts[first][1])
        self.region = (stmts[first][1], b)
        paths = self.walk([(t, s) for t, s, _ in stmts[first:]], [Path_()], {})
        return paths

    def walk(self, stmts, paths, env, data=None):
        for text, pos in stmts:
            paths = self.stmt(text, pos, paths, env, data)
        return paths

    def stmt(self, text, pos, paths, env, data):
        t = strip_attrs(text)
        if t is None or t == ";":
            return paths
        t = t.rstrip(";").strip() if not t.startswith("match") else t.strip()
        w = self.where(pos)
        # guards
        m = re.fullmatch(r"let\s+mut\s+([A-Za-z_][A-Za-z0-9_]*)\s*=\s*([A-Za-z_][A-Za-z0-9_]*)\s*\.\s*"
                         r"try_borrow_mut_data\s*\(\s*\)\s*\?", t)
        if m:
            self.guards[m.group(1)] = self.acc[m.group(2)]
            return paths
        m = re.fullmatch(r"let\s+mut\s+([A-Za-z_][A-Za-z0-9_]*)\s*=\s*Vec::with_capacity\(.*\)", t, re.S)
        if m:
            self.gvecs[m.group(1)] = []
            return paths
        m = re.fullmatch(r"for\s+([A-Za-z_][A-Za-z0-9_]*)\s+in\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{\s*"
                         r"([A-Za-z_][A-Za-z0-9_]*)\.push\(\s*\1\.try_borrow_mut_data\(\)\?\s*\);\s*\}", t, re.S)
        if m and m.group(2) in self.slices and m.group(3) in self.gvecs:
            a0, a1 = self.slices[m.group(2)]
            self.gvecs[m.group(3)] = [Aff.c(k) for k in range(a0, a1)]
            return paths
        if t.startswith("debug_assert"):
            return paths
        if t == "Ok(())":
            return paths
        # writes
        out = []
        for p in paths:
            out.extend(self.write_or_other(t, pos, p, env, data, w))
        return out

    def guard_acct(self, g, env, data, p):
        if g == "data" and data is not None:
            return self.resolve(data, p)
        if g in env and isinstance(env[g], tuple) and env[g][0] == "guard":
            return self.resolve(env[g][1], p)
        if g in self.guards:
            return self.resolve(self.guards[g], p)
        return None

    def write_or_other(self, t, pos, p, env, data, w):
        m = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*\.\s*copy_from_slice\s*\((.*)\)", t, re.S)
        if m and self.guard_acct(m.group(1), env, data, p) is not None:
            n, why = self.ctx.src_len(m.group(2), self.f)
            p.events.append(("write", self.guard_acct(m.group(1), env, data, p), Aff.c(0), Aff.c(n),
                             m.group(2).strip(), w, why))
            return [p]
        m = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*\[\s*([A-Za-z_][A-Za-z0-9_]*)\s*\]\s*\.\s*copy_from_slice\s*\((.*)\)",
                         t, re.S)
        if m and m.group(1) in self.gvecs:
            k = env[m.group(2)].const()
            n, why = self.ctx.src_len(m.group(3), self.f)
            p.events.append(("write", self.gvecs[m.group(1)][k], Aff.c(0), Aff.c(n),
                             re.sub(r"\b%s\b" % m.group(2), str(k), m.group(3).strip()), w, why))
            return [p]
        m = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*\[\s*(.*?)\s*\.\.\s*(.*?)\s*\]\s*\.\s*copy_from_slice\s*\((.*)\)",
                         t, re.S)
        if m and self.guard_acct(m.group(1), env, data, p) is not None:
            a = self.ctx.eval_int(m.group(2), env) if m.group(2) else Aff.c(0)
            b = self.ctx.eval_int(m.group(3), env)
            p.events.append(("write", self.guard_acct(m.group(1), env, data, p), a, b, m.group(4).strip(), w, ""))
            return [p]
        m = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*\[\s*([^\]]+?)\s*\]\s*=\s*(.*)", t, re.S)
        if m and self.guard_acct(m.group(1), env, data, p) is not None and ".." not in m.group(2):
            k = self.ctx.eval_int(m.group(2), env)
            p.events.append(("write", self.guard_acct(m.group(1), env, data, p), k, k + Aff.c(1),
                             m.group(3).strip(), w, ""))
            return [p]
        m = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*\.\s*fill\s*\(\s*0\s*\)", t)
        if m and self.guard_acct(m.group(1), env, data, p) is not None:
            p.events.append(("write", self.guard_acct(m.group(1), env, data, p), Aff.c(0), "len", "0 (fill)", w, ""))
            return [p]
        # loops
        m = re.fullmatch(r"for\s+([A-Za-z_][A-Za-z0-9_]*)\s+in\s+(.*?)\.\.(.*?)\s*\{(.*)\}", t, re.S)
        if m:
            lo, hi = self.ctx.eval_int(m.group(2), env).const(), self.ctx.eval_int(m.group(3), env).const()
            body = m.group(4)
            ps = [p]
            for k in range(lo, hi):
                e2 = dict(env)
                e2[m.group(1)] = Aff.c(k)
                ps = self.walk([(x, pos) for x, _, _ in split_stmts(body, 0, len(body))], ps, e2, data)
            return ps
        m = re.fullmatch(r"for\s+\(\s*([A-Za-z_][A-Za-z0-9_]*)\s*,\s*([A-Za-z_][A-Za-z0-9_]*)\s*\)\s+in\s+"
                         r"([A-Za-z_][A-Za-z0-9_]*)\.iter\(\)\.enumerate\(\)\s*\{(.*)\}", t, re.S)
        if m:
            items = env[m.group(3)]
            if not (isinstance(items, tuple) and items[0] == "slice"):
                raise Stop("%s: enumerate over a value that is not a literal slice" % w)
            body = m.group(4)
            ps = [p]
            for k in range(len(items[1])):
                e2 = dict(env)
                e2[m.group(1)] = Aff.c(k)
                e2[m.group(2)] = "root[%d]" % k
                ps = self.walk([(x, pos) for x, _, _ in split_stmts(body, 0, len(body))], ps, e2, data)
            return ps
        m = re.fullmatch(r"let\s+([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.*)", t, re.S)
        if m and data is not None:
            try:
                env[m.group(1)] = self.ctx.eval_int(m.group(2), env)
            except Stop:
                env[m.group(1)] = "opaque"
            return [p]
        # match
        if t.startswith("match "):
            scrut, arms = parse_match(t)
            if scrut.split(".")[0] in self.syms:
                self.used_syms[scrut.split(".")[0]] = self.syms[scrut.split(".")[0]]
            out = []
            for pat, body, blk in arms:
                for v, binds in pattern_variants(pat):
                    if scrut in p.choice and p.choice[scrut][0] != v:
                        continue
                    q = p.fork()
                    q.choice[scrut] = (v, binds)
                    q.label.append(v)
                    e2 = dict(env)
                    e2.update(binds)
                    if blk:
                        out.extend(self.walk([(x, pos) for x, _, _ in split_stmts(body, 0, len(body))], [q], e2, data))
                    else:
                        out.extend(self.write_or_other(body.strip().rstrip(","), pos, q, e2, data, w))
            return out
        # call of a byte-slice writer: f(&mut G, args..)
        m = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_:]*)\s*\(\s*&mut\s+([A-Za-z_][A-Za-z0-9_]*)\s*,(.*)\)", t, re.S)
        if m:
            f = self.ctx.fn(m.group(1).split("::")[-1])
            params = [x.strip() for x in split_top(f["params"])]
            if not re.search(r":\s*&mut\s*\[u8\]", params[0]):
                raise Stop("%s: call with &mut of a non byte-slice writer" % w)
            args = [x.strip() for x in split_top(m.group(3))]
            e2 = {}
            for prm, arg in zip(params[1:], args):
                pn = prm.split(":")[0].strip()
                if arg.startswith("&["):
                    e2[pn] = ("slice", [x.strip() for x in split_top(arg[2:-1])])
                elif re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", arg) and arg in env and isinstance(env[arg], str):
                    e2[pn] = env[arg]
                else:
                    try:
                        e2[pn] = self.ctx.eval_int(arg, env)
                    except Stop:
                        e2[pn] = "opaque"
            acct = self.guard_acct(m.group(2), env, data, p)
            fa, fb = f["body"]
            sub = [(x, s2) for x, s2, _ in split_stmts(f["src"].t, fa, fb)]
            saved = self.s
            p.events.append(("call", f["name"], w))
            res = []
            for q in [p]:
                self.s = f["src"]
                try:
                    res.extend(self.walk(sub, [q], e2, data=acct))
                finally:
                    self.s = saved
            return res
        # if let Some(..) = .. { .. } and other call statements: no write form allowed in the text
        if WRITE_FORMS.search(t):
            raise Stop("%s: statement with a write form not in the grammar: %s" % (w, t[:200]))
        if t.startswith("set_return_data"):
            p.events.append(("other", "set_return_data (not an account write)", w))
            return [p]
        if re.match(r"(if\s+let\s+Some|[A-Za-z_][A-Za-z0-9_.:]*\s*\()", t) or re.match(r"runtime\.", t):
            p.events.append(("other", re.sub(r"\s+", " ", t)[:90], w))
            return [p]
        raise Stop("%s: statement not in the grammar: %s" % (w, t[:200]))


def split_top(s):
    parts, depth, cur, i = [], 0, "", 0
    while i < len(s):
        c = s[i]
        if c in "([{<" and not (c == "<" and s[i - 1:i] == " "):
            depth += 1
        elif c in ")]}>" and not (c == ">" and s[i - 1:i] in ("-", "=")):
            depth -= 1
        if c == "," and depth == 0:
            parts.append(cur)
            cur = ""
        else:
            cur += c
        i += 1
    if cur.strip():
        parts.append(cur)
    return parts


def acct_str(v):
    if isinstance(v, Aff):
        c = v.const()
        return "accounts[%d]" % c if c is not None else "accounts[@%s]" % v
    if isinstance(v, str):
        return "accounts[@%s]" % v
    return repr(v)


def rng(a, b):
    return [str(a), b if isinstance(b, str) else str(b)]


def normalise(events, zero_checked):
    """N1 then N2 on a list of write events; returns (normalised list, notes)"""
    out, notes, i = [], [], 0
    writes = [e for e in events if e[0] in ("write", "other")]
    while i < len(writes):
        e = writes[i]
        if e[0] == "write" and e[3] == "len" and acct_str(e[1]) in zero_checked:
            acct = acct_str(e[1])
            run, j = [], i + 1
            while j < len(writes) and writes[j][0] == "write" and acct_str(writes[j][1]) == acct:
                run.append(writes[j])
                j += 1
            hi = max(int(str(r[3])) for r in run)
            lo = min(int(str(r[2])) for r in run)
            if lo != 0:
                raise Stop("N2 run does not start at 0")
            notes.append("N1: %s fill(0) at %s dropped (checked zero by %s); N2: %d writes %s..%s merged to [0, %d)" % (
                acct, e[5], zero_checked[acct], len(run), run[0][5], run[-1][5], hi))
            out.append({"account": acct, "range": ["0", str(hi)], "where": "%s..%s" % (e[5], run[-1][5]),
                        "rule": "N1+N2"})
            i = j
            continue
        if e[0] == "write":
            if e[3] == "len":
                raise Stop("fill(0) of %s without a zero check on this path" % acct_str(e[1]))
            out.append({"account": acct_str(e[1]), "range": rng(e[2], e[3]), "where": e[5], "rule": ""})
        i += 1
    return out, notes


def main():
    tree, outp = Path(sys.argv[1]), sys.argv[2]
    DEPLOYED_FEATURES.update(resolve_features(tree / "programs/aspis-pool/Cargo.toml"))
    srcs = [Src(p, str(p.relative_to(tree))) for p in sorted((tree / "programs/aspis-pool/src").rglob("*.rs"))]
    srcs += [Src(p, str(p.relative_to(tree))) for p in sorted((tree / "crates/aspis-statement/src").rglob("*.rs"))]
    ctx = Ctx(srcs)
    pool = [s for s in srcs if s.rel.startswith("programs/")]
    print("Y3 frozen write sequences; tree %s; deployed features %s" % (tree, ",".join(sorted(DEPLOYED_FEATURES))))
    # step 2: every mutable-borrow site
    sites = []
    for s in pool:
        for m in MUT_SITES.finditer(s.t):
            if s.is_excluded(m.start()):
                continue
            owner = None
            for fl in s.fns.values():
                for f in fl:
                    if f["body"][0] <= m.start() <= f["body"][1]:
                        if owner is None or f["body"][0] > owner["body"][0]:
                            owner = f
            sites.append((s.rel, s.line(m.start()), owner["name"] if owner else None))
    write_fns = {}
    for tag, root in HANDLERS:
        f = ctx.fn(root)
        body = f["src"].t[f["body"][0]:f["body"][1]]
        if not MUT_SITES.search(body):
            callees = [n for n in set(re.findall(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*\(", body))
                       if any(MUT_SITES.search(g["src"].t[g["body"][0]:g["body"][1]])
                              for s in pool for g in s.fns.get(n, []))]
            if len(callees) != 1:
                raise Stop("%s: borrowing callees %s" % (root, callees))
            f = ctx.fn(callees[0])
        write_fns[f["name"]] = (tag, root, f)
    print("== mutable-borrow sites outside cfg(test) and false-cfg items (Pool crate)")
    ok = True
    for rel, ln, owner in sites:
        if owner in write_fns:
            why = "handler write function (%s)" % write_fns[owner][0]
        elif owner in EXCLUDED:
            why = "excluded: " + EXCLUDED[owner]
        else:
            why = "NOT ACCOUNTED FOR"
            ok = False
        print("  %s:%d in %s: %s" % (rel, ln, owner, why))
    if not ok:
        raise Stop("a mutable-borrow site is not accounted for")
    result = {"source": sys.argv[3] if len(sys.argv) > 3 else str(tree), "features": sorted(DEPLOYED_FEATURES),
              "handlers": []}
    for name, (tag, root, f) in write_fns.items():
        h = Handler(ctx, f, tag, root)
        paths = h.run(*f["body"])
        print("== %s %s (writes in %s, %s:%d-%d)" % (tag, root, name, f["src"].rel, f["src"].line(f["body"][0]),
                                                      f["src"].line(f["body"][1])))
        hrec = {"tag": tag, "root": root, "write_fn": name, "paths": [],
                "opaque_producers": sorted(set(h.used_syms.values())),
                "opaque_producer_bindings": {k: v for k, v in sorted(h.used_syms.items())}}
        if h.used_syms:
            print("  values named from the result of: %s" % ", ".join("%s = %s(..)" % kv
                                                                     for kv in sorted(h.used_syms.items())))
        for p in paths:
            label = "/".join(p.label)
            zc = {}
            key = None
            for scrut, (v, _) in p.choice.items():
                key = (scrut, v)
            checks = h.zero_checks.get(key, []) if key else []
            for fnm, acc in checks:
                zc[acc] = fnm
            if not checks and key and key[0] == "layout.page" and key[1] in ("Genesis", "Rollover"):
                # the settlement's fresh pages: checked inside the layout planner (printed with its call sites)
                plan = ctx.fn("plan_pair_forest_spend_layout_v1")
                ptxt = plan["src"].t[plan["body"][0]:plan["body"][1]]
                sites_z = [plan["src"].line(plan["body"][0] + mm.start()) for mm in
                           re.finditer(r"account_is_zeroed_program_page\s*\(", ptxt)]
                acc = acct_str(h.resolve(h.acc["writable_page"], p))
                zc[acc] = "account_is_zeroed_program_page in plan_pair_forest_spend_layout_v1 (%s lines %s)" % (
                    plan["src"].rel, sites_z)
            norm, notes = normalise(p.events, zc)
            print("  path %s" % (label or "(single)"))
            raw = []
            for e in p.events:
                if e[0] == "write":
                    print("    write %-28s [%s, %s)   bytes %s   %s%s" % (acct_str(e[1]), e[2], e[3], e[4][:60], e[5],
                                                                     ("   len: " + e[6]) if e[6] else ""))
                    raw.append({"account": acct_str(e[1]), "range": rng(e[2], e[3]), "bytes": e[4], "where": e[5],
                                "len_evidence": e[6]})
                elif e[0] == "call":
                    print("    call  %s (inlined)   %s" % (e[1], e[2]))
                else:
                    print("    other %s   %s" % (e[1], e[2]))
            for n in notes:
                print("    " + n)
            print("    normalised: %s" % "; ".join("%s [%s, %s)" % (x["account"], x["range"][0], x["range"][1])
                                                   for x in norm))
            hrec["paths"].append({"label": label, "raw": raw, "normalised": norm, "notes": notes})
        result["handlers"].append(hrec)
    result["constants"] = {k: {"value": v, "defined_at": d} for k, (v, d) in sorted(ctx.used_consts.items())}
    print("== constants used")
    for k, (v, d) in sorted(ctx.used_consts.items()):
        print("  %s = %d   (%s)" % (k, v, ", ".join(d)))
    Path(outp).write_text(json.dumps(result, indent=1) + "\n")
    print("written %s" % outp)


if __name__ == "__main__":
    try:
        main()
    except Stop as e:
        print("STOP: %s" % e)
        sys.exit(2)
