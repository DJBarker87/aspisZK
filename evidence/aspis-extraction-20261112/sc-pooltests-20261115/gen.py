#!/usr/bin/env python3
"""Assemble programs/aspis-pool/src/differential_pool_tests.rs from tests_body.rs and the frozen mirror.

The frozen mirror is, for each module in MODULES, the text of programs/aspis-pool/src/<module>.rs at 3d700effcab
with (1) everything from its first top-level `#[cfg(test)]` removed (the frozen unit tests), (2) paths into the
other mirrored modules rewritten from `crate::M` to `super::M` (`use crate::{..}` groups split in two), and
(3) in processor.rs only, the `entrypoint!` line and its cfg attribute removed (a second program entrypoint would clash).
Usage: gen.py <repo> <out.rs> [--check]
"""
import re, subprocess, sys, os
REPO, OUT = sys.argv[1], sys.argv[2]
FROZEN = "3d700effcab"
MODULES = ["error_unused"]  # replaced below
MODULES = ["processor", "vault", "history", "nullifier", "deposit_transport", "pair_forest_dispatch", "pair_forest"]
HERE = os.path.dirname(os.path.abspath(__file__))

def frozen_text(m):
    return subprocess.check_output(["git", "-C", REPO, "show", f"{FROZEN}:programs/aspis-pool/src/{m}.rs"]).decode()

def cut_tests(text):
    i = text.find("\n#[cfg(test)]\n")
    if i < 0: return text
    lines = text[: i + 1].split("\n")
    while lines and (lines[-1].strip() == "" or lines[-1].startswith("///") or lines[-1].startswith("#[")):
        lines.pop()
    return "\n".join(lines) + "\n"

def split_top(s):
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch == "{": depth += 1
        if ch == "}": depth -= 1
        if ch == "," and depth == 0:
            out.append(cur); cur = ""
        else:
            cur += ch
    if cur.strip(): out.append(cur)
    return [e.strip() for e in out if e.strip()]

def first_seg(e):
    return re.match(r"[A-Za-z_0-9]+", e).group(0)

def rewrite_uses(text):
    out, pos = [], 0
    hdr = re.compile(r"((?:^[ \t]*#\[[^\n]*\]\n)*)^([ \t]*)use crate::", re.M)
    while True:
        m = hdr.search(text, pos)
        if not m:
            out.append(text[pos:]); break
        j, depth = m.end(), 0
        while True:
            ch = text[j]
            if ch == "{": depth += 1
            elif ch == "}": depth -= 1
            elif ch == ";" and depth == 0: break
            j += 1
        body = text[m.end():j].strip()
        attrs, indent = m.group(1), m.group(2)
        entries = split_top(body[1:-1]) if body.startswith("{") else [body]
        keep = [e for e in entries if first_seg(e) not in MODULES]
        mir = [e for e in entries if first_seg(e) in MODULES]
        out.append(text[pos:m.start()])
        if not mir:
            out.append(text[m.start():j + 1])
        else:
            if keep:
                out.append(f"{attrs}{indent}use crate::{{{', '.join(keep)}}};\n")
            out.append(f"{attrs}{indent}use super::{{{', '.join(mir)}}};")
        pos = j + 1
    return "".join(out)

def rewrite_inline(text):
    lines = []
    for ln in text.split("\n"):
        if not ln.lstrip().startswith("//") and not re.match(r"\s*use crate::|\s*use super::", ln):
            ln = re.sub(r"\bcrate::(" + "|".join(MODULES) + r")::", r"super::\1::", ln)
        lines.append(ln)
    return "\n".join(lines)

def strip_entrypoint(text):
    t = text.replace('#[cfg(not(feature = "no-entrypoint"))]\nsolana_program::entrypoint!(process_instruction);\n', "")
    assert t != text
    return t

def mirror(m):
    t = cut_tests(frozen_text(m))
    if m == "processor": t = strip_entrypoint(t)
    t = rewrite_uses(t)
    t = rewrite_inline(t)
    t = "\n".join(("    " + ln if ln.strip() else ln) for ln in t.split("\n"))
    return f"    pub(crate) mod {m} {{\n{t}\n    }}\n"

def build():
    body = open(os.path.join(HERE, "tests_body.rs")).read()
    mir = ("#[allow(dead_code, unused_imports, unused_variables, unused_mut, unused_assignments, unused_parens, deprecated,\n"
           "    clippy::all)]\npub(crate) mod frozen {\n" + "\n".join(mirror(m) for m in MODULES) + "}\n")
    assert "//@@FROZEN@@" in body
    return body.replace("//@@FROZEN@@", mir)

if __name__ == "__main__":
    out = build()
    if "--check" in sys.argv:
        assert open(OUT).read() == out, "differs"
        print("ok: regenerated file identical")
    else:
        open(OUT, "w").write(out)
        print("wrote", OUT, len(out.split("\n")), "lines")
