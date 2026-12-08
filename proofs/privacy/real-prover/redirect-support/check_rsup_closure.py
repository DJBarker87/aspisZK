#!/usr/bin/env python3
"""
TEST (1) for gm-rsup: verify that the transitive import closure of the new
redirect-support modules in proofs/privacy/real-prover/redirect-support/ contains:
  - NO module of the WrapAspis package (WrapAspis, WrapAspis.*),
  - NONE of FixWrapEquiv, Fix32WrapEquiv, Fix32ObjCore, Fix32ObjCoreEq,
    Fix32QClass*, Fix32QCoin*, WrapDPostEq, WrapDPostDistinct,
  - NONE of the family modules FixQuick*, FixWrapTheorem, MsFinal*,
    R2LPAll*, PvFinal*, MultiStart*, WireMulti*.
Also verifies zero unresolved non-library imports and zero WrapAspis code
references inside the new modules.
"""

import os
import re
import sys

RSUP_DIR = os.path.join("proofs", "privacy", "real-prover", "redirect-support")
RSUP_MODULES = [
    "RSupQClassBase",
    "RSupQClassGrammar",
    "RSupQClassPack",
    "RSupQClassVerify",
    "RSupQCoinBase",
    "RSupQCoinBytes",
    "RSupQCoinPrograms",
    "RSupQCoinMain",
    "RSupWrapDPost",
    "RSupWrapDPostDistinct",
]

LIB_PREFIXES = (
    "Init",
    "Lean",
    "Std",
    "Mathlib",
    "Batteries",
    "Aesop",
    "Qq",
    "Aeneas",
    "ImportGraph",
    "Plausible",
    "ProofWidgets",
    "LeanSearchClient",
)

FORBIDDEN_EXACT = {
    "WrapAspis",
    "FixWrapEquiv",
    "Fix32WrapEquiv",
    "Fix32ObjCore",
    "Fix32ObjCoreEq",
    "WrapDPostEq",
    "WrapDPostDistinct",
    "FixWrapTheorem",
}

FORBIDDEN_PREFIXES = (
    "WrapAspis.",
    "Fix32QClass",
    "Fix32QCoin",
    "FixQuick",
    "MsFinal",
    "R2LPAll",
    "PvFinal",
    "MultiStart",
    "WireMulti",
)

IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)")


def is_library_module(mod: str) -> bool:
    return any(mod == p or mod.startswith(p + ".") for p in LIB_PREFIXES)


def is_forbidden(mod: str) -> bool:
    return mod in FORBIDDEN_EXACT or any(mod.startswith(p) for p in FORBIDDEN_PREFIXES)


def strip_comments_and_get_imports(path: str) -> list[str]:
    """Parse top-level import lines (before first non-import/non-comment token)."""
    imports = []
    in_block = 0
    with open(path, "r", encoding="utf-8") as fh:
        for raw in fh:
            line = raw
            # Handle block comments /- ... -/
            i = 0
            cleaned = []
            while i < len(line):
                if in_block == 0 and line[i : i + 2] == "--":
                    break
                if line[i : i + 2] == "/-":
                    in_block += 1
                    i += 2
                    continue
                if in_block > 0 and line[i : i + 2] == "-/":
                    in_block -= 1
                    i += 2
                    continue
                if in_block == 0:
                    cleaned.append(line[i])
                i += 1
            s = "".join(cleaned).strip()
            if not s:
                continue
            m = IMPORT_RE.match(s)
            if m:
                imports.append(m.group(1))
            else:
                break
    return imports


def strip_all_comments(text: str) -> str:
    out = []
    i = 0
    depth = 0
    n = len(text)
    while i < n:
        if depth == 0 and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if text[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(text[i])
        i += 1
    return "".join(out)


def build_repo_index(repo_root: str) -> dict[str, str]:
    """Index all .lean sources (excluding cert, .git, .lake, target).
    Prefer canonical pin3/wrap-emission/lean-rsup locations."""
    candidates: dict[str, list[str]] = {}
    for root, dirs, files in os.walk(repo_root):
        dirs[:] = [d for d in dirs if d not in ("cert", ".git", ".lake", "target", "history", "tools")]
        for fn in files:
            if not fn.endswith(".lean"):
                continue
            full = os.path.join(root, fn)
            rel = os.path.relpath(full, repo_root)
            parts = rel[:-5].split(os.sep)
            # Single-component module name
            candidates.setdefault(parts[-1], []).append(rel)
            # Multi-component module names (e.g., ProverAspis.Funs, WrapD.Funs)
            for k in range(len(parts) - 1):
                dotted = ".".join(parts[k:])
                candidates.setdefault(dotted, []).append(rel)

    def rank(rel: str) -> tuple[int, str]:
        if rel.startswith(os.path.join("proofs", "privacy", "real-prover", "redirect-support")):
            return (0, rel)
        if rel.startswith(os.path.join("proofs", "extracted", "page-wrapper", "WrapD")):
            return (1, rel)
        if rel.startswith(os.path.join("build", "proofs", "frozen-pin", "pin", "packages", "client-quick")):
            return (2, rel)
        if rel.startswith(os.path.join("proofs", "prover-rust", "quick-restatements")):
            return (3, rel)
        if rel.startswith("proofs"):
            return (4, rel)
        return (5, rel)

    return {m: sorted(ps, key=rank)[0] for m, ps in candidates.items()}


def main() -> int:
    repo_root = os.getcwd()
    index = build_repo_index(repo_root)

    visited: dict[str, tuple[str, list[str]]] = {}
    unresolved: list[tuple[str, str]] = []
    forbidden_hits: list[tuple[str, str]] = []
    stack: list[tuple[str, str]] = [(m, "<root>") for m in RSUP_MODULES]

    while stack:
        mod, parent = stack.pop()
        if mod in visited:
            continue
        if is_library_module(mod):
            continue
        if is_forbidden(mod):
            forbidden_hits.append((mod, parent))
        rel = index.get(mod)
        if rel is None:
            unresolved.append((mod, parent))
            visited[mod] = ("<MISSING>", [])
            continue
        imps = strip_comments_and_get_imports(os.path.join(repo_root, rel))
        visited[mod] = (rel, imps)
        for imp in imps:
            if not is_library_module(imp):
                if is_forbidden(imp):
                    forbidden_hits.append((imp, mod))
                if imp not in visited:
                    stack.append((imp, mod))

    # Check non-comment code in all 10 RSup*.lean files for WrapAspis / atomic / sorry / native_decide
    code_violations = []
    for mod in RSUP_MODULES:
        rel = os.path.join(RSUP_DIR, mod + ".lean")
        with open(os.path.join(repo_root, rel), "r", encoding="utf-8") as fh:
            code = strip_all_comments(fh.read())
        for tok in ("WrapAspis", "core.sync.atomic", "ProgressSink", "pageOutPostProg", "postRetryProg", "emittedBrowserWrapOracle", "sorry", "native_decide"):
            if re.search(r"\b" + re.escape(tok) + r"\b", code):
                code_violations.append((mod, tok))

    print(f"RSUP_ROOTS={len(RSUP_MODULES)}")
    print(f"CLOSURE_PROJECT_MODULES={len(visited)}")
    print(f"UNRESOLVED_MODULES={len(unresolved)}")
    print(f"FORBIDDEN_IMPORT_HITS={len(forbidden_hits)}")
    print(f"CODE_TOKEN_VIOLATIONS={len(code_violations)}")

    key_mods = [
        m for m in sorted(visited)
        if m.startswith(("RSup", "Wrap", "Fix", "ProverAspis", "PlatformWord", "R2LAsm", "ProgramFuel", "ProviderCapacity"))
    ]
    print("KEY_CLOSURE_MODULES:")
    for m in key_mods:
        print(f"  {m:30s} -> {visited[m][0]}")

    if unresolved:
        print("UNRESOLVED:", unresolved)
    if forbidden_hits:
        print("FORBIDDEN:", sorted(set(forbidden_hits)))
    if code_violations:
        print("CODE_VIOLATIONS:", code_violations)

    ok = (len(unresolved) == 0 and len(forbidden_hits) == 0 and len(code_violations) == 0)
    print(f"VERDICT={'PASS_WRAPASPIS_FREE_CLOSURE' if ok else 'FAIL'}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
