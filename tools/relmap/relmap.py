#!/usr/bin/env python3
"""Repeatable release-map tool: carries unpublished privacy/w32 release work
from an old-layout source commit onto the new layout and repinned tree.

Usage:
    python3 tools/relmap/relmap.py --build-map [--source-rev 2513c67a0b9]
    python3 tools/relmap/relmap.py --apply     [--source-rev 2513c67a0b9]
    python3 tools/relmap/relmap.py --check     [--source-rev 2513c67a0b9]
    python3 tools/relmap/relmap.py --all       [--source-rev 2513c67a0b9]
"""

import argparse
import csv
import fnmatch
import hashlib
import io
import os
import re
import stat
import subprocess
import sys
from collections import Counter, defaultdict

DEFAULT_SOURCE_REV = "4ce2c096c28"
BASE_PUBLIC_REV = "2f3cf56c78a"

REPO_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
DIRMAP_PATH = os.path.join(REPO_ROOT, "tools/relmap/DIRMAP.tsv")
RELMAP_PATH = os.path.join(REPO_ROOT, "tools/relmap/RELMAP.tsv")
SELECTION_PATH = os.path.join(REPO_ROOT, "build/proofs/selection/SELECTION.tsv")
DELTA_PATH = os.path.join(REPO_ROOT, "build/proofs/selection/SELECTION-RELEASE-DELTA.tsv")
QUICK_SEL_PATH = os.path.join(REPO_ROOT, "build/proofs/selection/SELECTION-QUICK.tsv")
RSUP_SEL_PATH = os.path.join(
    REPO_ROOT, "build/proofs/selection/SELECTION-QUICK-REDIRECT-SUPPORT.tsv"
)
HEADLINES_PATH = os.path.join(REPO_ROOT, "build/proofs/selection/HEADLINES.tsv")
# Unified release tree: the quantum-safe notes candidate (all Rust, programs, page crate, wallet)
# is part of the tree; its Rust is protected against this revision instead of the public base.
NOTES_CANDIDATE_REV = "d6531502930"
REVISED_PATH = os.path.join(REPO_ROOT, "tools/relmap/UNIFIED-REVISED.tsv")
PINSTEP_SEL_PATH = os.path.join(REPO_ROOT, "build/proofs/selection/SELECTION-PINSTEP-CHANGES.tsv")
PQ_CHANGES_PATH = os.path.join(REPO_ROOT, "build/proofs/selection/SELECTION-PQ-CHANGES.tsv")
POOL_CONE_PATH = os.path.join(REPO_ROOT, "build/proofs/selection/POOL-CONE-PQ-REBUILD.tsv")
PINREP_LEDGERS = (
    os.path.join(REPO_ROOT, "build/proofs/pinrep/LEDGER-default.tsv"),
    os.path.join(REPO_ROOT, "build/proofs/pinrep/LEDGER-quick.tsv"),
)

W32_DIR = "evidence/r2l-pin3-20261202/w32"
WRAP_DIR = "evidence/wrap-emission-20261207"
CLIENT_QUICK_TREE_DIR = "build/proofs/frozen-pin/pin/packages/client-quick/src/ProverAspis"

KIND_E_FILENAMES = [
    # scripts
    "lane_run.py",
    "w32_cone_check.py",
    "w32_direct_uses.py",
    "w32_env_check.py",
    "w32_sources_check.py",
    "w32i_env_check.py",
    # records & scope/guide markdown (excluding W32A/W32C reports that had local paths)
    "W32-GUIDE.md",
    "W32-SCOPE.md",
    "W32I-RESULT.md",
    # ledgers & source/cone tables
    "HEADLINES-WITHDRAWN.tsv",
    "W32-CONE.tsv",
    "W32-SOURCES.tsv",
    "W32-LEDGER.tsv",
    "W32C-LEDGER.tsv",
    "W32d-LEDGER.tsv",
    "W32I-DEFAULT-LEDGER.tsv",
    "W32I-QUICK-LEDGER.tsv",
    # path files
    "W32Paths.txt",
    "W32dPaths.txt",
    "W32dDownstreamPaths.txt",
    "pv_w32c_paths.txt",
    "pv_w32c_quick_paths.txt",
    "pv_w32i_default_paths.txt",
    "pv_w32i_quick_paths.txt",
]

RSUP_EXTRA_FILES = [
    "evidence/r2l-pin3-20261202/lean-rsup/CARRIED-NAMES.tsv",
    "evidence/r2l-pin3-20261202/lean-rsup/check_rsup_closure.py",
]

AUDIT_CARRY_FILES = [
    "docs/research/future-version/refine/audit31/AUDIT31-REPORT.md",
    "docs/research/future-version/refine/audit31/Audit31Check.lean",
    "docs/research/future-version/refine/audit32/AUDIT32-REPORT.md",
    "docs/research/future-version/refine/audit32/Audit32Check.lean",
    "docs/research/future-version/refine/audit33/AUDIT33-REPORT.md",
    "docs/research/future-version/refine/audit33/Audit33Check.lean",
    "docs/research/future-version/refine/audit34/AUDIT34-REPORT.md",
]

DOC_CARRY_FILES = [
    "evidence/r2l-pin3-20261202/lean-final2/OWNER-APPROVAL-LIST.md",
    "evidence/r2l-pin3-20261202/lean-final2/check_owner_approval_quotes.py",
    "evidence/r2l-pin3-20261202/lean-final2/SCOPE-PAGE-PRIVACY.md",
]

WITHDRAWN_STALE_PATHS = [
    "proofs/privacy/real-prover/platform-free/W32iQuickFixQuick.lean",
    "proofs/privacy/real-prover/platform-free/W32iQuickFixWrap.lean",
    "proofs/privacy/real-prover/platform-free/W32iQuickPvFinal.lean",
    "proofs/extracted/page-wrapper/WrapAspis/Funs.lean",
    "proofs/extracted/page-wrapper/WrapAspis/FunsExternal.lean",
    "proofs/extracted/page-wrapper/WrapAspis/FunsExternal_Template.lean",
    "proofs/extracted/page-wrapper/WrapAspis/Types.lean",
    "proofs/extracted/page-wrapper/WrapAspis/TypesExternal.lean",
    "proofs/extracted/page-wrapper/WrapAspis/TypesExternal_Template.lean",
    "proofs/privacy/real-prover/publication-fixes/FixWrapEquiv.lean",
    "proofs/privacy/real-prover/publication-fixes/FixWrapTheorem.lean",
    "proofs/privacy/real-prover/page-object/Fix31ObjDigestPack.lean",
    "proofs/privacy/real-prover/page-object/Fix31ObjDigestPrep.lean",
    "proofs/privacy/real-prover/page-object/Fix31ObjDigestROM.lean",
    "proofs/privacy/real-prover/page-object/Fix31ObjDigestVerify.lean",
    "proofs/privacy/real-prover/page-object/Fix31ObjDigestWire.lean",
    "proofs/privacy/real-prover/page-object/Fix31ObjWrapper.lean",
    "proofs/privacy/real-prover/page-object/Fix32ObjCore.lean",
    "proofs/privacy/real-prover/page-object/Fix32ObjWrapper.lean",
    "proofs/privacy/real-prover/page-object/Fix32WrapEquiv.lean",
    "proofs/privacy/real-prover/page-object/Fix32WrapTheorem.lean",
    "proofs/privacy/real-prover/release/Fix32ObjCoreEq.lean",
    "proofs/privacy/real-prover/release/Fix32RelBrowser.lean",
    "proofs/privacy/real-prover/release/Fix32RelExhibit.lean",
    "proofs/privacy/real-prover/store-and-randomness/Fix31LiveExhibit.lean",
    "proofs/privacy/real-prover/store-and-randomness/Fix31LivePvFinal.lean",
    "history/audits/privacy-page-31-33/AUDIT31-REPORT.md",
    "history/audits/privacy-page-31-33/Audit31Check.lean",
    "history/audits/privacy-page-31-33/AUDIT32-REPORT.md",
    "history/audits/privacy-page-31-33/Audit32Check.lean",
    "history/audits/privacy-page-31-33/AUDIT33-REPORT.md",
    "history/audits/privacy-page-31-33/Audit33Check.lean",
    "history/audits/privacy-page-31-33/README.md",
]

FORBIDDEN_PROOFS_MODULES = {
    "WrapAspis",
    "FixWrapEquiv",
    "FixWrapTheorem",
    "Fix32WrapEquiv",
    "Fix32WrapTheorem",
    "Fix32ObjCore",
    "Fix32ObjCoreEq",
    "Fix32ObjWrapper",
    "Fix32RelBrowser",
    "Fix32RelExhibit",
    "WrapDPostEq",
    "WrapDPostDistinct",
    "WrapDExhibit",
    "Rel2Fix35Equiv",
}

FORBIDDEN_PROOFS_PREFIXES = (
    "WrapAspis.",
    "Fix32QClass",
    "Fix32QCoin",
    "Fix35",
    "Fix31Obj",
)

EXT_IMPORT_PREFIXES = (
    "Mathlib", "Std", "Init", "Lean", "Aeneas", "Batteries",
    "Qq", "Aesop", "ProofWidgets", "ImportGraph", "Plausible",
)

OLD_LAYOUT_PAT = re.compile(r"(evidence/|artefact/|tools/r1-cost-probe|lean/vendor-)")
HOST_ID_PAT = re.compile(
    r"(file://|(?<![.\w])(?:[1-9]\d{1,2})\.(?:\d{1,3}\.){2}\d{1,3}\b|/home/[a-zA-Z0-9_-]+|/Users/[a-zA-Z0-9_-]+)"
)
OWNER_CITATION_RE = re.compile(r"`(?:([0-9a-f]{7,40}):)?([^`:\s]+\.lean):(\d+)-(\d+)`")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: str) -> str:
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def git_show_text(rev: str, path: str) -> str:
    return subprocess.check_output(
        ["git", "show", f"{rev}:{path}"], cwd=REPO_ROOT
    ).decode("utf-8")


def git_batch_read(rev: str, paths: list[str]) -> dict[str, bytes]:
    if not paths:
        return {}
    proc = subprocess.Popen(
        ["git", "cat-file", "--batch"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        cwd=REPO_ROOT,
    )
    inp = "".join(f"{rev}:{p}\n" for p in paths).encode("utf-8")
    out, _ = proc.communicate(inp)
    if proc.returncode != 0:
        raise RuntimeError(f"git cat-file --batch failed with {proc.returncode}")
    result = {}
    pos = 0
    for p in paths:
        nl = out.index(b"\n", pos)
        hdr = out[pos:nl].decode("utf-8")
        if hdr.endswith(" missing"):
            raise FileNotFoundError(f"Missing in git {rev}: {p}")
        size = int(hdr.split()[-1])
        pos = nl + 1
        result[p] = out[pos : pos + size]
        pos += size + 1
    return result


def git_ls_tree_modes(rev: str, paths: list[str]) -> dict[str, str]:
    """Return git file mode (e.g. '100644' or '100755') for each path."""
    if not paths:
        return {}
    out = subprocess.check_output(
        ["git", "ls-tree", "-r", rev, "--", *paths], cwd=REPO_ROOT, text=True
    )
    modes = {}
    for line in out.splitlines():
        meta, p = line.split("\t", 1)
        modes[p] = meta.split()[0]
    return modes


def target_module_name(path: str) -> str:
    if not path.endswith(".lean"):
        return "-"
    base = os.path.basename(path)[:-5]
    if base.endswith("_Template"):
        return "-"
    if "/WrapD/" in path:
        return f"WrapD.{base}"
    if "/WrapAspis/" in path:
        return f"WrapAspis.{base}"
    if "/ProverAspis/" in path:
        return f"ProverAspis.{base}"
    return base


def load_tsv_file(path: str) -> list[dict[str, str]]:
    with open(path, "r", encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def load_tsv_git(rev: str, path: str) -> list[dict[str, str]]:
    txt = git_show_text(rev, path)
    return list(csv.DictReader(io.StringIO(txt), delimiter="\t"))


def write_tsv(path: str, fieldnames: list[str], rows: list[dict[str, str]]) -> None:
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="") as f:
        w = csv.DictWriter(f, fieldnames=fieldnames, delimiter="\t", lineterminator="\n")
        w.writeheader()
        for r in rows:
            w.writerow(r)


def load_dirmap() -> list[dict[str, str]]:
    return load_tsv_file(DIRMAP_PATH)


def match_dirmap(dirmap: list[dict[str, str]], src_path: str) -> dict[str, str]:
    # 1. Exact file match
    for row in dirmap:
        if row["source_dir"] == src_path:
            return row
    # 2. Glob pattern match (entries containing '*')
    for row in dirmap:
        pat = row["source_dir"]
        if "*" in pat and fnmatch.fnmatch(src_path, pat):
            return row
    # 3. Exact directory match
    sdir = os.path.dirname(src_path)
    for row in dirmap:
        if row["source_dir"] == sdir:
            return row
    raise KeyError(f"Unmapped source path in DIRMAP.tsv: {src_path}")


def rewrite_owner_approval_list(raw_text: str, mod_to_tip: dict[str, str]) -> str:
    def repl(m: re.Match) -> str:
        commit, rel_path, start, end = m.group(1), m.group(2), m.group(3), m.group(4)
        if commit is not None:
            return m.group(0)
        mod = target_module_name(rel_path)
        new_p = mod_to_tip.get(mod)
        if new_p is None:
            # Prose-only bare filename reference to a retired module (not preceding a lean block)
            if "/" not in rel_path and rel_path == "Fix35ImplicationCheck.lean":
                return m.group(0)
            raise KeyError(f"Unmapped Lean citation in OWNER-APPROVAL-LIST.md: {rel_path}")
        return f"`{new_p}:{start}-{end}`"

    return OWNER_CITATION_RE.sub(repl, raw_text)


def rewrite_rsup_closure_checker(raw_text: str) -> str:
    """Deterministically rewrite check_rsup_closure.py paths to the new layout."""
    txt = raw_text.replace(
        "evidence/r2l-pin3-20261202/lean-rsup/",
        "proofs/privacy/real-prover/redirect-support/",
    )
    txt = txt.replace(
        'RSUP_DIR = os.path.join("evidence", "r2l-pin3-20261202", "lean-rsup")',
        'RSUP_DIR = os.path.join("proofs", "privacy", "real-prover", "redirect-support")',
    )
    txt = txt.replace(
        'dirs[:] = [d for d in dirs if d not in ("cert", ".git", ".lake", "target")]',
        'dirs[:] = [d for d in dirs if d not in ("cert", ".git", ".lake", "target", "history", "tools")]',
    )
    old_rank = """    def rank(rel: str) -> tuple[int, str]:
        if rel.startswith(os.path.join("evidence", "r2l-pin3-20261202", "lean-rsup")):
            return (0, rel)
        if rel.startswith(os.path.join("evidence", "wrap-emission-20261207")):
            return (1, rel)
        if rel.startswith(os.path.join("evidence", "pin-20261202", "emissions", "client-quick")):
            return (2, rel)
        if rel.startswith(os.path.join("evidence", "r2l-pin3-20261202")):
            return (3, rel)
        if rel.startswith(os.path.join("evidence", "ms-carry-20261202")):
            return (4, rel)
        return (5, rel)"""
    new_rank = """    def rank(rel: str) -> tuple[int, str]:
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
        return (5, rel)"""
    if old_rank not in txt:
        raise ValueError("Expected rank() block not found in check_rsup_closure.py")
    return txt.replace(old_rank, new_rank, 1)


def strip_lean_comments(text: str) -> str:
    """Strip Lean line comments (--) and nested block comments (/- ... -/)."""
    out: list[str] = []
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


def compute_quick_closure(
    source_rev: str,
    sel_by_mod: dict[str, dict[str, str]],
    w32_sources: list[dict[str, str]],
    def_unique_targets: list[str],
    sel_quick_src: list[dict[str, str]],
    headlines_src: list[dict[str, str]],
) -> list[dict[str, str]]:
    """Return the exact quick-layer selection rows reachable by transitive import
    closure from quick headlines in w32/HEADLINES.tsv."""
    full_map: dict[str, tuple[str, str]] = {
        m: ("disk", row["tip_path"]) for m, row in sel_by_mod.items()
    }
    for r in w32_sources:
        if r["status"] in ("repaired", "new"):
            full_map[r["module"]] = ("git", r["selection_path"])
    for src in def_unique_targets:
        full_map[target_module_name(src)] = ("git", src)

    quick_candidates: dict[str, dict[str, str]] = {}
    for r in sel_quick_src:
        m = r["module"]
        quick_candidates[m] = dict(r)
        if m.startswith("ProverAspis."):
            leaf = m.split(".", 1)[1] + ".lean"
            full_map[m] = ("disk", f"{CLIENT_QUICK_TREE_DIR}/{leaf}")
        else:
            full_map[m] = ("git", r["source_path"])

    git_paths = sorted({p for k, p in full_map.values() if k == "git"})
    git_blobs = git_batch_read(source_rev, git_paths)

    seeds = sorted({r["module"] for r in headlines_src if r["environment"] == "quick"})
    visited: set[str] = set()
    queue = list(seeds)
    while queue:
        m = queue.pop(0)
        if m in visited:
            continue
        visited.add(m)
        if m not in full_map:
            continue
        kind, path = full_map[m]
        if kind == "git":
            txt = git_blobs[path].decode("utf-8", errors="replace")
        else:
            with open(os.path.join(REPO_ROOT, path), "r", encoding="utf-8", errors="replace") as f:
                txt = f.read()
        for imp in parse_lean_imports(txt):
            if any(imp == p or imp.startswith(p + ".") for p in EXT_IMPORT_PREFIXES):
                continue
            if imp not in visited and imp in full_map:
                queue.append(imp)

    reached = visited & set(quick_candidates.keys())
    ordered: list[dict[str, str]] = []
    seen_out: set[str] = set()
    for r in sel_quick_src:
        if r["module"] in reached and r["module"] not in seen_out:
            ordered.append(quick_candidates[r["module"]])
            seen_out.add(r["module"])
    return ordered


def build_relmap(source_rev: str) -> list[dict[str, str]]:
    sel_rows = load_tsv_file(SELECTION_PATH)
    sel_by_mod = {r["module"]: r for r in sel_rows}
    dirmap = load_dirmap()

    w32_sources = load_tsv_git(source_rev, f"{W32_DIR}/W32-SOURCES.tsv")
    def_ledger = load_tsv_git(source_rev, f"{W32_DIR}/W32I-DEFAULT-LEDGER.tsv")
    sel_quick = load_tsv_git(source_rev, f"{W32_DIR}/SELECTION-QUICK.tsv")
    sel_rsup = load_tsv_git(source_rev, f"{W32_DIR}/SELECTION-QUICK-REDIRECT-SUPPORT.tsv")
    headlines_src = load_tsv_git(source_rev, f"{W32_DIR}/HEADLINES.tsv")

    entries: list[tuple[str, str, str, str]] = []  # (source_path, dest_path, kind, module)
    seen_sources: set[str] = set()

    def add(src: str, dst: str, kind: str, mod: str) -> None:
        if src in seen_sources:
            raise ValueError(f"Duplicate source_path in RELMAP: {src}")
        seen_sources.add(src)
        entries.append((src, dst, kind, mod))

    # (A) 92 repaired published modules + PlatformWord
    for r in w32_sources:
        status = r["status"]
        mod = r["module"]
        src = r["selection_path"]
        if status == "repaired":
            if mod not in sel_by_mod:
                raise KeyError(f"Repaired module not in SELECTION.tsv: {mod}")
            dst = sel_by_mod[mod]["tip_path"]
            add(src, dst, "A", mod)
        elif status == "new":
            if mod != "PlatformWord":
                raise ValueError(f"Unexpected new module in W32-SOURCES.tsv: {mod}")
            add(src, "proofs/foundations/platform-word/PlatformWord.lean", "A", mod)

    # (B) Default ledger unique targets (588)
    def_unique_targets: list[str] = []
    seen_def: set[str] = set()
    for r in def_ledger:
        t = r["target"]
        if t == "evidence/r2l-pin3-20261202/lean-b3/R2LInterfaces.lean":
            raise ValueError("Forbidden void file lean-b3/R2LInterfaces.lean in default ledger!")
        if t not in seen_def:
            seen_def.add(t)
            def_unique_targets.append(t)

    for src in sorted(def_unique_targets):
        dm = match_dirmap(dirmap, src)
        dst = f"{dm['dest_dir']}/{os.path.basename(src)}"
        add(src, dst, dm["kind"], target_module_name(src))

    # (B/C/D) Exact import closure of quick headlines
    quick_closure_rows = compute_quick_closure(
        source_rev, sel_by_mod, w32_sources, def_unique_targets, sel_quick, headlines_src
    )
    for r in quick_closure_rows:
        mod = r["module"]
        src = r["source_path"]
        if mod.startswith("ProverAspis."):
            # Already in this tree at build/proofs/frozen-pin/pin/packages/client-quick/src/ProverAspis/
            continue
        if src in seen_sources:
            continue
        dm = match_dirmap(dirmap, src)
        dst = f"{dm['dest_dir']}/{os.path.basename(src)}"
        add(src, dst, dm["kind"], mod)

    # (B) Redirect-support modules (WrapAspis-free lean-rsup) + CARRIED-NAMES.tsv + closure checker
    for r in sel_rsup:
        mod = r["module"]
        src = r["source_path"]
        if src in seen_sources:
            continue
        dm = match_dirmap(dirmap, src)
        dst = f"{dm['dest_dir']}/{os.path.basename(src)}"
        add(src, dst, dm["kind"], mod)
    for src in sorted(RSUP_EXTRA_FILES):
        dm = match_dirmap(dirmap, src)
        dst = f"{dm['dest_dir']}/{os.path.basename(src)}"
        add(src, dst, dm["kind"], "-")

    # (D) Remaining WrapD templates, RECEIPTS.md, and recipe/ files
    wrap_files = subprocess.check_output(
        ["git", "ls-tree", "-r", "--name-only", source_rev, WRAP_DIR],
        cwd=REPO_ROOT,
        text=True,
    ).splitlines()
    for src in sorted(wrap_files):
        if src in seen_sources:
            continue
        if src == f"{WRAP_DIR}/RECEIPTS.md":
            add(src, "build/proofs/emission/page-wrapper/RECEIPTS.md", "D", "-")
        else:
            dm = match_dirmap(dirmap, src)
            dst = f"{dm['dest_dir']}/{os.path.basename(src)}"
            add(src, dst, "D", target_module_name(src))

    # (E) 32-bit scripts and records
    for fn in sorted(KIND_E_FILENAMES):
        src = f"{W32_DIR}/{fn}"
        dst = f"history/w32-records/{fn}"
        add(src, dst, "E", "-")

    # (F) Audit reports and witness modules (witness modules are NOT in any selection)
    for src in sorted(AUDIT_CARRY_FILES):
        dm = match_dirmap(dirmap, src)
        dst = f"{dm['dest_dir']}/{os.path.basename(src)}"
        add(src, dst, dm["kind"], "-")

    # (G) Release docs (OWNER-APPROVAL-LIST.md, checker, SCOPE-PAGE-PRIVACY.md)
    for src in sorted(DOC_CARRY_FILES):
        dm = match_dirmap(dirmap, src)
        dst = f"{dm['dest_dir']}/{os.path.basename(src)}"
        add(src, dst, dm["kind"], "-")

    # Verify zero destination collisions
    dst_counts = Counter(dst for _, dst, _, _ in entries)
    dups = {k: v for k, v in dst_counts.items() if v > 1}
    if dups:
        raise ValueError(f"Destination path collisions: {dups}")

    # Build mod -> dest_path map for deterministic OWNER-APPROVAL-LIST.md path rewriting
    mod_to_tip: dict[str, str] = {m: row["tip_path"] for m, row in sel_by_mod.items()}
    for _, dst, _, mod in entries:
        if mod != "-":
            mod_to_tip[mod] = dst

    # Batch-read all source blobs to compute sha256
    blobs = git_batch_read(source_rev, [src for src, _, _, _ in entries])

    # Sort deterministically by (kind, dest_path)
    entries.sort(key=lambda x: (x[2], x[1]))
    rows = []
    for src, dst, kind, mod in entries:
        data = blobs[src]
        if dst == "docs/privacy/real-prover/OWNER-APPROVAL-LIST.md":
            data = rewrite_owner_approval_list(data.decode("utf-8"), mod_to_tip).encode("utf-8")
        elif dst == "proofs/privacy/real-prover/redirect-support/check_rsup_closure.py":
            data = rewrite_rsup_closure_checker(data.decode("utf-8")).encode("utf-8")
        rows.append({
            "source_path": src,
            "sha256": sha256_bytes(data),
            "dest_path": dst,
            "kind": kind,
            "module": mod,
        })

    write_tsv(RELMAP_PATH, ["source_path", "sha256", "dest_path", "kind", "module"], rows)
    counts = Counter(r["kind"] for r in rows)
    print(f"Wrote {RELMAP_PATH}: {len(rows)} files ({dict(sorted(counts.items()))})")
    return rows


def apply_relmap(source_rev: str) -> None:
    relmap_rows = load_tsv_file(RELMAP_PATH)
    sel_rows = load_tsv_file(SELECTION_PATH)
    sel_by_mod = {r["module"]: r for r in sel_rows}
    dirmap = load_dirmap()

    w32_sources = load_tsv_git(source_rev, f"{W32_DIR}/W32-SOURCES.tsv")
    w32_by_mod = {r["module"]: r for r in w32_sources}
    def_ledger = load_tsv_git(source_rev, f"{W32_DIR}/W32I-DEFAULT-LEDGER.tsv")
    sel_quick_src = load_tsv_git(source_rev, f"{W32_DIR}/SELECTION-QUICK.tsv")
    sel_rsup_src = load_tsv_git(source_rev, f"{W32_DIR}/SELECTION-QUICK-REDIRECT-SUPPORT.tsv")
    headlines_src = load_tsv_git(source_rev, f"{W32_DIR}/HEADLINES.tsv")

    # Preserve existing SELECTION-RELEASE-DELTA.tsv commit column for unchanged default rows
    existing_delta_by_mod: dict[str, dict[str, str]] = {}
    if os.path.exists(DELTA_PATH):
        existing_delta_by_mod = {r["module"]: r for r in load_tsv_file(DELTA_PATH)}

    # 1. Verify published sha256 of all 92 repaired modules before replacing
    for r in relmap_rows:
        if r["kind"] == "A" and r["module"] != "PlatformWord":
            mod = r["module"]
            dst_abs = os.path.join(REPO_ROOT, r["dest_path"])
            if not os.path.exists(dst_abs):
                raise FileNotFoundError(f"Expected published file missing: {r['dest_path']}")
            cur_sha = sha256_file(dst_abs)
            pub_sha = w32_by_mod[mod]["published_sha256"]
            new_sha = w32_by_mod[mod]["new_sha256"]
            if cur_sha not in (pub_sha, new_sha):
                raise ValueError(
                    f"Pre-replace sha256 mismatch for {mod} at {r['dest_path']}: "
                    f"tree={cur_sha} expected published={pub_sha} (or already new={new_sha})"
                )
            if r["sha256"] != new_sha:
                raise ValueError(f"RELMAP sha256 != W32-SOURCES new_sha256 for {mod}")

    # Build mod -> dest_path map for OWNER-APPROVAL-LIST.md rewriting
    mod_to_tip: dict[str, str] = {m: row["tip_path"] for m, row in sel_by_mod.items()}
    for r in relmap_rows:
        if r["module"] != "-":
            mod_to_tip[r["module"]] = r["dest_path"]

    # 2. Batch-read all blobs and modes from source_rev and write to dest_path
    src_paths = [r["source_path"] for r in relmap_rows]
    blobs = git_batch_read(source_rev, src_paths)
    modes = git_ls_tree_modes(source_rev, src_paths)

    for r in relmap_rows:
        src = r["source_path"]
        dst = r["dest_path"]
        data = blobs[src]
        if dst == "docs/privacy/real-prover/OWNER-APPROVAL-LIST.md":
            data = rewrite_owner_approval_list(data.decode("utf-8"), mod_to_tip).encode("utf-8")
        elif dst == "proofs/privacy/real-prover/redirect-support/check_rsup_closure.py":
            data = rewrite_rsup_closure_checker(data.decode("utf-8")).encode("utf-8")
        h = sha256_bytes(data)
        if h != r["sha256"]:
            raise ValueError(f"Blob sha256 mismatch for {src}: got {h}, RELMAP has {r['sha256']}")
        dst_abs = os.path.join(REPO_ROOT, dst)
        os.makedirs(os.path.dirname(dst_abs), exist_ok=True)
        with open(dst_abs, "wb") as f:
            f.write(data)
        if modes.get(src) == "100755":
            st = os.stat(dst_abs)
            os.chmod(dst_abs, st.st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)

    # Remove superseded/withdrawn files left over from earlier carry runs
    carried_dests = {r["dest_path"] for r in relmap_rows}
    for stale in WITHDRAWN_STALE_PATHS:
        if stale not in carried_dests:
            stale_abs = os.path.join(REPO_ROOT, stale)
            if os.path.exists(stale_abs):
                os.remove(stale_abs)
    for stale_dir in (
        "proofs/extracted/page-wrapper/WrapAspis",
        "history/audits/privacy-page-31-33",
    ):
        d_abs = os.path.join(REPO_ROOT, stale_dir)
        if os.path.isdir(d_abs) and not os.listdir(d_abs):
            os.rmdir(d_abs)

    # 3. Generate build/proofs/selection/SELECTION-RELEASE-DELTA.tsv
    # Includes: 92 repaired published modules + PlatformWord + 588 new default-env modules
    def_unique_targets: list[str] = []
    seen_def: set[str] = set()
    for r in def_ledger:
        t = r["target"]
        if t not in seen_def:
            seen_def.add(t)
            def_unique_targets.append(t)

    quick_closure_rows = compute_quick_closure(
        source_rev, sel_by_mod, w32_sources, def_unique_targets, sel_quick_src, headlines_src
    )
    quick_only_mods = {
        r["module"]
        for r in quick_closure_rows
        if r["rule"] in ("privacy-quick-only", "emission-quick-only", "privacy-quick-override", "emission")
    } | {r["module"] for r in sel_rsup_src}
    delta_rows = []
    default_mod_to_tip: dict[str, str] = {m: row["tip_path"] for m, row in sel_by_mod.items()}

    def maybe_preserve_commit(row: dict[str, str]) -> dict[str, str]:
        old = existing_delta_by_mod.get(row["module"])
        if old is not None and all(
            old[k] == row[k] for k in ("module", "rule", "source_path", "sha256", "from", "tip_path")
        ):
            row["commit"] = old["commit"]
        return row

    for r in relmap_rows:
        mod = r["module"]
        if mod == "-":
            continue
        if r["kind"] == "A":
            if mod == "PlatformWord":
                delta_rows.append(maybe_preserve_commit({
                    "module": mod,
                    "rule": "foundations-w32",
                    "source_path": r["source_path"],
                    "commit": source_rev,
                    "sha256": r["sha256"],
                    "from": "pv-w32i",
                    "tip_path": r["dest_path"],
                }))
            else:
                delta_rows.append(maybe_preserve_commit({
                    "module": mod,
                    "rule": sel_by_mod[mod]["rule"],
                    "source_path": r["source_path"],
                    "commit": source_rev,
                    "sha256": r["sha256"],
                    "from": "w32-repaired",
                    "tip_path": r["dest_path"],
                }))
            default_mod_to_tip[mod] = r["dest_path"]
        elif r["kind"] == "B" and mod not in quick_only_mods:
            rule = match_dirmap(dirmap, r["source_path"])["rule"]
            delta_rows.append(maybe_preserve_commit({
                "module": mod,
                "rule": rule,
                "source_path": r["source_path"],
                "commit": source_rev,
                "sha256": r["sha256"],
                "from": "pv-w32i",
                "tip_path": r["dest_path"],
            }))
            default_mod_to_tip[mod] = r["dest_path"]

    delta_rows.sort(key=lambda x: x["module"])
    sel_cols = ["module", "rule", "source_path", "commit", "sha256", "from", "tip_path"]
    write_tsv(DELTA_PATH, sel_cols, delta_rows)

    # 4. Generate build/proofs/selection/SELECTION-QUICK.tsv (exact import closure of quick headlines + core)
    relmap_by_src = {r["source_path"]: r for r in relmap_rows}
    quick_rows = []
    quick_mod_to_tip: dict[str, str] = dict(default_mod_to_tip)

    for r in quick_closure_rows:
        mod = r["module"]
        if mod.startswith("ProverAspis."):
            leaf = mod.split(".", 1)[1] + ".lean"
            tree_path = f"{CLIENT_QUICK_TREE_DIR}/{leaf}"
            tree_abs = os.path.join(REPO_ROOT, tree_path)
            if not os.path.exists(tree_abs):
                raise FileNotFoundError(f"Missing repinned client-quick file: {tree_path}")
            h = sha256_file(tree_abs)
            quick_rows.append({
                "module": mod,
                "rule": "emission",
                "source_path": tree_path,
                "commit": BASE_PUBLIC_REV,
                "sha256": h,
                "from": "pin_emissions_quick_repin",
                "tip_path": tree_path,
            })
            quick_mod_to_tip[mod] = tree_path
        else:
            rm = relmap_by_src[r["source_path"]]
            quick_rows.append({
                "module": mod,
                "rule": r["rule"],
                "source_path": rm["source_path"],
                "commit": source_rev,
                "sha256": rm["sha256"],
                "from": r["from"],
                "tip_path": rm["dest_path"],
            })
            quick_mod_to_tip[mod] = rm["dest_path"]

    write_tsv(QUICK_SEL_PATH, sel_cols, quick_rows)

    # 4b. Generate build/proofs/selection/SELECTION-QUICK-REDIRECT-SUPPORT.tsv
    rsup_rows = []
    for r in sel_rsup_src:
        mod = r["module"]
        rm = relmap_by_src[r["source_path"]]
        rsup_rows.append({
            "module": mod,
            "rule": r["rule"],
            "source_path": rm["source_path"],
            "commit": source_rev,
            "sha256": rm["sha256"],
            "from": r["from"],
            "tip_path": rm["dest_path"],
        })
    write_tsv(RSUP_SEL_PATH, sel_cols, rsup_rows)

    # 5. Generate build/proofs/selection/HEADLINES.tsv (with tip_path)
    headline_rows = []
    for r in headlines_src:
        mod = r["module"]
        env = r["environment"]
        if env == "default":
            tp = default_mod_to_tip[mod]
        elif env == "quick":
            tp = quick_mod_to_tip[mod]
        else:
            raise ValueError(f"Unknown environment in HEADLINES.tsv: {env}")
        headline_rows.append({
            "module": mod,
            "theorem": r["theorem"],
            "environment": env,
            "tip_path": tp,
        })
    write_tsv(HEADLINES_PATH, ["module", "theorem", "environment", "tip_path"], headline_rows)

    print(
        f"Applied {len(relmap_rows)} files; wrote {len(delta_rows)} delta rows, "
        f"{len(quick_rows)} quick rows, {len(rsup_rows)} redirect-support rows, "
        f"{len(headline_rows)} headline rows."
    )


def parse_lean_imports(text: str) -> list[str]:
    mods = []
    in_block = 0
    for line in text.splitlines():
        s = line.strip()
        if in_block > 0:
            in_block += s.count("/-") - s.count("-/")
            continue
        if s.startswith("/-"):
            in_block += s.count("/-") - s.count("-/")
            continue
        if s.startswith("--") or not s:
            continue
        m = re.match(r"^(?:public\s+|meta\s+)?import\s+([^\s-]+)", s)
        if m:
            mods.append(m.group(1))
    return mods


def check_relmap(source_rev: str) -> int:
    failures: list[str] = []

    relmap_rows = load_tsv_file(RELMAP_PATH)
    sel_rows = load_tsv_file(SELECTION_PATH)
    delta_rows = load_tsv_file(DELTA_PATH)
    quick_rows = load_tsv_file(QUICK_SEL_PATH)
    rsup_rows = load_tsv_file(RSUP_SEL_PATH)
    headline_rows = load_tsv_file(HEADLINES_PATH)

    def_ledger = load_tsv_git(source_rev, f"{W32_DIR}/W32I-DEFAULT-LEDGER.tsv")

    # Build mod -> dest_path map for OWNER-APPROVAL-LIST.md verification
    sel_mods = {r["module"] for r in sel_rows}
    mod_to_tip: dict[str, str] = {r["module"]: r["tip_path"] for r in sel_rows}
    for r in relmap_rows:
        if r["module"] != "-":
            mod_to_tip[r["module"]] = r["dest_path"]

    # Check 1: Every destination file's sha256 equals RELMAP and source blob (or deterministic rewrite)
    src_paths = [r["source_path"] for r in relmap_rows]
    blobs = git_batch_read(source_rev, src_paths)
    # Files revised after the map was made (prover pin repair, regenerated WrapD, documents):
    # listed in UNIFIED-REVISED.tsv with the kind of evidence that justifies the new bytes.
    revised: dict[str, dict] = {}
    if os.path.exists(REVISED_PATH):
        for rr in load_tsv_file(REVISED_PATH):
            revised[rr["dest_path"]] = rr
    ledger_shas: dict[str, set[str]] = defaultdict(set)
    for lp in PINREP_LEDGERS:
        for lr in load_tsv_file(lp):
            ledger_shas[lr["target"]].add(lr["source_sha256"])
    relmap_dests = {r["dest_path"] for r in relmap_rows}
    for dp, rr in revised.items():
        if dp not in relmap_dests:
            failures.append(f"[REVISED] Row not in RELMAP.tsv: {dp}")
    for r in relmap_rows:
        dst_abs = os.path.join(REPO_ROOT, r["dest_path"])
        if not os.path.exists(dst_abs):
            failures.append(f"[SHA] Missing destination file: {r['dest_path']}")
            continue
        dst_sha = sha256_file(dst_abs)
        rv = revised.get(r["dest_path"])
        if rv is not None:
            kind = rv["kind"]
            if dst_sha == r["sha256"]:
                failures.append(f"[REVISED] Row listed but file equals RELMAP.tsv: {r['dest_path']}")
            elif kind == "lean-pinrep":
                if dst_sha != rv["sha256"] or dst_sha not in ledger_shas.get(r["dest_path"], set()):
                    failures.append(
                        f"[REVISED] {r['dest_path']}: sha {dst_sha} is not the table sha / not in the pin-repair ledger"
                    )
            elif kind == "lean-regenerated":
                if dst_sha != rv["sha256"]:
                    failures.append(f"[REVISED] {r['dest_path']}: sha {dst_sha} != table {rv['sha256']}")
            elif kind != "doc":
                failures.append(f"[REVISED] Unknown kind {kind} for {r['dest_path']}")
            continue
        expected_bytes = blobs[r["source_path"]]
        if r["dest_path"] == "docs/privacy/real-prover/OWNER-APPROVAL-LIST.md":
            expected_bytes = rewrite_owner_approval_list(
                expected_bytes.decode("utf-8"), mod_to_tip
            ).encode("utf-8")
        elif r["dest_path"] == "proofs/privacy/real-prover/redirect-support/check_rsup_closure.py":
            expected_bytes = rewrite_rsup_closure_checker(
                expected_bytes.decode("utf-8")
            ).encode("utf-8")
        src_sha = sha256_bytes(expected_bytes)
        if dst_sha != r["sha256"] or dst_sha != src_sha:
            failures.append(
                f"[SHA] Mismatch for {r['dest_path']}: dst={dst_sha} map={r['sha256']} src={src_sha}"
            )

    # Check 2: Build default & quick module maps; verify uniqueness and ledger coverage
    default_map: dict[str, str] = {}
    for r in sel_rows:
        m = r["module"]
        if m in default_map:
            failures.append(f"[UNIQ] Duplicate module in SELECTION.tsv: {m}")
        default_map[m] = r["tip_path"]

    delta_seen: set[str] = set()
    for r in delta_rows:
        m = r["module"]
        if m in delta_seen:
            failures.append(f"[UNIQ] Duplicate module in SELECTION-RELEASE-DELTA.tsv: {m}")
        delta_seen.add(m)
        default_map[m] = r["tip_path"]
        if not os.path.exists(os.path.join(REPO_ROOT, r["tip_path"])):
            failures.append(f"[EXIST] Missing delta tip_path: {r['tip_path']}")
        elif sha256_file(os.path.join(REPO_ROOT, r["tip_path"])) != r["sha256"]:
            failures.append(f"[SHA] Delta sha256 mismatch: {m} at {r['tip_path']}")

    quick_map: dict[str, str] = dict(default_map)
    quick_seen: set[str] = set()
    for r in quick_rows:
        m = r["module"]
        if m in quick_seen:
            failures.append(f"[UNIQ] Duplicate module in SELECTION-QUICK.tsv: {m}")
        quick_seen.add(m)
        quick_map[m] = r["tip_path"]
        if not os.path.exists(os.path.join(REPO_ROOT, r["tip_path"])):
            failures.append(f"[EXIST] Missing quick tip_path: {r['tip_path']}")
        elif sha256_file(os.path.join(REPO_ROOT, r["tip_path"])) != r["sha256"]:
            failures.append(f"[SHA] Quick sha256 mismatch: {m} at {r['tip_path']}")

    rsup_map: dict[str, str] = dict(quick_map)
    rsup_seen: set[str] = set()
    for r in rsup_rows:
        m = r["module"]
        if m in rsup_seen:
            failures.append(f"[UNIQ] Duplicate module in SELECTION-QUICK-REDIRECT-SUPPORT.tsv: {m}")
        if m in quick_seen or m in default_map:
            failures.append(f"[UNIQ] Redirect-support module already in default/quick: {m}")
        rsup_seen.add(m)
        rsup_map[m] = r["tip_path"]
        if not os.path.exists(os.path.join(REPO_ROOT, r["tip_path"])):
            failures.append(f"[EXIST] Missing redirect-support tip_path: {r['tip_path']}")
        elif sha256_file(os.path.join(REPO_ROOT, r["tip_path"])) != r["sha256"]:
            failures.append(f"[SHA] Redirect-support sha256 mismatch: {m} at {r['tip_path']}")

    # Ensure void lean-b3/R2LInterfaces.lean is never carried
    for r in relmap_rows:
        if r["source_path"] == "evidence/r2l-pin3-20261202/lean-b3/R2LInterfaces.lean":
            failures.append("[VOID] Forbidden lean-b3/R2LInterfaces.lean carried!")

    # Verify every module of W32I-DEFAULT-LEDGER
    for r in def_ledger:
        m = target_module_name(r["target"])
        if m not in default_map:
            failures.append(f"[LEDGER-DEF] Module missing from default env: {m} ({r['target']})")

    # Verify SELECTION-QUICK.tsv is the exact import closure of quick headlines
    q_seeds = sorted({r["module"] for r in headline_rows if r["environment"] == "quick"})
    q_visited: set[str] = set()
    q_queue = list(q_seeds)
    while q_queue:
        m = q_queue.pop(0)
        if m in q_visited:
            continue
        q_visited.add(m)
        if m not in quick_map:
            continue
        with open(os.path.join(REPO_ROOT, quick_map[m]), "r", encoding="utf-8", errors="replace") as f:
            txt = f.read()
        for imp in parse_lean_imports(txt):
            if any(imp == p or imp.startswith(p + ".") for p in EXT_IMPORT_PREFIXES):
                continue
            if imp not in q_visited and imp in quick_map:
                q_queue.append(imp)
    unreached_quick = sorted(quick_seen - q_visited)
    if unreached_quick:
        failures.append(f"[QUICK-CLOSURE] Unreached modules in SELECTION-QUICK.tsv: {unreached_quick}")

    # Check 3: Every import of every carried Lean module resolves in its environment
    quick_only_mods = {r["module"] for r in quick_rows if r["module"] not in default_map}
    quick_override_mods = {r["module"] for r in quick_rows if r["module"] in default_map}

    for r in relmap_rows:
        if not r["dest_path"].endswith(".lean") or r["module"] == "-":
            continue
        mod = r["module"]
        with open(os.path.join(REPO_ROOT, r["dest_path"]), "r", encoding="utf-8", errors="replace") as f:
            txt = f.read()
        if mod in rsup_seen:
            universe = rsup_map
            env_label = "redirect-support"
        elif (r["kind"] == "C") or (mod in quick_only_mods):
            universe = quick_map
            env_label = "quick"
        else:
            universe = default_map
            env_label = "default"
        for imp in parse_lean_imports(txt):
            if any(imp == p or imp.startswith(p + ".") for p in EXT_IMPORT_PREFIXES):
                continue
            if imp not in universe:
                failures.append(f"[IMPORT-{env_label}] {mod} ({r['dest_path']}) imports unknown {imp}")

    # Check 3b: NO carried Lean file under proofs/ imports WrapAspis or mentions WrapAspis outside comments
    wrapaspis_re = re.compile(r"\bWrapAspis\b")
    for r in relmap_rows:
        dst = r["dest_path"]
        if not (dst.startswith("proofs/") and dst.endswith(".lean")):
            continue
        with open(os.path.join(REPO_ROOT, dst), "r", encoding="utf-8", errors="replace") as f:
            txt = f.read()
        for imp in parse_lean_imports(txt):
            if imp == "WrapAspis" or imp.startswith("WrapAspis."):
                failures.append(f"[WRAPASPIS-IMPORT] {dst} imports {imp}")
        code = strip_lean_comments(txt)
        if wrapaspis_re.search(code):
            failures.append(f"[WRAPASPIS-IDENT] {dst} references WrapAspis outside comments")

    # Check 3c: No forbidden retired module appears under proofs/ or in any selection table
    def is_forbidden_mod(m: str) -> bool:
        return m in FORBIDDEN_PROOFS_MODULES or any(m.startswith(p) for p in FORBIDDEN_PROOFS_PREFIXES)

    for tbl_name, rows in (
        ("SELECTION-RELEASE-DELTA.tsv", delta_rows),
        ("SELECTION-QUICK.tsv", quick_rows),
        ("SELECTION-QUICK-REDIRECT-SUPPORT.tsv", rsup_rows),
        ("HEADLINES.tsv", headline_rows),
    ):
        for r in rows:
            if is_forbidden_mod(r["module"]):
                failures.append(f"[FORBIDDEN-MOD] {r['module']} in {tbl_name}")
    for root, _, files in os.walk(os.path.join(REPO_ROOT, "proofs")):
        for fn in files:
            if not fn.endswith(".lean"):
                continue
            rel = os.path.relpath(os.path.join(root, fn), REPO_ROOT)
            m = target_module_name(rel)
            if is_forbidden_mod(m) or "/WrapAspis/" in rel:
                failures.append(f"[FORBIDDEN-FILE] Retired file present under proofs/: {rel}")

    # Check 4: No carried file names an old-layout path in a way a tool reads
    active_old_hits: list[tuple[str, int, str]] = []
    comment_old_hits: list[tuple[str, int, str]] = []
    history_old_hits: list[tuple[str, int]] = []

    for r in relmap_rows:
        dst = r["dest_path"]
        dst_abs = os.path.join(REPO_ROOT, dst)
        with open(dst_abs, "r", encoding="utf-8", errors="replace") as f:
            txt = f.read()

        if dst.startswith("history/"):
            cnt = sum(1 for line in txt.splitlines() if OLD_LAYOUT_PAT.search(line))
            if cnt:
                history_old_hits.append((dst, cnt))
            continue

        if dst.endswith(".lean"):
            in_block = 0
            for i, line in enumerate(txt.splitlines(), 1):
                s = line.strip()
                is_comment = False
                if in_block > 0:
                    is_comment = True
                    in_block += s.count("/-") - s.count("-/")
                elif s.startswith("/-"):
                    is_comment = True
                    in_block += s.count("/-") - s.count("-/")
                elif s.startswith("--"):
                    is_comment = True
                if OLD_LAYOUT_PAT.search(line):
                    m = OLD_LAYOUT_PAT.search(line)
                    cidx = line.find("--")
                    if is_comment or (cidx != -1 and cidx < m.start()):
                        comment_old_hits.append((dst, i, s[:100]))
                    else:
                        active_old_hits.append((dst, i, s[:100]))
        elif dst.endswith(".sh") or dst.endswith(".py"):
            for i, line in enumerate(txt.splitlines(), 1):
                s = line.strip()
                if OLD_LAYOUT_PAT.search(line):
                    if s.startswith("#"):
                        comment_old_hits.append((dst, i, s[:100]))
                    else:
                        active_old_hits.append((dst, i, s[:100]))
        elif dst.endswith(".md") or dst.endswith(".txt"):
            for i, line in enumerate(txt.splitlines(), 1):
                if OLD_LAYOUT_PAT.search(line):
                    comment_old_hits.append((dst, i, line.strip()[:100]))

    for hit in active_old_hits:
        failures.append(f"[OLD-PATH-ACTIVE] {hit[0]}:{hit[1]}: {hit[2]}")

    # Check 5: Exactly the 3 quick-restated modules (+ 4 ProverAspis emission overrides) have 2 versions
    expected_overrides = {
        "CompilerRowClient28d",
        "CompilerRowClient28e",
        "CompilerRowBindEntry32b",
        "ProverAspis.TypesExternal",
        "ProverAspis.Types",
        "ProverAspis.FunsExternal",
        "ProverAspis.Funs",
    }
    if quick_override_mods != expected_overrides:
        failures.append(
            f"[TWO-VER] Unexpected cross-env overrides: got={sorted(quick_override_mods)} "
            f"expected={sorted(expected_overrides)}"
        )

    # Also check RELMAP itself has no duplicate module names except the 3 quick-restated (which have 1 in SELECTION.tsv + 1 in RELMAP)
    relmap_mod_paths: dict[str, list[str]] = defaultdict(list)
    for r in relmap_rows:
        if r["module"] != "-":
            relmap_mod_paths[r["module"]].append(r["dest_path"])
    for m, ps in relmap_mod_paths.items():
        if len(ps) > 1:
            failures.append(f"[TWO-VER] Module appears twice in RELMAP: {m} -> {ps}")

    # Check 6: Protected trees unchanged vs BASE_PUBLIC_REV
    protected = ["README.md", "build/proofs/selection/SELECTION.tsv"]
    diff_out = subprocess.check_output(
        ["git", "diff", "--name-only", BASE_PUBLIC_REV, "--", *protected],
        cwd=REPO_ROOT,
        text=True,
    ).strip()
    if diff_out:
        failures.append(f"[PROTECTED] Modified protected files:\n{diff_out}")
    # All Rust, programs, page crate and Cargo files equal the notes candidate.
    protected_rust = ["crates", "programs", "xtask", "demo-solflare-browser", "Cargo.toml", "Cargo.lock", ".cargo"]
    diff_out = subprocess.check_output(
        ["git", "diff", "--name-only", NOTES_CANDIDATE_REV, "--", *protected_rust],
        cwd=REPO_ROOT,
        text=True,
    ).strip()
    if diff_out:
        failures.append(f"[PROTECTED-RUST] Differs from the notes candidate {NOTES_CANDIDATE_REV}:\n{diff_out}")

    # Check 7: Host identifiers across carried + generated files
    check_files = [r["dest_path"] for r in relmap_rows] + [
        "build/proofs/selection/SELECTION-RELEASE-DELTA.tsv",
        "build/proofs/selection/SELECTION-QUICK.tsv",
        "build/proofs/selection/SELECTION-QUICK-REDIRECT-SUPPORT.tsv",
        "build/proofs/selection/HEADLINES.tsv",
        "tools/relmap/RELMAP.tsv",
        "tools/relmap/DIRMAP.tsv",
    ]
    for rel in check_files:
        with open(os.path.join(REPO_ROOT, rel), "r", encoding="utf-8", errors="replace") as f:
            txt = f.read()
        hits = HOST_ID_PAT.findall(txt)
        if hits:
            failures.append(f"[HOST-ID] {rel}: {sorted(set(hits))}")

    # Check 8: HEADLINES.tsv rows resolve
    for r in headline_rows:
        env = r["environment"]
        m = r["module"]
        tp = r["tip_path"]
        env_map = default_map if env == "default" else quick_map
        if env_map.get(m) != tp:
            failures.append(f"[HEADLINE] {m} ({env}): tip_path={tp} != env_map={env_map.get(m)}")
        if not os.path.exists(os.path.join(REPO_ROOT, tp)):
            failures.append(f"[HEADLINE] Missing file for {m}: {tp}")

    # Check 9: Owner approval quotes checker passes
    checker = os.path.join(REPO_ROOT, "docs/privacy/real-prover/check_owner_approval_quotes.py")
    if not os.path.exists(checker):
        failures.append("[QUOTES] Missing docs/privacy/real-prover/check_owner_approval_quotes.py")
    else:
        proc = subprocess.run(
            [sys.executable, checker, "--check"],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0:
            failures.append(f"[QUOTES] check_owner_approval_quotes.py failed: {proc.stderr.strip()}")
        else:
            print(f"  Owner approval quotes: {proc.stdout.strip()}")

    # Check 10: Redirect-support closure checker passes
    rsup_checker = os.path.join(
        REPO_ROOT, "proofs/privacy/real-prover/redirect-support/check_rsup_closure.py"
    )
    if not os.path.exists(rsup_checker):
        failures.append("[RSUP] Missing proofs/privacy/real-prover/redirect-support/check_rsup_closure.py")
    else:
        proc = subprocess.run(
            [sys.executable, rsup_checker],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0 or "VERDICT=PASS_WRAPASPIS_FREE_CLOSURE" not in proc.stdout:
            failures.append(
                f"[RSUP] check_rsup_closure.py failed (rc={proc.returncode}): {proc.stdout.strip()} {proc.stderr.strip()}"
            )
        else:
            verdict_line = [ln for ln in proc.stdout.splitlines() if ln.startswith("VERDICT=")]
            print(f"  Redirect-support closure: {verdict_line[0] if verdict_line else 'PASS'}")

    # Check 11 (unified tree): every import of every Lean file listed in the release tables resolves
    # inside this tree or SELECTION.tsv (own modules); standard libraries are by reference.
    universe: dict[str, str] = dict(rsup_map)
    extra_rows: list[tuple[str, str, str]] = []  # (table, module, path)
    for r in load_tsv_file(PINSTEP_SEL_PATH):
        universe[r["module"]] = r["tip_path"]
        extra_rows.append(("SELECTION-PINSTEP-CHANGES.tsv", r["module"], r["tip_path"]))
    pq_rows = load_tsv_file(PQ_CHANGES_PATH)
    for r in pq_rows:
        universe[r["module"]] = r["new_tip_path"]
        extra_rows.append(("SELECTION-PQ-CHANGES.tsv", r["module"], r["new_tip_path"]))
    pool_rows = load_tsv_file(POOL_CONE_PATH)
    for r in pool_rows:
        if r["module"] not in universe:
            universe[r["module"]] = r["source_path"]
    listed: list[tuple[str, str, str]] = list(extra_rows)
    for tbl, rows in (
        ("SELECTION-RELEASE-DELTA.tsv", delta_rows),
        ("SELECTION-QUICK.tsv", quick_rows),
        ("SELECTION-QUICK-REDIRECT-SUPPORT.tsv", rsup_rows),
    ):
        listed += [(tbl, r["module"], r["tip_path"]) for r in rows]
    listed += [("HEADLINES.tsv", r["module"], r["tip_path"]) for r in headline_rows]
    seen_files: set[tuple[str, str]] = set()
    checked_files = 0
    for tbl, mod, path in listed:
        if not path.endswith(".lean") or (tbl, path) in seen_files:
            continue
        seen_files.add((tbl, path))
        ap = os.path.join(REPO_ROOT, path)
        if not os.path.exists(ap):
            failures.append(f"[UNIFIED-IMPORT] {tbl}: missing file {path}")
            continue
        checked_files += 1
        with open(ap, "r", encoding="utf-8", errors="replace") as f:
            txt = f.read()
        for imp in parse_lean_imports(txt):
            if any(imp == p or imp.startswith(p + ".") for p in EXT_IMPORT_PREFIXES):
                continue
            if imp not in universe and imp not in sel_mods:
                failures.append(f"[UNIFIED-IMPORT] {tbl}: {mod} ({path}) imports unknown {imp}")
    print(f"  Unified import resolution: {checked_files} listed Lean files checked in 5 tables (+ pin-step changes)")

    # Print summary
    kind_counts = Counter(r["kind"] for r in relmap_rows)
    print(f"CHECK SUMMARY (source_rev={source_rev}):")
    print(f"  Carried files: {len(relmap_rows)} ({dict(sorted(kind_counts.items()))})")
    print(f"  Default delta rows: {len(delta_rows)} (default universe: {len(default_map)} modules)")
    print(f"  Quick selection rows: {len(quick_rows)} (quick universe: {len(quick_map)} modules)")
    print(f"  Redirect-support rows: {len(rsup_rows)} (rsup universe: {len(rsup_map)} modules)")
    print(f"  Headlines rows: {len(headline_rows)}")
    print(f"  Active old-layout path hits (proofs/ & build/): {len(active_old_hits)}")
    print(f"  Comment-only old-layout path mentions (proofs/ & build/): {len(comment_old_hits)}")
    for dst, ln, snippet in comment_old_hits:
        print(f"    - {dst}:{ln}: {snippet}")
    print(f"  Historical record files with old-layout paths (history/w32-records/): {len(history_old_hits)}")
    for dst, cnt in history_old_hits:
        print(f"    - {dst}: {cnt} lines")
    print(f"  Failures: {len(failures)}")
    for f in failures:
        print(f"  FAIL: {f}")

    return 0 if not failures else 1


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--source-rev", default=DEFAULT_SOURCE_REV)
    ap.add_argument("--build-map", action="store_true")
    ap.add_argument("--apply", action="store_true")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--all", action="store_true")
    args = ap.parse_args()

    if not (args.build_map or args.apply or args.check or args.all):
        ap.error("Specify one of --build-map, --apply, --check, or --all")

    if args.build_map or args.all:
        build_relmap(args.source_rev)
    if args.apply or args.all:
        apply_relmap(args.source_rev)
    if args.check or args.all:
        return check_relmap(args.source_rev)
    return 0


if __name__ == "__main__":
    sys.exit(main())
