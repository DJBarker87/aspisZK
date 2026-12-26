"""Verify Lean source hashes, headline import graphs, and committed axiom logs.

Runs without Lean or a build host using Python 3.10+ standard library only.
Delegates full manifest regeneration checks to docs/v2-128/replay/build_manifest.py
--check, then independently checks every row of SELECTION-V2.tsv, the transitive
import graph of every headline in HEADLINES.tsv, and every committed #print axioms
record against ALLOWLIST.tsv.
"""
from __future__ import annotations

from collections import defaultdict
import csv
import graphlib
from pathlib import Path
import re
import subprocess
import sys

V2_DIR = Path("docs/v2-128")
REPLAY_DIR = V2_DIR / "replay"
HEADLINES = REPLAY_DIR / "HEADLINES.tsv"
SELECTION = REPLAY_DIR / "SELECTION-V2.tsv"
ALLOWLIST = REPLAY_DIR / "ALLOWLIST.tsv"

sys.path.insert(0, str(REPLAY_DIR))
import build_manifest  # noqa: E402

FORBIDDEN_AXIOMS = {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}


def require(cond: bool, msg: str) -> None:
    if not cond:
        sys.exit(f"FAIL {msg}")


def check_manifest_script() -> None:
    res = subprocess.run(
        [sys.executable, "-B", str(REPLAY_DIR / "build_manifest.py"), "--check"],
        text=True,
        capture_output=True,
        check=False,
    )
    if res.returncode != 0:
        sys.stderr.write(res.stdout)
        sys.stderr.write(res.stderr)
        sys.exit(f"FAIL build_manifest.py --check exited {res.returncode}")
    for line in res.stdout.splitlines():
        if line.startswith(("OK:", "External library", "Active-root duplicates")):
            print(f"  {line}")


def check_selection_and_graph() -> tuple[int, int]:
    with SELECTION.open() as f:
        sel_rows = list(csv.DictReader(f, delimiter="\t"))

    compiled: dict[str, dict[str, str]] = {}
    lib_pins = 0
    fixture_pins = 0
    for r in sel_rows:
        rule = r["rule"]
        if rule in ("toolchain", "library"):
            lib_pins += 1
            continue
        if rule == "fixture":
            p = Path(r["source_path"])
            require(p.is_file(), f"missing fixture {p}")
            require(build_manifest.sha256_file(p) == r["sha256"], f"fixture sha256 mismatch: {p}")
            fixture_pins += 1
            continue
        mod = r["module"]
        require(mod not in compiled, f"duplicate module in SELECTION-V2.tsv: {mod}")
        compiled[mod] = r

    # Verify every repo-backed Lean source file hash directly against SELECTION-V2.tsv.
    repo_checked = 0
    emitted_modules: list[str] = []
    generated_modules = 0
    for mod, r in compiled.items():
        sp = r["source_path"]
        if sp.startswith("emit:"):
            emitted_modules.append(f"{mod}={r['sha256'][:8]}")
        elif sp.startswith("gen:"):
            generated_modules += 1
        else:
            p = Path(sp)
            require(p.is_file(), f"missing Lean source {p} for {mod}")
            got = build_manifest.sha256_file(p)
            require(got == r["sha256"], f"Lean source sha256 mismatch for {mod}: {p}")
            repo_checked += 1

    # Verify headline declarations exist in their listed source files and walk their import graph.
    with HEADLINES.open() as f:
        headlines = list(csv.DictReader(f, delimiter="\t"))
    require(len(headlines) > 0, "HEADLINES.tsv is empty")
    hl_mods = list(dict.fromkeys(r["module"] for r in headlines))
    for r in headlines:
        mod = r["module"]
        require(mod in compiled, f"headline module missing from SELECTION-V2.tsv: {mod}")
        sp = Path(r["source_path"])
        require(sp.is_file(), f"missing headline source {sp}")
        leaf = r["declaration"].split(".")[-1]
        text = build_manifest.strip_lean_comments(sp.read_text())
        pat = rf"\b(?:theorem|lemma|def|abbrev|noncomputable\s+def|noncomputable\s+theorem|instance)\s+{re.escape(leaf)}\b"
        require(re.search(pat, text) is not None, f"declaration {r['declaration']} not found in {sp}")

    # Build dependency graph directly from on-disk repo sources and verify acyclicity + closure.
    deps: dict[str, set[str]] = {}
    ext_imports: set[str] = set()
    todo = list(hl_mods)
    while todo:
        mod = todo.pop()
        if mod in deps:
            continue
        r = compiled[mod]
        sp = r["source_path"]
        if sp.startswith(("emit:", "gen:")):
            # Emitted/generated modules were verified by build_manifest.py --check.
            deps[mod] = set()
            continue
        imports = build_manifest.parse_imports(Path(sp).read_text())
        mod_deps: set[str] = set()
        for imp in imports:
            if imp in compiled:
                mod_deps.add(imp)
            elif imp.split(".")[0] in build_manifest.EXTERNAL_ROOTS:
                ext_imports.add(imp)
            else:
                require(False, f"unresolved import '{imp}' in {mod} ({sp})")
        deps[mod] = mod_deps
        todo.extend(mod_deps)

    order = list(graphlib.TopologicalSorter(deps).static_order())
    require(len(order) > 0, "empty import graph")
    print(
        f"PASS SELECTION-V2.tsv: {len(compiled)} compiled modules "
        f"({repo_checked} on-disk hashes checked, {generated_modules} generated, "
        f"{len(emitted_modules)} emitted, {lib_pins} library pins, {fixture_pins} fixtures)"
    )
    print(
        f"PASS HEADLINES.tsv import graph: {len(headlines)} headlines across "
        f"{len(hl_mods)} modules; on-disk walk acyclic ({len(order)} direct nodes, "
        f"{len(ext_imports)} external imports)"
    )
    em_summary = ", ".join(m for m in sorted(emitted_modules) if ".Funs=" in m)
    print(f"NOTE replay manifest emitted targets: {em_summary}")
    print(
        "NOTE V2-PIN-5 / V2-PIN-5R targets AspisV2.Funs=323ccaad, "
        "AspisV2Prover.Funs=6dd16b61, AspisV2Pool.Funs=5b6689ea (see pin_check5.sh / V2-PIN-5.md)."
    )
    return len(compiled), len(headlines)


def check_committed_axioms() -> None:
    with HEADLINES.open() as f:
        headlines = list(csv.DictReader(f, delimiter="\t"))

    raw_allow: dict[str, set[str]] = defaultdict(set)
    with ALLOWLIST.open() as f:
        for r in csv.DictReader(f, delimiter="\t"):
            raw_allow[r["profile"]].add(r["axiom"])

    allow_map = {
        "standard": set(raw_allow["standard"]),
        "verifier_pure": raw_allow["standard"] | raw_allow["verifier_pure"],
        "verifier_host": raw_allow["standard"] | raw_allow["verifier_pure"] | raw_allow["verifier_host"],
        "verifier_adapter_host": (
            raw_allow["standard"] | raw_allow["verifier_pure"]
            | raw_allow["verifier_host"] | raw_allow["verifier_adapter_host"]
        ),
        "prover_host": raw_allow["standard"] | raw_allow["prover_host"],
        "pool_host": raw_allow["standard"] | raw_allow["pool_host"],
        "joint_pool_verifier_pure": raw_allow["standard"] | raw_allow["verifier_pure"] | raw_allow["pool_host"],
        "joint_pool_verifier_host": (
            raw_allow["standard"] | raw_allow["verifier_pure"]
            | raw_allow["verifier_host"] | raw_allow["pool_host"]
        ),
        "joint_pool_verifier_adapter": (
            raw_allow["standard"] | raw_allow["verifier_pure"] | raw_allow["verifier_host"]
            | raw_allow["verifier_adapter_host"] | raw_allow["pool_host"]
        ),
    }

    recorded: dict[str, tuple[list[str], str]] = {}
    for p in sorted(V2_DIR.rglob("*axiom*")):
        if p.suffix not in (".tsv", ".txt") or not p.is_file():
            continue
        rel = str(p.relative_to(V2_DIR))
        if rel.startswith("lean/"):
            continue
        text = p.read_text(errors="replace")
        if p.suffix == ".tsv":
            lines = text.splitlines()
            if lines:
                hdr = [h.strip() for h in lines[0].split("\t")]
                di = hdr.index("declaration") if "declaration" in hdr else (hdr.index("name") if "name" in hdr else -1)
                if di >= 0 and "axioms" in hdr:
                    ai = hdr.index("axioms")
                    for ln in lines[1:]:
                        parts = ln.split("\t")
                        if len(parts) > max(di, ai):
                            raw_ax = re.sub(r"\s+", " ", parts[ai].strip()).strip("[]")
                            axs = [x.strip() for x in re.split(r"[,;]", raw_ax) if x.strip() and x.strip() not in ("none", "[]", "-")]
                            recorded[parts[di].strip()] = (sorted(set(axs)), rel)
                elif di >= 0 and "standard_axioms" in hdr and "opaque_extern_axioms" in hdr:
                    si, oi = hdr.index("standard_axioms"), hdr.index("opaque_extern_axioms")
                    for ln in lines[1:]:
                        parts = ln.split("\t")
                        if len(parts) > max(di, si):
                            s_raw = parts[si].strip().strip("[]")
                            o_raw = parts[oi].strip().strip("[]") if len(parts) > oi else ""
                            axs = [x.strip() for x in re.split(r"[,;]", s_raw + "," + o_raw) if x.strip() and x.strip() not in ("none", "[]", "-")]
                            recorded[parts[di].strip()] = (sorted(set(axs)), rel)
                elif di >= 0 and "standard" in hdr and "imported_externs" in hdr:
                    si, oi = hdr.index("standard"), hdr.index("imported_externs")
                    for ln in lines[1:]:
                        parts = ln.split("\t")
                        if len(parts) > max(di, si):
                            s_raw = parts[si].strip().strip("[]")
                            o_raw = parts[oi].strip().strip("[]") if len(parts) > oi else ""
                            axs = [x.strip() for x in re.split(r"[,;]", s_raw + "," + o_raw) if x.strip() and x.strip() not in ("none", "[]", "-")]
                            recorded[parts[di].strip()] = (sorted(set(axs)), rel)
        for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.S):
            raw_ax = re.sub(r"\s+", " ", m.group(2).strip())
            axs = [x.strip() for x in raw_ax.split(",") if x.strip()]
            recorded[m.group(1)] = (sorted(set(axs)), rel)
        for m in re.finditer(r"'([^']+)' does not depend on any axioms", text):
            recorded[m.group(1)] = ([], rel)

    found = 0
    ok = 0
    violations: list[str] = []
    for r in headlines:
        decl, prof = r["declaration"], r["axiom_profile"]
        if decl not in recorded:
            continue
        axs, src = recorded[decl]
        found += 1
        ax_set = set(axs)
        allowed = allow_map.get(prof, set())
        forb = ax_set & FORBIDDEN_AXIOMS
        is_pool = prof == "pool_host" or prof.startswith("joint_pool_")
        extra = {a for a in ax_set if a not in allowed and not (is_pool and f"AspisV2Pool.{a}" in allowed)}
        if forb or extra:
            violations.append(f"{decl} ({prof}): forbidden={sorted(forb)} extra={sorted(extra)} [{src}]")
        else:
            ok += 1

    require(not violations, "axiom allow-list violations: " + "; ".join(violations[:5]))
    print(
        f"PASS committed #print axioms logs: {found}/{len(headlines)} headlines have recorded logs, "
        f"{ok}/{found} match ALLOWLIST.tsv, 0 violations (no Lean executed)"
    )


def main() -> int:
    print("Checking docs/v2-128/replay manifest and import graphs (no Lean required)...")
    check_manifest_script()
    check_selection_and_graph()
    check_committed_axioms()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
