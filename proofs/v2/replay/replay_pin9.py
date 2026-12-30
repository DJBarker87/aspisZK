#!/usr/bin/env python3
"""Clean-room V2-PIN-9 replay driver (PIN-7 closure + b3model/Rank5/Cost3 + PIN-9 + nkmodel/nkwallet/nkrefine/complete9).

Builds every module in the V2-PIN-9 Lean selection from completely empty object
directories inside capped systemd scopes (MemoryHigh=6G, MemoryMax=8G,
MemorySwapMax=0), Lean -j1, with zero reuse of per-lane or historical object caches.
"""

from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import csv
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

if not __debug__:
    sys.exit("Assertions required")

REPLAY_DIR = Path(__file__).resolve().parent
V2_DIR = REPLAY_DIR.parent
REPO_ROOT = V2_DIR.parent.parent

EXTERNAL_ROOTS = {
    "Init", "Std", "Lean", "Lake", "Mathlib", "Aeneas",
    "Batteries", "Aesop", "Qq", "Plausible", "LeanSearchClient",
    "ImportGraph", "ProofWidgets", "Cli",
}


def rows(path: Path) -> list[dict[str, str]]:
    with path.open() as fh:
        return list(csv.DictReader(fh, delimiter="\t"))


def sha_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha_file(path: Path) -> str:
    return sha_bytes(path.read_bytes())


def rel(mod: str) -> str:
    return mod.replace(".", "/")


def checked(src: Path, digest: str) -> Path:
    got = sha_file(src)
    assert got == digest, f"SHA-256 mismatch for {src}: got {got}, expected {digest}"
    return src


def strip_lean_comments(text: str) -> str:
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i : i + 2] == "--":
            nl = text.find("\n", i)
            if nl == -1:
                break
            out.append("\n")
            i = nl + 1
        elif text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            if text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def parse_imports(text: str) -> list[str]:
    clean = strip_lean_comments(text)
    return re.findall(r"^(?:(?:public|private|meta|all)\s+)*import\s+([A-Za-z0-9_.']+)", clean, re.M)


def extract_struct_block(text: str, marker: str) -> str:
    idx = text.index(marker)
    doc_start = text.rfind("/--", 0, idx)
    if doc_start != -1 and text[doc_start:idx].count("\n\n") == 0:
        start = doc_start
    else:
        start = idx
    end = text.find("\n\n", idx)
    if end == -1:
        end = len(text)
    return text[start:end].rstrip() + "\n"


def stage_funs_ns(raw_text: str, old_ns: str, new_ns: str, types_import: str, ext_import: str) -> str:
    old_imp_types = f"public import {old_ns}.Types"
    old_imp_ext = f"public import {old_ns}.FunsExternal"
    old_open_ns = f"namespace {old_ns}"
    old_end_ns = f"end {old_ns}"
    assert raw_text.count(old_imp_types) == 1, old_imp_types
    assert raw_text.count(old_imp_ext) == 1, old_imp_ext
    assert raw_text.count(old_open_ns) == 1, old_open_ns
    assert raw_text.count(old_end_ns) == 1, old_end_ns
    out = raw_text.replace(old_imp_types, f"public import {types_import}", 1)
    out = out.replace(old_imp_ext, f"public import {ext_import}", 1)
    out = out.replace(old_open_ns, f"namespace {new_ns}\nopen {old_ns}", 1)
    out = out.replace(old_end_ns, f"end {new_ns}", 1)
    return out


def stage_pin9_emissions(pin9_emit: Path, dst_dir: Path) -> list[tuple[str, str, Path, str, str]]:
    """Verify all 12 raw PIN-9 Lean files against pin9-raw-lean.sha256 and stage AspisV2{,Prover,Client}Pin8."""
    expected = {}
    for line in (V2_DIR / "pin9/pin9-raw-lean.sha256").read_text().splitlines():
        line = line.strip()
        if line:
            d, r = line.split()
            expected[r] = d
    assert len(expected) == 16

    expected8 = {}
    for line in (V2_DIR / "pin24/pin24-raw-lean.sha256").read_text().splitlines():
        line = line.strip()
        if line:
            d, r = line.split()
            expected8[r] = d
    for k, v in expected.items():
        if k.startswith("pool/") or k.endswith("_Template.lean"):
            assert expected8[k] == v, f"Unexpected change vs PIN-8 for {k}"

    def verify_read(path: Path, key: str) -> str:
        return checked(path, expected[key]).read_text()

    ver_types_raw = verify_read(pin9_emit / "verifier/emission/raw/AspisV2/Types.lean", "verifier/raw/AspisV2/Types.lean")
    ver_funs_raw = verify_read(pin9_emit / "verifier/emission/raw/AspisV2/Funs.lean", "verifier/raw/AspisV2/Funs.lean")
    verify_read(pin9_emit / "verifier/emission/raw/AspisV2/TypesExternal_Template.lean", "verifier/raw/AspisV2/TypesExternal_Template.lean")
    verify_read(pin9_emit / "verifier/emission/raw/AspisV2/FunsExternal_Template.lean", "verifier/raw/AspisV2/FunsExternal_Template.lean")

    prv_types_raw = verify_read(pin9_emit / "prover/emission/raw/AspisV2Prover/Types.lean", "prover/raw/AspisV2Prover/Types.lean")
    prv_funs_raw = verify_read(pin9_emit / "prover/emission/raw/AspisV2Prover/Funs.lean", "prover/raw/AspisV2Prover/Funs.lean")
    verify_read(pin9_emit / "prover/emission/raw/AspisV2Prover/TypesExternal_Template.lean", "prover/raw/AspisV2Prover/TypesExternal_Template.lean")
    verify_read(pin9_emit / "prover/emission/raw/AspisV2Prover/FunsExternal_Template.lean", "prover/raw/AspisV2Prover/FunsExternal_Template.lean")

    cli_types_raw = verify_read(pin9_emit / "client/raw/AspisV2Client/Types.lean", "client/raw/AspisV2Client/Types.lean")
    cli_funs_raw = verify_read(pin9_emit / "client/raw/AspisV2Client/Funs.lean", "client/raw/AspisV2Client/Funs.lean")
    verify_read(pin9_emit / "client/raw/AspisV2Client/TypesExternal_Template.lean", "client/raw/AspisV2Client/TypesExternal_Template.lean")
    verify_read(pin9_emit / "client/raw/AspisV2Client/FunsExternal_Template.lean", "client/raw/AspisV2Client/FunsExternal_Template.lean")
    _ = (ver_types_raw, prv_types_raw)

    staged: list[tuple[str, str, Path, str, str]] = []

    # 1. AspisV2Pin8 (PIN-9 verifier 3d002b03): re-exports PIN-7 AspisV2.Types cleanly.
    d_ver = dst_dir / "AspisV2Pin8"
    d_ver.mkdir(parents=True, exist_ok=True)
    (d_ver / "Types.lean").write_text(
        "module\n"
        "public import Aeneas\n"
        "public import AspisV2.Types\n"
        "@[expose] public section\n"
        "namespace AspisV2Pin8\n"
        "end AspisV2Pin8\n"
    )
    (d_ver / "Funs.lean").write_text(
        stage_funs_ns(ver_funs_raw, "AspisV2", "AspisV2Pin8", "AspisV2Pin8.Types", "AspisV2.FunsExternal")
    )
    staged.append(("pin9_emit", "AspisV2Pin8.Types", d_ver / "Types.lean", "emit-pin9", "emit-pin9:AspisV2Pin8/Types.lean"))
    staged.append(("pin9_emit", "AspisV2Pin8.Funs", d_ver / "Funs.lean", "emit-pin9", "emit-pin9:AspisV2Pin8/Funs.lean"))

    # 2. AspisV2ProverPin8 (PIN-9 prover 1e91640d)
    d_prv = dst_dir / "AspisV2ProverPin8"
    d_prv.mkdir(parents=True, exist_ok=True)
    (d_prv / "Types.lean").write_text(
        "module\n"
        "public import Aeneas\n"
        "public import AspisV2Prover.Types\n"
        "@[expose] public section\n"
        "namespace AspisV2ProverPin8\n"
        "end AspisV2ProverPin8\n"
    )
    (d_prv / "Funs.lean").write_text(
        stage_funs_ns(prv_funs_raw, "AspisV2Prover", "AspisV2ProverPin8", "AspisV2ProverPin8.Types", "AspisV2Prover.FunsExternal")
    )
    staged.append(("pin9_emit", "AspisV2ProverPin8.Types", d_prv / "Types.lean", "emit-pin9", "emit-pin9:AspisV2ProverPin8/Types.lean"))
    staged.append(("pin9_emit", "AspisV2ProverPin8.Funs", d_prv / "Funs.lean", "emit-pin9", "emit-pin9:AspisV2ProverPin8/Funs.lean"))

    # 3. AspisV2ClientPin8 (PIN-9 client 86239948)
    d_cli = dst_dir / "AspisV2ClientPin8"
    d_cli.mkdir(parents=True, exist_ok=True)
    witness_block = extract_struct_block(
        cli_types_raw,
        "structure aspis_statement.pool_v1.f5w24_types.PairInputNoteWitness24",
    )
    (d_cli / "Types.lean").write_text(
        "module\n"
        "public import Aeneas\n"
        "public import AspisV2Client.Types\n"
        "@[expose] public section\n"
        "open Aeneas Aeneas.Std Result ControlFlow Error\n"
        "set_option linter.dupNamespace false\n"
        "set_option linter.hashCommand false\n"
        "set_option linter.unusedVariables false\n"
        "set_option linter.style.whitespace false\n"
        "set_option linter.style.setOption false\n"
        "set_option linter.style.longLine false\n"
        "set_option linter.internalConstructors false\n"
        "set_option maxHeartbeats 1000000\n"
        "set_option maxRecDepth 4096\n"
        "namespace AspisV2ClientPin8\n"
        "open AspisV2Client\n\n"
        + witness_block
        + "\nend AspisV2ClientPin8\n"
    )
    (d_cli / "FunsExternal.lean").write_text(
        "module\n"
        "public import Aeneas\n"
        "public import AspisV2ClientPin8.Types\n"
        "public import AspisV2Client.FunsExternal\n"
        "@[expose] public section\n"
        "open Aeneas Aeneas.Std Result ControlFlow Error\n"
        "set_option linter.dupNamespace false\n"
        "namespace AspisV2ClientPin8\n"
        "abbrev core.array.iter.IntoIter := @AspisV2Client.core.array.iter.IntoIter\n"
        "abbrev Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter := @AspisV2Client.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter\n"
        "abbrev core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next := @AspisV2Client.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next\n"
        "abbrev core.option.Option.and_then := @AspisV2Client.core.option.Option.and_then\n"
        "protected abbrev Array.Insts.ZeroizeZeroize.zeroize := @AspisV2Client.Array.Insts.ZeroizeZeroize.zeroize\n"
        "protected abbrev zeroize.Zeroize.Blanket.zeroize := @AspisV2Client.zeroize.Zeroize.Blanket.zeroize\n"
        "protected abbrev zeroize.Zeroizing.new := @AspisV2Client.zeroize.Zeroizing.new\n"
        "protected abbrev zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize := @AspisV2Client.zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize\n"
        "protected abbrev zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref := @AspisV2Client.zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref\n"
        "protected abbrev zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref := @AspisV2Client.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref\n"
        "protected noncomputable abbrev core.sync.atomic.compiler_fence := @AspisV2Client.core.sync.atomic.compiler_fence\n"
        "protected noncomputable abbrev alloc.collections.btree.set.BTreeSet.insert := @AspisV2Client.alloc.collections.btree.set.BTreeSet.insert\n"
        "end AspisV2ClientPin8\n"
    )
    (d_cli / "Funs.lean").write_text(
        stage_funs_ns(cli_funs_raw, "AspisV2Client", "AspisV2ClientPin8", "AspisV2ClientPin8.Types", "AspisV2ClientPin8.FunsExternal")
    )
    staged.append(("pin9_emit", "AspisV2ClientPin8.Types", d_cli / "Types.lean", "emit-pin9", "emit-pin9:AspisV2ClientPin8/Types.lean"))
    staged.append(("pin9_emit", "AspisV2ClientPin8.FunsExternal", d_cli / "FunsExternal.lean", "emit-pin9", "emit-pin9:AspisV2ClientPin8/FunsExternal.lean"))
    staged.append(("pin9_emit", "AspisV2ClientPin8.Funs", d_cli / "Funs.lean", "emit-pin9", "emit-pin9:AspisV2ClientPin8/Funs.lean"))

    return staged


def collect_needed_b3(b3model_src: Path, b3rank_src: Path, nk_paths: list[Path]) -> list[tuple[str, str, Path, str, str]]:
    """Verify b3model/b3rank hashes against committed checks.tsv and take exact closure needed by nk*."""
    b3m_hashes = {r["module"]: r["sha256"] for r in rows(V2_DIR / "b3model/checks.tsv")}
    b3r_hashes = {r["module"]: r["sha256"] for r in rows(V2_DIR / "b3rank/checks.tsv")}

    avail: dict[str, tuple[str, Path, str, str]] = {}
    for mod, h in b3m_hashes.items():
        p = b3model_src / (rel(mod) + ".lean")
        avail[mod] = ("b3model", p, h, f"gen:docs/v2-128/b3model/stage.py:{rel(mod)}.lean")
    for mod, h in b3r_hashes.items():
        p = b3rank_src / (rel(mod) + ".lean")
        avail[mod] = ("b3rank", p, h, f"gen:docs/v2-128/b3rank/stage.py:{rel(mod)}.lean")

    seeds: list[str] = []
    for p in nk_paths:
        for imp in parse_imports(p.read_text()):
            if imp in avail and imp not in seeds:
                seeds.append(imp)

    visited: set[str] = set()
    stack = list(seeds)
    out: list[tuple[str, str, Path, str, str]] = []
    while stack:
        mod = stack.pop()
        if mod in visited:
            continue
        visited.add(mod)
        pkg, p, h, label = avail[mod]
        checked(p, h)
        out.append((pkg, mod, p, pkg, label))
        for imp in parse_imports(p.read_text()):
            if imp in avail and imp not in visited:
                stack.append(imp)

    out.sort(key=lambda x: (x[0], x[1]))
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description="Clean-room V2-PIN-9 full Lean replay.")
    ap.add_argument("main", type=Path, help="Staged PIN-6 main sources root (verified against release1/results-pin6/runs-release1.tsv)")
    ap.add_argument("browser", type=Path, help="closeout/stage.py output src (verified against closeout/SELECTION.tsv)")
    ap.add_argument("joint", type=Path, help="pin21/joint.py output src (applied via pin21/cone.py)")
    ap.add_argument("b3model", type=Path, help="b3model staged src root (verified against b3model/checks.tsv)")
    ap.add_argument("b3rank", type=Path, help="b3rank staged src root (verified against b3rank/checks.tsv)")
    ap.add_argument("pin9_emit", type=Path, help="Raw V2-PIN-9 emission dir (verified against pin9/pin9-raw-lean.sha256)")
    ap.add_argument("out", type=Path, help="Fresh output scratch directory")
    ap.add_argument("--workers", type=int, choices=(1, 2, 3), default=3)
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("--check", action="store_true", help="Stage and validate DAG/hashes without compiling")
    ap.add_argument("--manifest-out", type=Path, default=None, help="Write repo-relative SELECTION-PIN9.tsv to this path")
    ap.add_argument("--no-complete9", action="store_true", help="Exclude complete9 modules")
    args = ap.parse_args()

    out = args.out.resolve()
    start = time.monotonic()

    entries: list[tuple[str, str, Path, str, str]] = []

    orig = rows(V2_DIR / "release1/results-pin6/runs-release1.tsv")
    assert len(orig) == 2788
    overlay = out / "overlay"
    if not args.resume:
        out.mkdir(parents=True, exist_ok=False)
        with (out / "overlay.sha256").open("w") as fh:
            subprocess.run(
                [sys.executable, "-B", str(V2_DIR / "pin21/cone.py"),
                 str(args.main / "run/main_cone10/src"), str(args.joint), str(overlay)],
                stdout=fh,
                check=True,
            )
    assert (out / "overlay.sha256").read_bytes() == (V2_DIR / "pin21/cone-output.sha256").read_bytes()
    for line in (V2_DIR / "pin21/cone-output.sha256").read_text().splitlines():
        digest, path_str = line.split()
        checked(overlay / path_str, digest)

    for row in orig:
        p, m = row["package"], row["module"].replace("/", ".")
        path_str = rel(m) + ".lean"
        f = checked(args.main / p / "src" / path_str, row["source_sha256"])
        rule = "pin7-base" if p == "pin5_base" else "pin7-joint"
        label = f"pin7:{p}/{path_str}"
        if p == "pin5_base" and m in {"AspisV2.Types", "AspisV2.Funs"}:
            f = overlay / path_str
            rule = "pin7-overlay"
            label = f"pin21-overlay:{path_str}"
        if p in {"run/ext10", "run/main_cone10"} and (overlay / path_str).is_file():
            f = overlay / path_str
            rule = "pin7-overlay"
            label = f"pin21-overlay:{path_str}"
        if p == "run/main_cone10" and m == "compose6.RegistryAuth":
            text = f.read_text()
            old = "    try_branch_ok, br7, dr7, pRegistryProved, br8, dr8, pEntryProved, Aeneas.Std.uncurry,"
            assert text.count(old) == 1
            f = out / "RegistryAuth.lean"
            f.write_text(text.replace(old, "    core.result.Result.map_err, " + old.lstrip()))
            rule = "pin7-overlay"
            label = "pin7close-patch:compose6/RegistryAuth.lean"
        entries.append((p, m, f, rule, label))

    for r in rows(V2_DIR / "closeout/SELECTION.tsv"):
        m = r["module"]
        path_str = rel(m) + ".lean"
        f = checked(args.browser / path_str, r["source_sha256"])
        entries.append(("closeout", m, f, "pin7-closeout", f"closeout:{path_str}"))

    for group in ("jointwit", "closeout7"):
        for f in sorted((overlay / group).glob("*.lean")):
            stem = f.stem
            mod = "WalletSeeds7" if stem == "Seeds7" else stem
            src = f
            label = f"docs/v2-128/{group}/{f.name}"
            if group == "closeout7" and stem == "Compare7":
                text = f.read_text()
                assert text.count("import Seeds7\n") == 1
                src = out / "Compare7.lean"
                src.write_text(text.replace("import Seeds7\n", "import WalletSeeds7\n"))
                label = "pin7close-patch:closeout7/Compare7.lean"
            elif group == "closeout7" and stem == "Seeds7":
                label = "docs/v2-128/closeout7/Seeds7.lean"
            entries.append((group, mod, src, f"pin7-{group}", label))

    entries.append(("pin21", "Vault7", overlay / "Vault7.lean", "pin7-overlay", "pin21-overlay:Vault7.lean"))
    assert len(entries) == 2829, f"Expected 2829 PIN-7 entries, got {len(entries)}"

    for name in ("Security", "Proved"):
        p = V2_DIR / "lean436/Cost3" / f"{name}.lean"
        entries.append(("pin5_base", f"Cost3.{name}", p, "repo-cost3", str(p.relative_to(REPO_ROOT))))

    nk_repo_entries: list[tuple[str, str, Path, str, str]] = []
    for name in ("Types", "FunsExternal", "Funs"):
        p = V2_DIR / "nkrefine/AspisTree16" / f"{name}.lean"
        nk_repo_entries.append(("AspisTree16", f"AspisTree16.{name}", p, "repo-tree16", str(p.relative_to(REPO_ROOT))))

    for p in sorted((V2_DIR / "nkmodel").rglob("*.lean")):
        mod = ".".join(p.relative_to(V2_DIR).with_suffix("").parts)
        nk_repo_entries.append(("nkmodel", mod, p, "repo-nkmodel", str(p.relative_to(REPO_ROOT))))

    for lane in ("mask", "arith", "join"):
        for p in sorted((V2_DIR / "nkwallet" / lane).glob("*.lean")):
            mod = ".".join(p.relative_to(V2_DIR).with_suffix("").parts)
            nk_repo_entries.append((f"nkwallet/{lane}", mod, p, f"repo-nkwallet-{lane}", str(p.relative_to(REPO_ROOT))))

    for p in sorted((V2_DIR / "nkrefine").glob("*.lean")):
        mod = ".".join(p.relative_to(V2_DIR).with_suffix("").parts)
        nk_repo_entries.append(("nkrefine", mod, p, "repo-nkrefine", str(p.relative_to(REPO_ROOT))))

    if not args.no_complete9:
        for p in sorted((V2_DIR / "complete9").glob("*.lean")):
            mod = ".".join(p.relative_to(V2_DIR).with_suffix("").parts)
            nk_repo_entries.append(("complete9", mod, p, "repo-complete9", str(p.relative_to(REPO_ROOT))))

    b3_entries = collect_needed_b3(args.b3model, args.b3rank, [e[2] for e in nk_repo_entries])
    entries.extend(b3_entries)

    pin9_entries = stage_pin9_emissions(args.pin9_emit, out / "pin9_emit")
    entries.extend(pin9_entries)
    entries.extend(nk_repo_entries)

    sources: dict[tuple[bool, str], Path] = {}
    packages: dict[tuple[bool, str], str] = {}
    rules: dict[tuple[bool, str], str] = {}
    labels: dict[tuple[bool, str], str] = {}
    for p, m, src, rule, label in entries:
        node = (p == "pin5_base", m)
        assert node not in sources, f"Duplicate module node: {node} ({packages[node]} vs {p})"
        sources[node] = src
        packages[node] = p
        rules[node] = rule
        labels[node] = label

    deps: dict[tuple[bool, str], set[tuple[bool, str]]] = {}
    for (base, m), src in sources.items():
        imps = parse_imports(src.read_text())
        node_deps: set[tuple[bool, str]] = set()
        for imp in imps:
            if imp.split(".", 1)[0] in EXTERNAL_ROOTS:
                continue
            if imp.startswith(("BCHLink.", "ArkLib.", "BCH.")):
                continue
            if (base, imp) in sources:
                node_deps.add((base, imp))
            elif (True, imp) in sources:
                node_deps.add((True, imp))
            else:
                raise SystemExit(f"Unresolved import {imp} in {packages[(base, m)]}:{m} ({src})")
        deps[(base, m)] = node_deps

    order = list(TopologicalSorter(deps).static_order())
    assert len(order) == len(sources)
    print(f"DAG validated: {len(order)} modules (2829 PIN-7 + {len(order) - 2829} PIN-9/b3/Cost3)", flush=True)

    def package_root(n: tuple[bool, str]) -> Path:
        base, m = n
        if base:
            return out / "pin5_base"
        if "." in m:
            return out / "namespaces" / m.split(".", 1)[0]
        return out / packages[n]

    roots = sorted({package_root(n) for n in order})
    for root in roots:
        for d in (root, root / "lib", root / "logs", root / "src"):
            assert not d.is_symlink()
            d.mkdir(parents=True, exist_ok=True)
        (root / "lakefile.toml").write_text('name = "closure"\n')
        if not args.resume and root.name in ("fwd8", "iff", "main_cone10", "b3replay", "pin5_base"):
            dst_fx = root / "b3replay/chain-fixtures"
            if not dst_fx.exists():
                shutil.copytree(V2_DIR / "b3replay/chain-fixtures", dst_fx)

    digests: dict[tuple[bool, str], str] = {}
    done: set[tuple[bool, str]] = set()
    manifest_rows: list[list[str]] = []

    with (out / "selection.tsv").open("w") as table:
        for idx, n in enumerate(order, start=1):
            p, m = packages[n], n[1]
            root = package_root(n)
            path_str = rel(m)
            src = root / "src" / (path_str + ".lean")
            src.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(sources[n], src)
            for binfile in sources[n].parent.glob("*.bin"):
                shutil.copyfile(binfile, src.parent / binfile.name)
            digest = sha_file(src)
            digests[n] = digest
            print(p, m, digest, root.relative_to(out), sep="\t", file=table)
            manifest_rows.append([
                str(idx), p, m, rules[n], labels[n], digest, str(len(deps[n])),
            ])
            receipt = root / "logs" / (path_str + ".time")
            obj = root / "lib" / (path_str + ".olean")
            for f in (receipt, obj):
                assert not f.is_symlink() and not f.parent.is_symlink()
                f.parent.mkdir(exist_ok=True, parents=True)
            if args.resume and receipt.exists() and obj.exists() and deps[n] <= done:
                cols = receipt.read_text().strip().split("\t")
                if len(cols) == 6 and cols[:2] == [m, "0"] and cols[-1] == digest:
                    done.add(n)

    if args.manifest_out is not None:
        args.manifest_out.parent.mkdir(parents=True, exist_ok=True)
        with args.manifest_out.open("w") as mf:
            print("order\tpackage\tmodule\trule\tsource_path\tsha256\tdeps_count", file=mf)
            for r in manifest_rows:
                print("\t".join(r), file=mf)
        print(f"Wrote manifest: {args.manifest_out} ({len(manifest_rows)} modules)", flush=True)

    if args.check:
        return 0

    aeneas = Path(os.environ["AENEAS_LEAN"])
    bchlink = Path(os.environ["BCHLINK_LIB"])
    tail = [
        bchlink,
        aeneas / ".lake/build/lib/lean",
        *sorted(aeneas.glob(".lake/packages/*/.lake/build/lib/lean")),
    ]
    base_lib = out / "pin5_base/lib"
    imports = [r / "lib" for r in roots if r / "lib" != base_lib]
    scope = [
        "systemd-run", "--user", "--scope", "-q",
        "-p", "MemoryHigh=6G", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0",
    ]

    def compile_one(n: tuple[bool, str]) -> bool:
        base, m = n
        root = package_root(n)
        path_str = rel(m)
        lp = ([] if base else imports) + [base_lib] + tail
        log = root / "logs" / (path_str + ".log")
        with log.open("wb") as fh:
            result = subprocess.run(
                scope + [
                    "/usr/bin/time", "-o", "logs/" + path_str + ".time",
                    "-f", m + "\t%x\t%e\t%M\t%W\t" + digests[n],
                    "env", "LEAN_PATH=" + ":".join(map(str, lp)),
                    "lake", "env", "lean", "-j1", "-M7000",
                    "-DElab.async=false", "-R", "src",
                    "-o", "lib/" + path_str + ".olean",
                    "src/" + path_str + ".lean",
                ],
                cwd=root,
                stdout=fh,
                stderr=subprocess.STDOUT,
            )
        text = log.read_text(errors="replace")
        if result.returncode or re.search(
            r"sorryAx|uses 'sorry'|: error:|Lean\.ofReduceBool|Lean\.trustCompiler", text
        ):
            print("FAIL", packages[n], m, result.returncode, text[:2000], flush=True)
            return False
        return True

    selected = set(order)
    pending = selected - done
    running: dict[object, tuple[bool, str]] = {}
    failed: set[tuple[bool, str]] = set()
    priority: dict[tuple[bool, str], int] = {}
    for n in reversed(order):
        priority[n] = max(
            priority.get(n, 0),
            int(n[1] in ("funds11.OrderedHistory", "nkrefine.Single8Code", "complete9.Complete9")) * 10000,
        )
        for d in deps[n]:
            priority[d] = max(priority.get(d, 0), priority[n] + 1)

    with ThreadPoolExecutor(args.workers) as pool:
        while pending or running:
            ready = sorted((n for n in pending if deps[n] <= done), key=lambda n: (-priority[n], n))
            for n in ready[: args.workers - len(running)]:
                pending.remove(n)
                running[pool.submit(compile_one, n)] = n
            if not running:
                break
            completed, _ = wait(running, timeout=600, return_when=FIRST_COMPLETED)
            if not completed:
                sys.exit("Review required after ten minutes without a completed file")
            for fut in completed:
                n = running.pop(fut)
                if fut.result():
                    done.add(n)
                    print(len(done), round(time.monotonic() - start, 2), packages[n], n[1], flush=True)
                else:
                    failed.add(n)

    print("completed", len(done), "failed", sorted(failed), "blocked", len(pending), flush=True)
    return int(done != selected)


if __name__ == "__main__":
    raise SystemExit(main())
