#!/usr/bin/env python3
"""Stage a clean pin3 Lean replay into ONE new empty directory from SELECTION.tsv.

Verifies every staged source file against its SHA-256 in SELECTION.tsv, verifies
all 14 pin3 emitted/shared modules byte-for-byte against OFFLOADS/pin-20261202-v2/packages,
writes .format = pin3, checks import closure and acyclicity, and emits plan.json.

Refuses to stage into an existing non-empty directory or through a symlink.
Refuses to stage a PROVISIONAL selection unless --allow-provisional is explicitly passed.
"""
import argparse
import collections
import csv
import hashlib
import heapq
import json
import os
import pathlib
import re
import subprocess
import sys

LIB_ROOTS = {
    "Aeneas", "AeneasMeta", "Lake", "Mathlib", "Batteries", "Aesop", "Qq",
    "Lean", "Std", "Init", "ProofWidgets", "Plausible", "ImportGraph",
    "LeanSearchClient", "Cli",
}
IMPORT_RE = re.compile(
    r"^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.']+)",
    re.M,
)
EXTRA_FLAGS = {
    "AspisFormal.CircleFibreRoots": ["-DmaxRecDepth=20000"],
    "R0P.CircleSampler": ["-DmaxHeartbeats=1000000"],
}
PIN_PACKAGE_MAP = {
    "verifier": "verifier",
    "pool": "pool",
    "client": "client-default",
}


def strip_comments(text: str) -> str:
    out = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        pair = text[i : i + 2]
        if depth > 0:
            if pair == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif pair == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        else:
            if pair == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif pair == "--":
                j = text.find("\n", i)
                if j < 0:
                    j = n
                out.append(" " * (j - i))
                i = j
            else:
                out.append(text[i])
                i += 1
    return "".join(out)


def sha256_hex(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def git_cat_batch(repo: str, specs: list[str]) -> dict[str, bytes]:
    if not specs:
        return {}
    uniq = list(dict.fromkeys(specs))
    inp = "".join(f"{s}\n" for s in uniq).encode("utf-8")
    out = subprocess.run(
        ["git", "-C", repo, "cat-file", "--batch"],
        input=inp,
        capture_output=True,
        check=True,
    ).stdout
    res = {}
    i = 0
    for spec in uniq:
        j = out.index(b"\n", i)
        head = out[i:j].split()
        if head[-1] == b"missing":
            raise FileNotFoundError(f"Missing git object: {spec}")
        size = int(head[2])
        res[spec] = out[j + 1 : j + 1 + size]
        i = j + 2 + size
    return res


def load_pin_package_hashes(pkg_dir: pathlib.Path) -> dict[str, str]:
    expected = {}
    for pkg in PIN_PACKAGE_MAP.values():
        sums_file = pkg_dir / pkg / "SHA256SUMS"
        if not sums_file.is_file():
            raise FileNotFoundError(f"Missing pin package SHA256SUMS: {sums_file}")
        for line in sums_file.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if not line:
                continue
            h, rel = line.split()
            mod = rel[len("src/") : -len(".lean")].replace("/", ".")
            fpath = pkg_dir / pkg / rel
            if not fpath.is_file():
                raise FileNotFoundError(f"Missing pin package source: {fpath}")
            actual = sha256_hex(fpath.read_bytes())
            if actual != h:
                raise ValueError(f"Corrupt pin package file {fpath}: {actual} != {h}")
            if mod in expected and expected[mod] != actual:
                raise ValueError(f"Pin package mismatch on {mod}: {expected[mod]} vs {actual}")
            expected[mod] = actual
    return expected


def main() -> int:
    ap = argparse.ArgumentParser(description="Stage clean pin3 replay directory from SELECTION.tsv.")
    ap.add_argument("--selection", required=True, help="Path to SELECTION.tsv")
    ap.add_argument("--repo", required=True, help="Path to git repository containing all referenced commits")
    ap.add_argument("--out-dir", required=True, help="New empty output directory for the clean replay")
    ap.add_argument(
        "--pin-packages-dir",
        default=None,
        help="Path to OFFLOADS/pin-20261202-v2/packages (verifies emitted modules byte-for-byte if given)",
    )
    ap.add_argument(
        "--allow-provisional",
        action="store_true",
        help="Allow staging a PROVISIONAL selection (for dry-run testing only).",
    )
    args = ap.parse_args()

    sel_path = pathlib.Path(args.selection)
    raw_lines = sel_path.read_text(encoding="utf-8").splitlines()
    is_provisional = any("PROVISIONAL" in l for l in raw_lines[:3])
    if is_provisional and not args.allow_provisional:
        print("ERROR: Refusing to stage a PROVISIONAL selection without --allow-provisional.", file=sys.stderr)
        return 2

    out_dir = pathlib.Path(args.out_dir)
    if out_dir.is_symlink():
        print(f"ERROR: out-dir must not be a symlink: {out_dir}", file=sys.stderr)
        return 2
    if out_dir.exists() and any(out_dir.iterdir()):
        print(f"ERROR: out-dir already exists and is non-empty: {out_dir}", file=sys.stderr)
        return 2

    data_lines = [l for l in raw_lines if not l.startswith("#")]
    rows = list(csv.DictReader(data_lines, delimiter="\t"))
    if not rows:
        print("ERROR: Empty selection table.", file=sys.stderr)
        return 2

    specs = [f"{r['commit']}:{r['path']}" for r in rows]
    blobs = git_cat_batch(args.repo, specs)

    pin_hashes = None
    if args.pin_packages_dir:
        pin_hashes = load_pin_package_hashes(pathlib.Path(args.pin_packages_dir))

    out_dir.mkdir(parents=True, exist_ok=True)
    src_dir = out_dir / "src"
    obj_dir = out_dir / "objects"
    src_dir.mkdir(exist_ok=True)
    obj_dir.mkdir(exist_ok=True)
    (out_dir / ".format").write_text("pin3\n", encoding="utf-8")

    selected_set = {r["module"] for r in rows}
    modules_plan = {}
    staged_sha_lines = []
    unresolved = []

    for r in rows:
        mod = r["module"]
        blob = blobs[f"{r['commit']}:{r['path']}"]
        actual = sha256_hex(blob)
        if actual != r["sha256"]:
            raise ValueError(f"SHA-256 mismatch for {mod}: actual {actual} != selection {r['sha256']}")
        if pin_hashes is not None and mod in pin_hashes and actual != pin_hashes[mod]:
            raise ValueError(f"Pin package mismatch for {mod}: staged {actual} != pin {pin_hashes[mod]}")
        dest = src_dir / (mod.replace(".", "/") + ".lean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(blob)
        staged_sha_lines.append(f"{actual}  src/{mod.replace('.', '/')}.lean")

        clean = strip_comments(blob.decode("utf-8", errors="replace"))
        imps = sorted(set(IMPORT_RE.findall(clean)))
        deps = []
        for d in imps:
            if d in selected_set:
                deps.append(d)
            elif d.split(".")[0] in LIB_ROOTS:
                continue
            else:
                unresolved.append(f"{mod} -> {d}")
        modules_plan[mod] = {
            "lane": r["lane"],
            "branch": r["branch"],
            "commit": r["commit"],
            "path": r["path"],
            "sha256": actual,
            "deps": deps,
            "extra": EXTRA_FLAGS.get(mod, []),
            "rebuild": True,
        }

    if pin_hashes is not None:
        missing_pin = sorted(set(pin_hashes) - selected_set)
        if missing_pin:
            raise ValueError(f"Pin emitted modules missing from selection: {missing_pin}")

    if unresolved:
        raise ValueError(f"Unresolved non-library imports ({len(unresolved)}): {unresolved[:10]}")

    # Cycle check
    indeg = {m: len(v["deps"]) for m, v in modules_plan.items()}
    rev = collections.defaultdict(list)
    for m, v in modules_plan.items():
        for d in v["deps"]:
            rev[d].append(m)
    heap = [m for m, k in indeg.items() if k == 0]
    heapq.heapify(heap)
    ordered = 0
    while heap:
        u = heapq.heappop(heap)
        ordered += 1
        for v in rev[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                heapq.heappush(heap, v)
    if ordered != len(modules_plan):
        raise ValueError(f"Import cycle detected: ordered {ordered} of {len(modules_plan)}")

    plan = {
        "format": "pin3",
        "provisional": is_provisional,
        "selection_file": sel_path.name,
        "selection_sha256": sha256_hex(sel_path.read_bytes()),
        "module_count": len(modules_plan),
        "modules": modules_plan,
    }
    (out_dir / "plan.json").write_text(json.dumps(plan, indent=1) + "\n", encoding="utf-8")
    (out_dir / "STAGED.sha256").write_text("\n".join(sorted(staged_sha_lines)) + "\n", encoding="utf-8")

    print(
        f"STAGED OK: {len(modules_plan)} modules | format=pin3 | provisional={is_provisional} "
        f"| pin_verified={pin_hashes is not None} | out_dir={out_dir}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
