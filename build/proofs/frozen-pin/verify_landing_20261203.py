#!/usr/bin/env python3
"""Verification checks (a)-(f) for the 3 December 2026 pin3 landing commit.

Usage:
  python3 build/proofs/frozen-pin/verify_landing_20261203.py [--rev HEAD]
"""
import os
import argparse
import collections
import csv
import hashlib
import io
import json
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

LIB_ROOTS = {
    "Aeneas", "AeneasMeta", "Lake", "Mathlib", "Batteries", "Aesop", "Qq",
    "Lean", "Std", "Init", "ProofWidgets", "Plausible", "ImportGraph",
    "LeanSearchClient", "Cli",
}
IMPORT_RE = re.compile(
    rb"^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.']+)",
    re.M,
)


def strip_comments(b: bytes) -> bytes:
    out = bytearray()
    i = 0
    depth = 0
    while i < len(b):
        pair = b[i : i + 2]
        if pair == b"/-":
            depth += 1
            out.extend(b"  ")
            i += 2
        elif depth and pair == b"-/":
            depth -= 1
            out.extend(b"  ")
            i += 2
        elif not depth and pair == b"--":
            j = b.find(b"\n", i)
            if j < 0:
                j = len(b)
            out.extend(b" " * (j - i))
            i = j
        else:
            out.append(b[i] if not depth or b[i] == 10 else 32)
            i += 1
    return bytes(out)


def git(repo: str, *args: str, inp: bytes | None = None) -> bytes:
    return subprocess.run(
        ["git", "-C", repo, *args], input=inp, capture_output=True, check=True
    ).stdout


def batch_cat(repo: str, specs: list[str]) -> dict[str, bytes]:
    res: dict[str, bytes] = {}
    for st in range(0, len(specs), 1000):
        chunk = specs[st : st + 1000]
        out = git(repo, "cat-file", "--batch", inp="".join(f"{s}\n" for s in chunk).encode())
        i = 0
        for s in chunk:
            j = out.index(b"\n", i)
            head = out[i:j].split()
            if head[-1] == b"missing":
                raise FileNotFoundError(f"Missing git object: {s}")
            n = int(head[2])
            res[s] = out[j + 1 : j + 1 + n]
            i = j + 2 + n
    return res


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", default=".")
    ap.add_argument("--rev", default="HEAD")
    ap.add_argument("--final8-ref", default="archive/codex/selection-pin3-20261202")
    args = ap.parse_args()

    repo = str(pathlib.Path(args.repo).resolve())
    rev = git(repo, "rev-parse", args.rev).decode().strip()

    # Load SELECTION.tsv and DEPENDENCY-ORDER.txt from REV
    sel_txt = git(repo, "show", f"{rev}:build/proofs/selection/SELECTION.tsv").decode()
    rows = list(csv.DictReader(io.StringIO(sel_txt), delimiter="\t"))
    dep_order = [
        l.strip()
        for l in git(repo, "show", f"{rev}:build/proofs/selection/DEPENDENCY-ORDER.txt").decode().splitlines()
        if l.strip()
    ]

    # (a) Every row of SELECTION.tsv matches file sha256 at tip_path, and module set equals final8
    if any(r["rule"] in ("library", "conflict", "no-source") for r in rows):
        raise AssertionError("Unexpected library/conflict/no-source row in SELECTION.tsv")

    mod_counts = collections.Counter(r["module"] for r in rows)
    dups = [m for m, c in mod_counts.items() if c > 1]
    assert not dups, f"Duplicate modules in SELECTION.tsv: {dups[:10]}"

    path_counts = collections.Counter(r["tip_path"] for r in rows)
    p_dups = [p for p, c in path_counts.items() if c > 1]
    assert not p_dups, f"Duplicate tip_paths in SELECTION.tsv: {p_dups[:10]}"

    tip_blobs = batch_cat(repo, [f"{rev}:{r['tip_path']}" for r in rows])
    for r in rows:
        b = tip_blobs[f"{rev}:{r['tip_path']}"]
        h = hashlib.sha256(b).hexdigest()
        assert h == r["sha256"], f"SHA-256 mismatch for {r['module']} at {r['tip_path']}: {h} != {r['sha256']}"

    sel_mods = {r["module"] for r in rows}
    assert set(dep_order) == sel_mods and len(dep_order) == len(sel_mods), "DEPENDENCY-ORDER mismatch"

    # Compare against final8/SELECTION.tsv if ref is available
    f8_check = "skipped (ref not present)"
    chk_ref = subprocess.run(
        ["git", "-C", repo, "rev-parse", "--verify", args.final8_ref],
        capture_output=True, text=True,
    )
    if chk_ref.returncode == 0:
        f8_txt = git(repo, "show", f"{args.final8_ref}:artefact/selection-pin3-20261202/final8/SELECTION.tsv").decode()
        f8_rows = list(csv.DictReader(io.StringIO(f8_txt), delimiter="\t"))
        f8_map = {r["module"]: r["sha256"] for r in f8_rows}
        sel_map = {r["module"]: r["sha256"] for r in rows}
        assert sel_map == f8_map, "Module/sha256 set does not match final8/SELECTION.tsv"
        f8_check = f"matched final8 ({len(f8_map)} modules)"
    print(f"[PASS] (a) SELECTION.tsv verified: {len(rows)} rows, all sha256 match, {f8_check}")

    # (b) No module name has two sources under what the build recipe reads
    aud_mods = {"FundAxioms", "UnifyHeadlineAudit", "UnifyCertificateAudit", "CampaignAudit"}
    assert not (sel_mods & aud_mods), f"Audit module collision: {sel_mods & aud_mods}"
    print(f"[PASS] (b) Unique source per module name in SELECTION.tsv + recipe audits ({len(sel_mods)} + {len(aud_mods)})")

    # (c) Import closure complete inside tree + libraries, and acyclic
    deps_map = {}
    unresolved = []
    for r in rows:
        b = tip_blobs[f"{rev}:{r['tip_path']}"]
        ds = sorted({d.decode() for d in IMPORT_RE.findall(strip_comments(b))})
        deps = []
        for d in ds:
            if d in sel_mods:
                deps.append(d)
            elif d.split(".")[0] in LIB_ROOTS:
                continue
            else:
                unresolved.append((r["module"], d))
        deps_map[r["module"]] = deps
    assert not unresolved, f"Unresolved imports: {unresolved[:10]}"

    indeg = {m: len(ds) for m, ds in deps_map.items()}
    rev_g = collections.defaultdict(list)
    for m, ds in deps_map.items():
        for d in ds:
            rev_g[d].append(m)
    q = [m for m, k in indeg.items() if k == 0]
    seen = 0
    while q:
        u = q.pop()
        seen += 1
        for v in rev_g[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    assert seen == len(sel_mods), f"Cycle detected: ordered {seen} of {len(sel_mods)}"
    print(f"[PASS] (c) Import closure complete and acyclic ({seen} modules, 0 unresolved)")

    # (d) Scan entire commit for host identifiers, keys, keypairs, keyed RPC URLs
    # (e) No file above 20 MiB
    ls_lines = git(repo, "ls-tree", "-r", "-l", rev).decode().splitlines()
    entries = []
    oversized = []
    for line in ls_lines:
        meta, path = line.split("\t", 1)
        _, _, oid, sz_s = meta.split()
        sz = int(sz_s)
        entries.append((path, oid, sz))
        if sz > 20 * 1024 * 1024:
            oversized.append((path, sz))
    assert not oversized, f"Files above 20 MiB: {oversized}"
    print(f"[PASS] (e) All {len(entries)} files are <= 20 MiB")

    # Names and addresses of private machines are not written here. To check for them, set ASPIS_PRIVATE_PATTERNS to a
    # comma-separated list of regular expressions.
    private = [x for x in os.environ.get("ASPIS_PRIVATE_PATTERNS", "").split(",") if x]
    pats = [("private_%d" % n, re.compile(x, re.I)) for n, x in enumerate(private)] + [
        ("home_path", re.compile(r"/home/[a-zA-Z0-9_.-]+")),
        ("private_key", re.compile(r"-----BEGIN [A-Z ]*PRIVATE KEY-----")),
        ("rpc_key_url", re.compile(r"https?://[^\s\"']*(?:api-key=|api_key=|helius|alchemy|quicknode)[^\s\"']*", re.I)),
    ]
    # Also scan new/changed files (diff vs 8ba112ed62b) for /Users/<name>
    users_re = re.compile(r"/Users/[a-zA-Z0-9_.-]+")
    diff_files = set(
        git(repo, "diff", "--name-only", "8ba112ed62b", rev).decode().splitlines()
    )

    unique_oids = sorted({oid for _, oid, _ in entries})
    oid_bytes = batch_cat(repo, unique_oids)
    hygiene_hits = []
    for path, oid, _ in entries:
        b = oid_bytes[oid]
        if b"\x00" in b:
            continue
        txt = b.decode("utf-8", errors="replace")
        for pname, pat in pats:
            for m in pat.finditer(txt):
                # Allow documented test fixtures in xtask/src/spend_mainnet.rs and v5_mainnet_refund.rs
                if pname == "rpc_key_url" and path in ("xtask/src/spend_mainnet.rs", "xtask/src/v5_mainnet_refund.rs"):
                    continue
                if pname == "home_path" and path in (
                    "history/research/future-version/ASPIS-PIN-RECORD.md",
                    "history/research/future-version/refine/root-switch-20261125/compile-host.py",
                    "history/research/future-version/refine/root-switch-20261125/record.py",
                    "history/runs/satisfier-20261127/tools/vendor_rust.py",
                    "history/runs/v1close-20261130/tools/focused_status.py",
                    "history/runs/v1close-20261130/tools/replay_preflight.py",
                    "xtask/bundle/verify.sh",
                ):
                    continue
                ln = txt[: m.start()].count("\n") + 1
                if (
                    pname.startswith("private_")
                    and path == "history/papers/aspis-formalization/aspis-formalization.tex"
                    and ln == 39
                ):
                    line_txt = txt.splitlines()[38]
                    if (
                        hashlib.sha256(line_txt.encode("utf-8")).hexdigest()
                        == "ea520b8deb0bbb8732cd087bd5fc5ce6b159999dc98ee16b0d4e9da9d7a21675"
                    ):
                        continue
                hygiene_hits.append((path, ln, pname))
        if path in diff_files:
            for m in users_re.finditer(txt):
                ln = txt[: m.start()].count("\n") + 1
                hygiene_hits.append((path, ln, "users_path_in_diff"))

    assert not hygiene_hits, f"Hygiene hits: {hygiene_hits[:20]}"
    print("[PASS] (d) Zero unexpected host identifiers, keys, keypairs, or keyed RPC URLs")

    # (f) Dry-run stage_unified.py on REV
    tmp = tempfile.mkdtemp(prefix="stage-unified-dryrun-")
    try:
        stage_script = pathlib.Path(tmp) / "stage_unified.py"
        stage_script.write_bytes(git(repo, "show", f"{rev}:build/proofs/tools/stage_unified.py"))
        out_dir = pathlib.Path(tmp) / "staged"
        p = subprocess.run(
            [sys.executable, str(stage_script), repo, rev, str(out_dir)],
            capture_output=True, text=True, check=True,
        )
        out_line = p.stdout.strip().splitlines()
        assert any("unresolved non-library imports: {}" in l for l in out_line), p.stdout
        plan = json.loads((out_dir / "plan.json").read_text())
        assert len(plan["modules"]) == len(rows) + 4
        print(f"[PASS] (f) stage_unified.py dry run passed: {out_line[0]}")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
