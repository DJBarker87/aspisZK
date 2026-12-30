#!/usr/bin/env python3
"""Produce the V2 workspace in the main layout from the pre-V2 parent and the V2 branch.

    relocate.py --out DIR [--origin REF] [--v2 REF] [--wasm-integrity SRI] [--record]

The output directory is a plain tree (not a git checkout).  Every step is a function of its inputs and of the
files next to this script; nothing in the output is edited by hand.  Steps:

 1. export the tree of REF_ORIGIN (default parent of the first V2 main tree);
 2. remove the V1-only paths of v1-removed.txt (every path must exist);
 3. apply the V2 source payload: the diff between the pinned base commit and REF_V2 over the Rust workspace roots
    (Cargo.toml, Cargo.lock, crates, programs, v2-browser-wallet, v2-wallet-service and the four standalone
    development crates).  `git apply` stops if the parent changed one of those files since the base, so a
    conflicting main-side change cannot be lost silently;
 4. apply the overlays of overlays.tsv to that development-layout tree (PIN-7 and R13);
 5. move the four standalone crates to their main locations (layout.tsv) with the explicit manifest edits below;
 6. export docs/v2-128 of REF_V2 (minus the moved crates) to proofs/v2, edit the replay entry points and replace the
    two git-history reads of the staging scripts by frozen copies of the blobs;
 7. create the alias docs/v2-128 -> ../proofs/v2 (hashed receipts and tables embed the old prefix);
 8. write build/programs/build-v2-programs.sh and build-v2-client.sh;
 9. prune proofs/v2, install the top-level documents and repair relative links (finalize.py);
10. check v1-kept.txt and report; with --record write main-files.sha256 and closure-sources-main.sha256 into the
    development branch (relocate/) so that pin_check_main.sh can verify a later checkout.
"""
from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import finalize
import layout_pin9 as layout

HERE = Path(__file__).resolve().parent                     # docs/v2-128/relocate
REPO = Path(subprocess.check_output(["git", "-C", str(HERE), "rev-parse", "--show-toplevel"], text=True).strip())
BASE = "43efee80665356da7e07ca4cbb9617f7f1f01cbc"
PAYLOAD = ["Cargo.toml", "Cargo.lock", "crates", "programs", "v2-browser-wallet", "v2-wallet-service",
           "docs/v2-128/cli-wallet", "docs/v2-128/hardening", "docs/v2-128/indexer",
           "docs/v2-128/wallet/litesvm-rpc"]
# files the V2 branch must not take over from the base diff (prose and stray snapshot files)
RUST_ROOTS = ["Cargo.toml", "Cargo.lock", "crates", "programs", "v2-browser-wallet", "v2-wallet-service",
              "cli-wallet", "tools/litesvm-rpc", "indexer", "demo-solflare-browser/vendor"]
# Retain the comment change in the parent and check the master codec
# against the separate PIN-7 digest after relocation.
FROZEN_READS = [
    ("e164f3ded25", "d1sound",
     "        body['unlink.' + name] = subprocess.check_output(\n"
     "            ['git', 'show', f'e164f3ded25:docs/v2-128/unlink/{name}.lean'],\n"
     "            cwd=HERE, text=True)\n",
     "        body['unlink.' + name] = (HERE / 'frozen' / 'unlink-{rev}' / f'{{name}}.lean').read_text()\n"),
    ("ab5bbb9d3931007b302336420796ee2e02005717", "d1route",
     "    src = check_output(['git', 'show', f'{REV}:docs/v2-128/unlink/{name}.lean'],\n"
     "                       cwd=HERE, text=True)\n",
     "    src = (HERE / 'frozen' / 'unlink-{rev}' / f'{{name}}.lean').read_text()\n"),
]
CLOSURE_ALLOWED_DIFF = {
    "crates/aspis-core/src/field/quintic.rs",
    "crates/aspis-r1-cost-probe/examples/arity_fixture.rs",
    "crates/aspis-r1-cost-probe/examples/bincu_fixture.rs",
    "crates/aspis-r1-cost-probe/examples/f5h_diff.rs",
    "crates/aspis-r1-cost-probe/examples/f5h_fixture.rs",
    "crates/aspis-r1-cost-probe/examples/f5w24_diff.rs",
    "crates/aspis-r1-cost-probe/examples/f5w24_fixture.rs",
    "crates/aspis-r1-cost-probe/examples/ram_prover_bench.rs",
    "crates/aspis-r1-cost-probe/examples/ram_prover_profile.rs",
    "crates/aspis-r1-cost-probe/examples/speed_bench.rs",
    "crates/aspis-r1-cost-probe/examples/v2_record_fixture.rs",
    "crates/aspis-r1-cost-probe/examples/v2_zkfix_tests.rs",
    "crates/aspis-r1-cost-probe/src/f5w24_format.rs",
    "crates/aspis-r1-cost-probe/src/f5w24_prover.rs",
    "crates/aspis-r1-cost-probe/src/f5w24_rank.rs",
    "crates/aspis-r1-cost-probe/src/f5w24_weights.rs",
    "crates/aspis-r1-cost-probe/tests/aspis_one_tx_statement_binding.rs",
    "crates/aspis-statement/src/pool_v1/f5w24_copy.rs",
    "crates/aspis-statement/src/pool_v1/f5w24_terminal.rs",
    "crates/aspis-statement/src/pool_v1/f5w24_trace.rs",
    "crates/aspis-statement/src/pool_v1/f5w24_types.rs",
    "crates/aspis-statement/src/pool_v1/pair_forest_accounts.rs",
    "crates/aspis-statement/src/poseidon24.rs",
}
# Markdown files inside the four closure crates may differ too: step 9 repairs their broken relative links, and Charon reads no Markdown
CLOSURE_ALLOWED_SUFFIX = ".md"


def git(*args: str, cwd: Path = REPO, text: bool = True, inp: bytes | None = None) -> str | bytes:
    r = subprocess.run(["git", *args], cwd=cwd, check=True, capture_output=True, input=inp)
    return r.stdout.decode() if text else r.stdout


def export_tree(rev: str, dest: Path, paths: list[str] | None = None, exclude: list[str] | None = None) -> None:
    dest.mkdir(parents=True, exist_ok=True)
    arch = subprocess.Popen(["git", "archive", "--format=tar", rev, *(paths or [])], cwd=REPO, stdout=subprocess.PIPE)
    cmd = ["tar", "-x", "-f", "-", "-C", str(dest)]
    for e in exclude or []:
        cmd += ["--exclude", e]
    subprocess.run(cmd, stdin=arch.stdout, check=True)
    if arch.wait() != 0:
        raise SystemExit(f"git archive {rev} failed")


def rows(path: Path) -> list[list[str]]:
    return [ln.split("\t") for ln in path.read_text().splitlines() if ln.strip() and not ln.startswith("#")]


def sub(root: Path, rel: str, old: str, new: str, count: int = 1) -> None:
    p = root / rel
    s = p.read_text()
    n = s.count(old)
    if n != count:
        raise SystemExit(f"{rel}: expected {count} occurrence(s) of {old[:80]!r}, found {n}")
    p.write_text(s.replace(old, new))


def sha(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def tree_files(root: Path, sub_path: str) -> list[Path]:
    p = root / sub_path
    if p.is_file():
        return [p]
    return sorted(q for q in p.rglob("*") if q.is_file() and not q.is_symlink() and "/target/" not in q.as_posix())


INCLUDE_RE = re.compile(r'(?:#\[path\s*=\s*"([^"]+)"\]|include!\(\s*"([^"]+)"\s*\)|include_str!\(\s*"([^"]+)"\s*\)|include_bytes!\(\s*"([^"]+)"\s*\))')
# references that do not resolve against the file's directory in the development tree either (inline-module paths)
INCLUDE_BASELINE_MISSING = {("crates/aspis-builder-reference/records.rs", n) for n in
                            ("glue_leaves.rs", "empty_roots.rs", "glue_tree.rs", "glue_append.rs")}


def include_lint(out: Path) -> list[tuple[str, str]]:
    """`#[path]`, include!, include_str! and include_bytes! targets of the kept Rust sources must exist."""
    missing = []
    for sub_path in ("crates", "programs", "xtask", "v2-browser-wallet", "v2-wallet-service", "cli-wallet", "indexer",
                     "tools", "history/probes"):
        for p in sorted((out / sub_path).rglob("*.rs")):
            if "/target/" in p.as_posix():
                continue
            for m in INCLUDE_RE.finditer(p.read_text(errors="ignore")):
                rel = next(g for g in m.groups() if g)
                if not (p.parent / rel).resolve().exists() and not (p.parent / p.stem / rel).resolve().exists():
                    missing.append((p.relative_to(out).as_posix(), rel))
    return missing


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--origin", default=layout.ORIGIN_PRE_V2)
    ap.add_argument("--v2", default="HEAD")
    ap.add_argument("--wasm-integrity", default=None)
    ap.add_argument("--record", action="store_true", help="write the manifests into relocate/ of the working tree")
    a = ap.parse_args()
    out = Path(a.out).resolve()
    if out.exists() and any(out.iterdir()):
        raise SystemExit(f"{out} is not empty")
    origin = git("rev-parse", a.origin).strip()
    v2 = git("rev-parse", a.v2).strip()
    git("merge-base", "--is-ancestor", BASE, origin)
    git("merge-base", "--is-ancestor", BASE, v2)
    sri = a.wasm_integrity or (HERE / "wasm-integrity.txt").read_text().strip()
    print(f"origin {origin}\nv2     {v2}\nbase   {BASE}\nwasm   {sri}")

    # 1-2. origin tree minus V1-only paths
    export_tree(origin, out)
    for (p,) in rows(HERE / "v1-removed.txt"):
        t = out / p
        if not t.exists():
            raise SystemExit(f"v1-removed.txt: {p} is not in the origin tree")
        shutil.rmtree(t) if t.is_dir() else t.unlink()
    print("step 2: V1-only paths removed")

    # 3. V2 payload as a diff against the base commit
    patch = git("diff", "--binary", "--full-index", "--no-renames", "--no-ext-diff", BASE, v2, "--", *PAYLOAD, text=False)
    r = subprocess.run(["git", "apply", "--whitespace=nowarn", "-p1", "-"], cwd=out, input=patch, capture_output=True,
                       env=dict(os.environ, GIT_CEILING_DIRECTORIES=str(out.parent)))
    if r.returncode != 0:
        sys.stderr.write(r.stderr.decode())
        raise SystemExit("step 3: the V2 payload does not apply to the origin tree")
    print(f"step 3: V2 payload applied ({len(patch)} bytes of patch)")

    # 4. overlays on the development layout
    with tempfile.TemporaryDirectory() as tmp:
        for i, (script, args) in enumerate(rows(HERE / "overlays.tsv")):
            # export the overlay directory, pin5 (imported by pin24/overlay.py) and pin24 (imported by pin9/overlay_pin9.py)
            dirs = sorted({str(Path(script).parent), "docs/v2-128/pin5", "docs/v2-128/pin24"})
            export_tree(v2, Path(tmp) / f"overlay{i}", dirs)
            f = Path(tmp) / f"overlay{i}" / script
            argv = [sys.executable, "-B", str(f), *args.format(tree=str(out), sri=sri).split()]
            r = subprocess.run(argv, capture_output=True, text=True)
            if r.returncode != 0:
                sys.stderr.write(r.stdout + r.stderr)
                raise SystemExit(f"step 4: overlay {script} failed")
            print(f"step 4: {script}")

    # 5. moves and manifest edits
    for src, dst in rows(HERE / "layout.tsv"):
        s, d = out / src, out / dst
        if not s.is_dir() or d.exists():
            raise SystemExit(f"layout.tsv: bad move {src} -> {dst}")
        d.parent.mkdir(parents=True, exist_ok=True)
        shutil.move(str(s), str(d))
    sub(out, "cli-wallet/Cargo.toml", '"../../../', '"../', 7)
    sub(out, "indexer/Cargo.toml", '"../../../', '"../', 4)
    sub(out, "crates/aspis-v2-hardening/Cargo.toml", "[workspace]\n\n", "")
    sub(out, "crates/aspis-v2-hardening/Cargo.toml", "\n[profile.release]\nopt-level = 3\noverflow-checks = true\n", "")
    sub(out, "v2-wallet-service/Cargo.toml", 'path = "../docs/v2-128/hardening"', 'path = "../crates/aspis-v2-hardening"')
    # the LiteSVM RPC stand-in has no tracked lock file; the lock used for the R12 builds is an input of this script
    if (out / "tools/litesvm-rpc/Cargo.lock").exists():
        raise SystemExit("tools/litesvm-rpc/Cargo.lock is already tracked; drop inputs/litesvm-rpc.Cargo.lock")
    shutil.copy2(HERE / "inputs/litesvm-rpc.Cargo.lock", out / "tools/litesvm-rpc/Cargo.lock")
    print("step 5: cli-wallet, tools/litesvm-rpc, crates/aspis-v2-hardening, indexer moved; manifests edited")

    # 6. proofs/v2: the V2 record tree without the crates moved in step 5
    moved = [f"docs/v2-128/{rel.split('docs/v2-128/', 1)[1]}" for rel, _ in rows(HERE / "layout.tsv")]
    stage = out / "_v2stage"
    export_tree(v2, stage, ["docs/v2-128"])
    for m in moved:                       # only the top-level crates move; files that merely name them stay (pin20/files/...)
        shutil.rmtree(stage / m)
    shutil.rmtree(out / "docs/v2-128", ignore_errors=True)
    if (out / "docs/v2-128").exists():
        raise SystemExit("docs/v2-128 is still present after the moves")
    (out / "proofs").mkdir(exist_ok=True)
    shutil.move(str(stage / "docs/v2-128"), str(out / "proofs/v2"))
    shutil.rmtree(stage)
    sub(out, "proofs/v2/release1/common.sh", 'export V2="$REPO/docs/v2-128"', 'export V2="$REPO/proofs/v2"')
    sub(out, "proofs/v2/release1/step_pins.sh", 'bash "$V2/pin_check19.sh" "$REPO" > "$WORK/pins/pin_check19.log" 2>&1 || rc=1\ntail -n 1 "$WORK/pins/pin_check19.log"',
        'bash "$V2/pin_check_main.sh" "$REPO" > "$WORK/pins/pin_check_main.log" 2>&1 || rc=1\ntail -n 1 "$WORK/pins/pin_check_main.log"\n'
        'bash "$V2/pin20/pin_check20.sh" "$REPO" > "$WORK/pins/pin_check20.log" 2>&1 || rc=1\ntail -n 1 "$WORK/pins/pin_check20.log"')
    # two staging scripts read an earlier version of unlink/{Campaign,Rows,Bound}.lean from git history; the blobs
    # are written next to the scripts so that the replay does not depend on which commits the checkout contains
    for rev, d, old_call, new_call in FROZEN_READS:
        full = git("rev-parse", rev).strip()
        dest = out / "proofs/v2" / d / "frozen" / f"unlink-{full[:12]}"
        dest.mkdir(parents=True)
        for name in ("Campaign", "Rows", "Bound"):
            (dest / f"{name}.lean").write_bytes(git("show", f"{full}:docs/v2-128/unlink/{name}.lean", text=False))
        sub(out, f"proofs/v2/{d}/stage.py", old_call, new_call.format(rev=full[:12]))
    print("step 6: proofs/v2 written, replay entry points edited, history reads frozen")

    # 7. alias for the hashed path prefix
    (out / "docs").mkdir(exist_ok=True)
    os.symlink("../proofs/v2", out / "docs/v2-128")

    # 8. program build script
    d = out / "build/programs"
    d.mkdir(parents=True, exist_ok=True)
    for f in ("build-v2-programs.sh", "build-v2-client.sh"):
        shutil.copy2(HERE / f, d / f)

    # 9. pruning, top-level documents and link repairs (finalize.py)
    fin = finalize.run(out, lambda: layout.install(out, v2, export_tree, git))
    print(f"step 9: {fin['pruned']} proofs/v2 entries pruned, documents installed, {fin['repairs']} links repaired; no broken relative link remains")

    # 10. checks and manifests
    for p, _ in rows(HERE / "v1-kept.txt"):
        if not (out / p).exists():
            raise SystemExit(f"v1-kept.txt: {p} is missing from the result")
    lint = [m for m in include_lint(out) if m not in INCLUDE_BASELINE_MISSING]
    if lint:
        raise SystemExit("include targets missing from the result: " + repr(lint[:10]))
    for file in ("vaultbump/src6.sha256", "pin9/pin9-sources.sha256"):
        for line in (out / "proofs/v2" / file).read_text().splitlines():
            if not line.strip():
                continue
            digest, name = line.split()
            if sha(out / finalize.dev_to_main(name)) != digest:
                raise SystemExit(f"PIN-9 source mismatch ({file}): {name}")
    if (out / "proofs/v2/PQZCASH-GOALS.md").exists():
        raise SystemExit("PQZCASH-GOALS.md must not exist in the relocated tree")
    print("include lint: every #[path] / include* target of the kept Rust sources exists")
    files = []
    for root in RUST_ROOTS:
        files += tree_files(out, root)
    manifest = "".join(f"{sha(f)}  {f.relative_to(out).as_posix()}\n" for f in sorted(set(files)))
    closure = {}
    for c in ("crates/aspis-core", "crates/aspis-statement", "crates/aspis-prover", "crates/aspis-r1-cost-probe"):
        for f in tree_files(out, c):
            closure[f.relative_to(out).as_posix()] = sha(f)
    closure["Cargo.toml"] = sha(out / "Cargo.toml")
    old = {}
    for ln in (out / "proofs/v2/xclient6/closure-sources6.sha256").read_text().splitlines():
        if ln.strip():
            h, f = ln.split(maxsplit=1)
            old[f.strip()] = h
    diff = {f for f in set(old) | set(closure) if old.get(f) != closure.get(f)}
    print(f"translation closure: {len(closure)} files, {len(diff)} differ from closure-sources6.sha256: {sorted(diff)}")
    if {f for f in diff if not f.endswith(CLOSURE_ALLOWED_SUFFIX)} != CLOSURE_ALLOWED_DIFF:
        raise SystemExit("translation closure differs from the pinned manifest outside the codec, test and Markdown changes")
    closure_text = "".join(f"{h}  {f}\n" for f, h in sorted(closure.items()))
    print(f"rust-side files hashed: {len(manifest.splitlines())}")
    import csv
    sel_rows = list(csv.DictReader((out / "proofs/v2/replay/SELECTION-PIN9.tsv").open(), delimiter="\t"))
    hmap_lines = ["package\tmodule\treplay9_path\trelocated_path\treplay9_sha256\trelocated_sha256\tstatus\n"]
    seen_lean = set()
    for r in sel_rows:
        sp = r["source_path"]
        if sp.startswith("docs/v2-128/"):
            rel_p = "proofs/v2/" + sp[len("docs/v2-128/"):]
            got_h = sha(out / rel_p)
            status = "identical" if got_h == r["sha256"] else "changed"
            if status != "identical":
                raise SystemExit(f"REPLAY9 Lean source changed during relocation: {rel_p}")
            hmap_lines.append(f"{r['package']}\t{r['module']}\t{sp}\t{rel_p}\t{r['sha256']}\t{got_h}\t{status}\n")
            seen_lean.add(rel_p)
    audit_sp = "docs/v2-128/replay/AuditPin9.lean"
    audit_rel = "proofs/v2/replay/AuditPin9.lean"
    audit_want = hashlib.sha256(git("show", f"{v2}:{audit_sp}", text=False)).hexdigest()
    audit_got = sha(out / audit_rel)
    if audit_got != audit_want:
        raise SystemExit(f"REPLAY9 AuditPin9.lean changed during relocation")
    hmap_lines.append(f"audit\tAuditPin9\t{audit_sp}\t{audit_rel}\t{audit_want}\t{audit_got}\tidentical\n")
    hmap_text = "".join(hmap_lines)
    print(f"REPLAY9 Lean hash map: {len(hmap_lines) - 1} repo-backed Lean files verified byte-identical (0 import changes)")
    if a.record:
        (HERE / "main-files.sha256").write_text(manifest)
        (HERE / "closure-sources-main.sha256").write_text(closure_text)
        (HERE / "replay9-lean-hashmap.tsv").write_text(hmap_text)
        print("manifests recorded in", HERE)
    (out / "proofs/v2/relocate/main-files.sha256").write_text(manifest)
    (out / "proofs/v2/relocate/closure-sources-main.sha256").write_text(closure_text)
    (out / "proofs/v2/relocate/replay9-lean-hashmap.tsv").write_text(hmap_text)
    print("done:", out)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
