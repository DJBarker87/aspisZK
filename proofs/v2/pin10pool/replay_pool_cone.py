#!/usr/bin/env python3
"""Pool-cone Lean replay script for V2-PIN-10-POOL (PIN-9 + solmath-fields full swap + POOLCAP).

Replays:
- 7 swap/crate modules (`SolmathFields.*`, `Poseidon`, `poolswap.*`),
- 1 new `AS2L` account/CPI frame module (`pin10pool.As2lFrame`),
- 299 modules in the `AspisV2Pool` cone of `nkrefine.Single8Code` (`pool8_code`),
  with combined `AspisV2Pool.{Types,Funs}` (`6c308b5a` / `51111414`), `funds11.Poseidon24Ref`,
  and the 9 dispatcher/deposit/`AS2L` cone modules ported by `port_poolcap_cone.py`,
- `AuditPin10Pool.lean` (verifying every printed axiom lies strictly in the 86-name baseline).

Total: 307 modules + audit into a completely fresh object directory (`<out>/lib`), reusing the
1,669 unchanged `.olean` files from a verified PIN-9 replay directory strictly read-only via
`LEAN_PATH`.

Object-cache isolation rule:
- Never copies into or writes through a symlink into the PIN-9 replay directory.
- Purely unchanged packages (15 packages, 1,534 modules) are added read-only to `LEAN_PATH`.
- Mixed packages (9 packages, 135 unchanged modules) are linked read-only via `<out>/reuse-lib`.

Modes:
- `--check`: validates all 1,669 unchanged digests, stages and ports all 307 sources, checks the
  complete 307-module DAG, and exits without compiling.
- `--only mod1,mod2,...`: compiles ONLY the named subset (in topological order, `-j1`, capped
  6G/8G/Swap=0 scope) for focused single-file verification.
- default (no `--check`, no `--only`): full 307-module Pool-cone replay (at the
  release point only).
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

HERE = Path(__file__).resolve().parent
V2_DIR = HERE.parent
REPO_ROOT = V2_DIR.parent.parent
POOLSWAP_DIR = V2_DIR / "poolswap"
SWAPGATES_DIR = V2_DIR / "swapgates"
SOLMATH_LEAN = REPO_ROOT / "crates/solmath-fields/proofs/lean"

sys.path.insert(0, str(HERE))
import port_poolcap_cone  # noqa: E402

EXTERNAL_ROOTS = {
    "Init", "Std", "Lean", "Lake", "Mathlib", "Aeneas",
    "Batteries", "Aesop", "Qq", "Plausible", "LeanSearchClient",
    "ImportGraph", "ProofWidgets", "Cli", "BCHLink", "ArkLib", "BCH",
}

NEW_MODULES: list[tuple[str, Path]] = [
    ("SolmathFields.Types", SOLMATH_LEAN / "SolmathFields/Types.lean"),
    ("SolmathFields.Funs", SOLMATH_LEAN / "SolmathFields/Funs.lean"),
    ("Poseidon", SOLMATH_LEAN / "Poseidon.lean"),
    ("poolswap.CratePool", POOLSWAP_DIR / "CratePool.lean"),
    ("poolswap.PoolPermute", POOLSWAP_DIR / "PoolPermute.lean"),
    ("poolswap.PoseidonEquiv", POOLSWAP_DIR / "PoseidonEquiv.lean"),
    ("poolswap.PoseidonEquivPool", POOLSWAP_DIR / "PoseidonEquivPool.lean"),
    ("pin10pool.As2lFrame", HERE / "lean/As2lFrame.lean"),
]

# `pin21:Vault7` imports `AspisV2Pool.Funs` and is imported by `funds11.OrderedHistory`,
# so it belongs in the Pool cone (omitted from the historical `pool_cone_299.tsv`).
EXTRA_CONE_PIN9_MODULES: list[tuple[str, str, str]] = [
    ("pin21", "Vault7", "a666bb830b700e3d13613a335e6714e7f238c561712ee38d336640552ab46e2b"),
]

PORTED_CONE_MODULES = set(port_poolcap_cone.PORTS.keys())

CLIENT_PROOF_PORTS: dict[str, Path] = {
    "RoundProof": HERE / "lean/RoundProof.lean",
    "ClientPermutation": HERE / "lean/ClientPermutation.lean",
    "QuadRound": HERE / "lean/QuadRound.lean",
    "RoundStores": HERE / "lean/RoundStores.lean",
    "WriteBlock": HERE / "lean/WriteBlock.lean",
}

ALL_PORTED_MODULES = PORTED_CONE_MODULES | set(CLIENT_PROOF_PORTS.keys())

PURE_UNCHANGED_PACKAGES = {
    "AspisTree16", "b3model", "b3rank", "nkwallet/arith", "pin5_base",
    "pin9_emit", "run/arith10", "run/bal10", "run/client", "run/ext10",
    "run/join10", "run/keys12", "run/pin5_above10", "run/pin5_below10",
    "run/vref10",
}


def sha_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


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


def load_tsv(path: Path) -> list[dict[str, str]]:
    with path.open() as fh:
        return list(csv.DictReader(fh, delimiter="\t"))


def load_pin9_selection_map(pin9_out: Path) -> dict[tuple[str, str], tuple[str, str]]:
    out: dict[tuple[str, str], tuple[str, str]] = {}
    for line in (pin9_out / "selection.tsv").read_text().splitlines():
        if not line.strip():
            continue
        pkg, mod, digest, rel_root = line.split("\t")
        out[(pkg, mod)] = (digest, rel_root)
    return out


def verify_and_stage_reuse(
    pin9_out: Path,
    unchanged_rows: list[dict[str, str]],
    cone_mods: set[str],
    out_lib: Path,
    reuse_lib: Path,
) -> list[Path]:
    sel_map = load_pin9_selection_map(pin9_out)
    reuse_lib.mkdir(parents=True, exist_ok=True)
    cone_top_ns = {m.split(".", 1)[0] for m in cone_mods if "." in m}
    pure_lib_dirs: set[Path] = set()
    staged_links = 0
    verified_pure = 0

    def link_ro(src_olean: Path, dst_base: Path) -> None:
        dst_base.parent.mkdir(parents=True, exist_ok=True)
        src_stem = src_olean.with_suffix("")
        for ext in (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig"):
            sf = Path(str(src_stem) + ext)
            if sf.is_file():
                df = Path(str(dst_base) + ext)
                if df.exists() or df.is_symlink():
                    df.unlink()
                df.symlink_to(sf.resolve())

    for row in unchanged_rows:
        pkg = row["package"]
        mod = row["module"]
        exp_sha = row["sha256"]
        assert mod not in cone_mods, f"Unchanged module overlaps cone: {mod}"
        assert (pkg, mod) in sel_map, f"Missing from PIN-9 selection.tsv: {pkg}:{mod}"
        got_sha, rel_root = sel_map[(pkg, mod)]
        assert got_sha == exp_sha, f"Source SHA mismatch for {pkg}:{mod}: {got_sha} != {exp_sha}"
        root_dir = pin9_out / rel_root
        olean = root_dir / "lib" / (mod.replace(".", "/") + ".olean")
        assert olean.is_file(), f"Missing PIN-9 .olean: {olean}"
        top_ns = mod.split(".", 1)[0] if "." in mod else ""
        if top_ns in cone_top_ns:
            # Lean 4 resolves dotted namespaces in the first LEAN_PATH entry containing `<top_ns>/`.
            # Link read-only per-file symlinks for unchanged siblings in shared cone namespaces
            # directly into `out_lib` (never for any cone module; `compile_one` asserts non-symlink).
            link_ro(olean, out_lib / mod.replace(".", "/"))
            staged_links += 1
        elif pkg in PURE_UNCHANGED_PACKAGES:
            pure_lib_dirs.add(root_dir / "lib")
            verified_pure += 1
        else:
            link_ro(olean, reuse_lib / mod.replace(".", "/"))
            staged_links += 1

    assert verified_pure + staged_links == len(unchanged_rows) == 1669, (verified_pure, staged_links)
    return [reuse_lib] + sorted(pure_lib_dirs)


def build_dag(
    cone_rows: list[dict[str, str]],
    pin9_out: Path,
    pool_emit_dir: Path,
    out_src: Path,
) -> tuple[list[str], dict[str, set[str]], dict[str, str]]:
    """Stage the 8 new modules + 299 Pool-cone modules (applying the 9 POOLCAP ports) and validate DAG."""
    sel_map = load_pin9_selection_map(pin9_out)
    sources: dict[str, Path] = {}

    for mod, src in NEW_MODULES:
        assert src.is_file(), f"Missing new module source: {src}"
        sources[mod] = src

    for row in cone_rows:
        pkg = row["package"]
        mod = row["module"]
        exp_sha = row["sha256"]
        if mod == "AspisV2Pool.Types":
            src = pool_emit_dir / "raw/AspisV2Pool/Types.lean"
        elif mod == "AspisV2Pool.Funs":
            src = pool_emit_dir / "raw/AspisV2Pool/Funs.lean"
        elif mod == "funds11.Poseidon24Ref":
            src = POOLSWAP_DIR / "funds11/Poseidon24Ref.lean"
        elif mod in CLIENT_PROOF_PORTS:
            got_sha, rel_root = sel_map[(pkg, mod)]
            assert got_sha == exp_sha, f"Cone source SHA mismatch for {pkg}:{mod}: {got_sha} != {exp_sha}"
            pin9_src = pin9_out / rel_root / "src" / (mod.replace(".", "/") + ".lean")
            assert sha_file(pin9_src) == exp_sha, f"On-disk source SHA mismatch: {pin9_src}"
            src = CLIENT_PROOF_PORTS[mod]
        else:
            got_sha, rel_root = sel_map[(pkg, mod)]
            assert got_sha == exp_sha, f"Cone source SHA mismatch for {pkg}:{mod}: {got_sha} != {exp_sha}"
            src = pin9_out / rel_root / "src" / (mod.replace(".", "/") + ".lean")
            assert sha_file(src) == exp_sha, f"On-disk source SHA mismatch: {src}"
        assert src.is_file(), f"Missing cone source: {src}"
        sources[mod] = src

    for pkg, mod, exp_sha in EXTRA_CONE_PIN9_MODULES:
        got_sha, rel_root = sel_map[(pkg, mod)]
        assert got_sha == exp_sha, f"Extra cone source SHA mismatch for {pkg}:{mod}: {got_sha} != {exp_sha}"
        src = pin9_out / rel_root / "src" / (mod.replace(".", "/") + ".lean")
        assert sha_file(src) == exp_sha, f"On-disk source SHA mismatch: {src}"
        sources[mod] = src

    expected_total = len(NEW_MODULES) + len(cone_rows) + len(EXTRA_CONE_PIN9_MODULES)
    assert len(sources) == expected_total == 308, len(sources)

    digests: dict[str, str] = {}
    deps: dict[str, set[str]] = {}
    for mod, src in sources.items():
        dst = out_src / (mod.replace(".", "/") + ".lean")
        dst.parent.mkdir(parents=True, exist_ok=True)
        if mod in PORTED_CONE_MODULES:
            port_poolcap_cone.apply_module(mod, src, dst)
        else:
            shutil.copyfile(src, dst)
        for binfile in src.parent.glob("*.bin"):
            shutil.copyfile(binfile, dst.parent / binfile.name)
        digests[mod] = sha_file(dst)
        imps = parse_imports(dst.read_text())
        deps[mod] = {
            imp for imp in imps
            if imp.split(".", 1)[0] not in EXTERNAL_ROOTS and imp in sources
        }

    order = list(TopologicalSorter(deps).static_order())
    assert len(order) == expected_total
    return order, deps, digests


def check_axioms_log(
    audit_log: Path,
    baseline_tsv: Path,
    audit_src: Path | None = None,
) -> tuple[list[str], int, set[str]]:
    baseline = {
        ax.strip()
        for line in baseline_tsv.read_text().splitlines()[1:]
        if line.strip() and "\t" in line
        for ax in line.split("\t", 1)[1].split(",")
        if ax.strip()
    }
    assert len(baseline) == 86, f"Expected 86 baseline axioms, got {len(baseline)}"
    text = audit_log.read_text(errors="replace")
    if re.search(r"sorryAx|uses 'sorry'|: error:|Lean\.ofReduceBool|Lean\.trustCompiler", text):
        return (["<forbidden_log_marker>"], 0, set())
    entries = re.findall(
        r"^'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
        text,
        re.M,
    )
    if audit_src is not None:
        expected_count = len(re.findall(r"^#print axioms ", audit_src.read_text(), re.M))
        assert len(entries) == expected_count, (
            f"Audit print count mismatch for {audit_src}: got {len(entries)}, expected {expected_count}"
        )
    bad: set[str] = set()
    used: set[str] = set()
    for _thm, ax_str in entries:
        for ax in [x.strip() for x in ax_str.split(",") if x.strip()]:
            used.add(ax)
            if ax not in baseline:
                bad.add(ax)
    return sorted(bad), len(entries), used


def main() -> int:
    ap = argparse.ArgumentParser(description="Pool-cone Lean replay for V2-PIN-10-POOL (PIN-9 + full swap + POOLCAP).")
    ap.add_argument("--pin9-out", type=Path, required=True, help="Completed REPLAY9 output directory (read-only).")
    ap.add_argument("--pool-emit", type=Path, required=True, help="Directory holding combined swap+cap raw/AspisV2Pool/.")
    ap.add_argument("--out", type=Path, required=True, help="Fresh output directory (must not exist or be empty).")
    ap.add_argument("--workers", type=int, default=3, help="Concurrent capped Lean workers (default 3 -> 24 GiB aggregate cap).")
    ap.add_argument("--check", action="store_true", help="Validate manifests, digests, reuse paths, ports, and DAG without compiling.")
    ap.add_argument("--only", type=str, default="", help="Comma-separated focused module subset to compile sequentially (-j1).")
    ap.add_argument("--resume", action="store_true", help="Reuse already compiled cone modules in --out whose source SHA-256 and exit=0 match.")
    ap.add_argument("--stop-on-error", action="store_true", help="Stop scheduling new modules after the first failure.")
    ap.add_argument("--audit-file", type=Path, default=None, help="Override standalone audit file (default: AuditPin10Pool.lean).")
    ap.add_argument("--skip-audit", action="store_true", help="Skip AuditPin10Pool.lean (implied when --only is set).")
    args = ap.parse_args()

    cone_rows = load_tsv(SWAPGATES_DIR / "receipts/pool_cone_299.tsv")
    unchanged_rows = load_tsv(SWAPGATES_DIR / "receipts/pool_unchanged_1669.tsv")
    assert len(cone_rows) == 299 and len(unchanged_rows) == 1669

    out = args.out.resolve()
    out_src = out / "src"
    out_lib = out / "lib"
    out_logs = out / "logs"
    reuse_lib = out / "reuse-lib"
    for d in (out_src, out_lib, out_logs, reuse_lib):
        assert not d.is_symlink()
        d.mkdir(parents=True, exist_ok=True)
    (out / "lakefile.toml").write_text('name = "pin10pool_cone"\n')

    cone_mods = (
        {m for m, _ in NEW_MODULES}
        | {r["module"] for r in cone_rows}
        | {m for _, m, _ in EXTRA_CONE_PIN9_MODULES}
    )
    reuse_paths = verify_and_stage_reuse(args.pin9_out.resolve(), unchanged_rows, cone_mods, out_lib, reuse_lib)
    order, deps, digests = build_dag(cone_rows, args.pin9_out.resolve(), args.pool_emit.resolve(), out_src)

    # Write staged module manifest (module -> sha256)
    with (out / "staged_308.tsv").open("w") as fh:
        fh.write("module\tsha256\tported\n")
        for m in order:
            fh.write(f"{m}\t{digests[m]}\t{'yes' if m in ALL_PORTED_MODULES else 'no'}\n")

    print(
        f"Validated V2-PIN-10-POOL cone DAG: {len(order)} modules "
        f"(8 new + 300 cone, {len(ALL_PORTED_MODULES)} ported: "
        f"{len(PORTED_CONE_MODULES)} poolcap + {len(CLIENT_PROOF_PORTS)} clientproof), "
        f"1,669 reused read-only."
    )
    if args.check:
        return 0

    if args.only:
        wanted = [m.strip() for m in args.only.split(",") if m.strip()]
        unknown = [m for m in wanted if m not in deps]
        if unknown:
            sys.exit(f"Unknown --only modules: {unknown}")
        # Close wanted under internal cone dependencies
        closure: set[str] = set()
        stack = list(wanted)
        while stack:
            m = stack.pop()
            if m in closure:
                continue
            closure.add(m)
            stack.extend(deps[m] - closure)
        order = [m for m in order if m in closure]
        args.workers = 1
        args.skip_audit = True
        print(f"Focused mode (--only): compiling {len(order)} modules sequentially (-j1).")

    aeneas = Path(os.environ["AENEAS_LEAN"])
    bchlink = Path(os.environ["BCHLINK_LIB"])
    tail = [
        bchlink,
        aeneas / ".lake/build/lib/lean",
        *sorted(aeneas.glob(".lake/packages/*/.lake/build/lib/lean")),
    ]
    lean_path = ":".join(map(str, [out_lib] + reuse_paths + tail))
    scope = [
        "systemd-run", "--user", "--scope", "-q",
        "-p", "MemoryHigh=6G", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0",
    ]
    baseline_tsv = V2_DIR / "auditfix/axioms-pin6.tsv"

    def compile_one(mod: str) -> bool:
        p = mod.replace(".", "/")
        obj = out_lib / (p + ".olean")
        log = out_logs / (p + ".log")
        tm = out_logs / (p + ".time")
        for f in (obj, log, tm):
            f.parent.mkdir(parents=True, exist_ok=True)
            assert not f.is_symlink() and not f.parent.is_symlink(), f"Refusing to write through symlink: {f}"
        with log.open("wb") as fh:
            res = subprocess.run(
                scope + [
                    "/usr/bin/time", "-o", str(tm),
                    "-f", mod + "\t%x\t%e\t%M\t%W\t" + digests[mod],
                    "env", "LEAN_PATH=" + lean_path,
                    "lake", "env", "lean", "-j1", "-M7000",
                    "-DElab.async=false", "-R", "src",
                    "-o", "lib/" + p + ".olean",
                    "src/" + p + ".lean",
                ],
                cwd=out,
                stdout=fh,
                stderr=subprocess.STDOUT,
            )
        text = log.read_text(errors="replace")
        if res.returncode or re.search(
            r"sorryAx|uses 'sorry'|: error:|Lean\.ofReduceBool|Lean\.trustCompiler", text
        ):
            print("FAIL", mod, res.returncode, text[:2500], flush=True)
            return False
        return True

    t0 = time.monotonic()
    done: set[str] = set()
    if args.resume:
        for m in order:
            p = m.replace(".", "/")
            obj = out_lib / (p + ".olean")
            tm = out_logs / (p + ".time")
            log = out_logs / (p + ".log")
            if obj.is_file() and tm.is_file() and log.is_file() and (deps[m] & set(order)) <= done:
                cols = tm.read_text().strip().split("\t")
                if len(cols) == 6 and cols[:2] == [m, "0"] and cols[-1] == digests[m]:
                    log_txt = log.read_text(errors="replace")
                    if not re.search(
                        r"sorryAx|uses 'sorry'|: error:|Lean\.ofReduceBool|Lean\.trustCompiler",
                        log_txt,
                    ):
                        done.add(m)
        if done:
            print(f"Resuming: reusing {len(done)}/{len(order)} verified compiled cone modules.", flush=True)
    pending = set(order) - done
    running: dict[object, str] = {}
    failed: set[str] = set()

    with ThreadPoolExecutor(args.workers) as pool:
        while pending or running:
            if not (args.stop_on_error and failed):
                ready = sorted(m for m in pending if (deps[m] & set(order)) <= done)
                for m in ready[: args.workers - len(running)]:
                    pending.remove(m)
                    running[pool.submit(compile_one, m)] = m
            if not running:
                break
            completed, _ = wait(running, timeout=600, return_when=FIRST_COMPLETED)
            if not completed:
                sys.exit("Review required after ten minutes without a completed file")
            for fut in completed:
                m = running.pop(fut)
                if fut.result():
                    done.add(m)
                    tm_txt = (out_logs / (m.replace(".", "/") + ".time")).read_text().strip()
                    print(f"{len(done)}/{len(order)} {time.monotonic() - t0:.2f}s {tm_txt}", flush=True)
                else:
                    failed.add(m)

    if failed or len(done) != len(order):
        print(f"FAILED: {sorted(failed)}", file=sys.stderr)
        return 1

    if args.skip_audit:
        print(f"FOCUSED SUBSET PASSED: {len(order)} modules, 0 sorry, 0 errors.")
        return 0

    audit_src = args.audit_file.resolve() if args.audit_file is not None else (HERE / "AuditPin10Pool.lean")
    audit_stem = audit_src.stem
    audit_log = out_logs / f"{audit_stem}.log"
    audit_time = out_logs / f"{audit_stem}.time"
    with audit_log.open("wb") as fh:
        res = subprocess.run(
            scope + [
                "/usr/bin/time", "-o", str(audit_time),
                "-f", f"{audit_stem}\t%x\t%e\t%M\t%W\t" + sha_file(audit_src),
                "env", "LEAN_PATH=" + lean_path,
                "lake", "env", "lean", "-j1", "-M7000",
                "-DElab.async=false", str(audit_src),
            ],
            cwd=out,
            stdout=fh,
            stderr=subprocess.STDOUT,
        )
    if res.returncode != 0:
        print(f"FAIL {audit_stem}", audit_log.read_text(errors="replace")[:2500], file=sys.stderr)
        return 1

    bad_axioms, audited_count, used_axioms = check_axioms_log(audit_log, baseline_tsv, audit_src=audit_src)
    if bad_axioms:
        print(f"FAIL: unexpected axioms outside 86-name baseline: {bad_axioms}", file=sys.stderr)
        return 1

    print(
        f"ALL {len(order)} MODULES + {audit_stem} PASSED "
        f"({audited_count} headlines audited, {len(used_axioms)}/86 baseline axioms, 0 outside baseline)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
