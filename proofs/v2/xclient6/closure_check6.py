#!/usr/bin/env python3
"""V2-PIN-6 / client R12 counterpart of xclient/closure_check.py.

The emitted `AspisV2Client` translation depends on exactly the files of `crates/aspis-core`,
`crates/aspis-statement`, `crates/aspis-prover`, `crates/aspis-r1-cost-probe` and the root `Cargo.toml`.
For V2-PIN-6 those files are the release tree with the statement overlay of `pin18/v2_pin6.py`
(`expiry_slot` in the two statement structures, `encode`, `decode`, the accessor and the struct-literal
sites; mode `prover` and mode `client` change the same crate files).  `closure-sources6.sha256` lists their
SHA-256.

  closure_check6.py WORKTREE                apply `--mode prover` to a copy of WORKTREE's crates and compare
  closure_check6.py R12TREE --r12           compare a tree on which `v2_pin6.py --mode client` was applied
                                            (client R12) with the manifest, and its wallet files with
                                            pin18/pin18-client-r12.sha256
  closure_check6.py WORKTREE --release-tree compare WORKTREE with the V2-PIN-5 manifest xclient/closure-sources.sha256
  closure_check6.py TREE --manifest-only    compare an already overlaid emission input with the manifest
  closure_check6.py WORKTREE --record       rewrite the manifest from the overlaid copy of WORKTREE
  closure_check6.py WORKTREE --client-apply apply `--mode client` to a copy of the sources WORKTREE contains
                                            and compare both the closure and the wallet files (client R12)
"""
from __future__ import annotations

import hashlib
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
V2 = HERE.parent
CRATES = ("crates/aspis-core", "crates/aspis-statement", "crates/aspis-prover", "crates/aspis-r1-cost-probe")
MANIFEST = HERE / "closure-sources6.sha256"
RELEASE_MANIFEST = V2 / "xclient/closure-sources.sha256"
R12_FILES = V2 / "pin18/pin18-client-r12.sha256"
OVERLAY = V2 / "pin18/v2_pin6.py"
# SRI of the client wasm (sha256 b717ef30...), the value R12 and R13 carry in flow-worker.js
WASM_SRI = "sha256-txfvMEmew0faQuxxs4T7m4ppXLzwyHhIb8C2rVtpUS8="


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def tree_hashes(root: Path) -> dict[str, str]:
    out = {"Cargo.toml": sha(root / "Cargo.toml")}
    for c in CRATES:
        for p in sorted((root / c).rglob("*")):
            if p.is_file() and "/target/" not in p.as_posix():
                out[p.relative_to(root).as_posix()] = sha(p)
    return out


def read_manifest(path: Path) -> dict[str, str]:
    rows = {}
    for line in path.read_text().splitlines():
        if line.strip():
            d, f = line.split(maxsplit=1)
            rows[f.strip()] = d
    return rows


def compare(label: str, got: dict[str, str], want: dict[str, str]) -> list[str]:
    return [f"{label}: {f}: {got.get(f)} != {want.get(f)}" for f in sorted(set(got) | set(want)) if got.get(f) != want.get(f)]


def copy_sources(root: Path, dst: Path, extra: tuple[str, ...] = ()) -> None:
    ignore = shutil.ignore_patterns("target", "__pycache__", "node_modules")
    shutil.copy2(root / "Cargo.toml", dst / "Cargo.toml")
    for sub in ("crates", "programs") + extra:
        if (root / sub).is_dir():
            shutil.copytree(root / sub, dst / sub, ignore=ignore)


def overlaid(root: Path, mode: str, tmp: Path) -> Path:
    extra = ("v2-browser-wallet", "v2-wallet-service", "docs/v2-128/cli-wallet", "docs/v2-128/wallet/litesvm-rpc") if mode == "client" else ()
    for sub in extra:
        (tmp / sub).parent.mkdir(parents=True, exist_ok=True)
    copy_sources(root, tmp, extra)
    cmd = [sys.executable, "-B", str(OVERLAY), str(tmp), "--mode", mode]
    if mode == "client":
        cmd += ["--wasm-integrity", WASM_SRI]
    subprocess.run(cmd, check=True, capture_output=True)
    return tmp


def r12_wallet_check(tree: Path) -> list[str]:
    bad = []
    for line in R12_FILES.read_text().splitlines():
        if not line.strip():
            continue
        d, f = line.split(maxsplit=1)
        p = tree / f.strip()
        if not p.is_file() or sha(p) != d:
            bad.append(f"client R12 file {f.strip()}: {sha(p) if p.is_file() else 'missing'} != {d}")
    return bad


def main() -> int:
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    flags = {a for a in sys.argv[1:] if a.startswith("--")}
    root = Path(args[0]).resolve()
    bad: list[str] = []
    n = 0
    if "--release-tree" in flags:
        want = read_manifest(RELEASE_MANIFEST)
        bad = compare("release tree vs xclient/closure-sources.sha256", tree_hashes(root), want)
        n = len(want)
    elif "--manifest-only" in flags:
        want = read_manifest(MANIFEST)
        bad = compare("emission input vs closure-sources6.sha256", tree_hashes(root), want)
        n = len(want)
    elif "--r12" in flags:
        want = read_manifest(MANIFEST)
        bad = compare("client R12 tree vs closure-sources6.sha256", tree_hashes(root), want) + r12_wallet_check(root)
        n = len(want)
    elif "--client-apply" in flags:
        want = read_manifest(MANIFEST)
        with tempfile.TemporaryDirectory() as t:
            tree = overlaid(root, "client", Path(t))
            bad = compare("client R12 (overlay applied) vs closure-sources6.sha256", tree_hashes(tree), want) + r12_wallet_check(tree)
        n = len(want)
    else:
        with tempfile.TemporaryDirectory() as t:
            tree = overlaid(root, "prover", Path(t))
            got = tree_hashes(tree)
        if "--record" in flags:
            MANIFEST.write_text("".join(f"{d}  {f}\n" for f, d in sorted(got.items())))
            print(f"recorded {len(got)} files")
            return 0
        want = read_manifest(MANIFEST)
        bad = compare("overlaid release tree vs closure-sources6.sha256", got, want)
        n = len(want)
    for b in bad:
        print("FAIL", b, file=sys.stderr)
    if not bad:
        print(f"ok: {n} closure files agree")
    return 1 if bad else 0


if __name__ == "__main__":
    raise SystemExit(main())
