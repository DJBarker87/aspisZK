#!/usr/bin/env python3
"""F11 (AUDITFIX): the emitted `AspisV2Client` closure and client R9 share source bytes.

The Charon run of `emit.sh` compiles `crates/aspis-r1-cost-probe` with the library crates
`aspis_core`, `aspis_statement` and `aspis_prover` (`--include aspis_r1_cost_probe --include
aspis_statement --include aspis_core --include aspis_prover`, `--manifest-path
crates/aspis-r1-cost-probe/Cargo.toml`).  `v2-browser-wallet` is not part of that build.  The
translated declarations (`functions.tsv`: 44 client functions, `raw/AspisV2Client/Funs.lean`)
therefore depend on exactly the files of those four crates and on `Cargo.toml`.

`closure-sources.sha256` lists the SHA-256 of every file of those four crates and of the root
`Cargo.toml` in the emission input: the tree at revision 494779e9bae (the replay revision recorded
in `runs.tsv`) with `overlay.py` applied.  The check has two modes.

  closure_check.py WORKTREE            compare WORKTREE (client R9) with the manifest
  closure_check.py WORKTREE --replay   in addition rebuild the emission input from `git archive`
                                       of 494779e9bae plus `overlay.py`, compare it with the
                                       manifest and with `candidate.sha256` (needs git history)
  closure_check.py WORKTREE --record   rewrite the manifest from WORKTREE (use only for a new pin)

`Cargo.lock` is not part of the manifest: it differs between the emission input and R9 only in the
patch version of `serde_json` (1.0.151 against 1.0.150), and no `serde_json` declaration occurs in
the emitted Lean files (checked here).
"""
from __future__ import annotations

import hashlib
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
V2 = HERE.parent
REPLAY_REV = "494779e9bae"
CRATES = ("crates/aspis-core", "crates/aspis-statement", "crates/aspis-prover",
          "crates/aspis-r1-cost-probe")
MANIFEST = HERE / "closure-sources.sha256"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def tree_hashes(root: Path) -> dict[str, str]:
    out = {"Cargo.toml": sha(root / "Cargo.toml")}
    for c in CRATES:
        for p in sorted((root / c).rglob("*")):
            if p.is_file():
                out[p.relative_to(root).as_posix()] = sha(p)
    return out


def read_manifest() -> dict[str, str]:
    rows = {}
    for line in MANIFEST.read_text().splitlines():
        if line.strip():
            d, f = line.split(maxsplit=1)
            rows[f.strip()] = d
    return rows


def compare(label: str, got: dict[str, str], want: dict[str, str]) -> list[str]:
    bad = []
    for f in sorted(set(got) | set(want)):
        if got.get(f) != want.get(f):
            bad.append(f"{label}: {f}: {got.get(f)} != {want.get(f)}")
    return bad


def main() -> int:
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    flags = {a for a in sys.argv[1:] if a.startswith("--")}
    root = Path(args[0]).resolve()
    if "--record" in flags:
        h = tree_hashes(root)
        MANIFEST.write_text("".join(f"{d}  {f}\n" for f, d in sorted(h.items())))
        print(f"recorded {len(h)} files")
        return 0
    want = read_manifest()
    bad = compare("worktree vs closure-sources.sha256", tree_hashes(root), want)
    # the three overlaid files are also recorded in candidate.sha256
    for line in (HERE / "candidate.sha256").read_text().splitlines():
        d, f = line.split()
        if f in want and want[f] != d:
            bad.append(f"candidate.sha256 {f}: {d} != {want[f]}")
    for name in ("Funs.lean", "Types.lean", "FunsExternal_Template.lean", "TypesExternal_Template.lean"):
        if "serde_json" in (HERE / "raw/AspisV2Client" / name).read_text():
            bad.append(f"serde_json occurs in {name}")
    if "--replay" in flags:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_p = Path(tmp)
            tar = subprocess.run(
                ["git", "-C", str(root), "archive", REPLAY_REV, "Cargo.toml", "Cargo.lock", "crates",
                 "programs", "xtask", "v2-browser-wallet", "v2-wallet-service",
                 "docs/v2-128/xclient", "docs/v2-128/pin10", "docs/v2-128/pin5"],
                check=True, capture_output=True).stdout
            subprocess.run(["tar", "-x", "-C", str(tmp_p)], input=tar, check=True)
            subprocess.run([sys.executable, "-B", str(HERE / "overlay.py"), str(tmp_p)], check=True)
            bad += compare("replayed emission input vs closure-sources.sha256", tree_hashes(tmp_p), want)
            cand = {l.split()[1]: l.split()[0] for l in (HERE / "candidate.sha256").read_text().splitlines()}
            for f, d in cand.items():
                if f in ("Cargo.lock", "v2-browser-wallet/src/local_payment_v2.rs"):
                    continue
                if sha(tmp_p / f) != d:
                    bad.append(f"replayed overlay vs candidate.sha256: {f}")
    for b in bad:
        print("FAIL", b, file=sys.stderr)
    if not bad:
        print(f"ok: {len(want)} closure files identical between the emission input and the worktree")
    return 1 if bad else 0


if __name__ == "__main__":
    raise SystemExit(main())
