"""Preserve published main records while bringing V2-PIN-9 additions from archive/128-bit."""
from __future__ import annotations

import shutil
from pathlib import Path

PUBLIC = "1e9577c52ae886370ce7865e71b7ab483b0b9192"
ORIGIN_PRE_V2 = "62af32d6be564fd9799d6a03e4af473e1268a895"
PREVIOUS = "1ab752f86e4ee20df58fef906208022bfafd7f55"
REPLAY_KEEP_PUBLIC = {
    "replay/build_manifest.py",
    "replay/check_main.py",
    "replay/HEADLINES.tsv",
    "replay/SELECTION-RELEASE.tsv",
    "replay/SELECTION-V2.tsv",
    "replay/observe-pin6.tsv",
    "replay/README.md",
}
PRIVATE_EXCLUDED = {"PQZCASH-GOALS.md"}


def install(out: Path, rev: str, export_tree, git) -> None:
    v = out / "proofs/v2"
    changed = set(
        git("diff", "--name-only", "--no-renames", PREVIOUS, rev, "--", "docs/v2-128").splitlines()
    )
    public_files = git("ls-tree", "-r", "--name-only", PUBLIC, "proofs/v2").splitlines()
    public = set(public_files)

    restore = []
    for path in public_files:
        rel = path.removeprefix("proofs/v2/")
        if (
            "docs/v2-128/" + rel not in changed
            or rel in REPLAY_KEEP_PUBLIC
            or rel in ("README.md", "MAINCAND.md", "RELOCATE.md", "pin_check_main.sh")
            or rel.startswith("relocate/")
        ):
            restore.append(path)

    for f in list(v.rglob("*")):
        if not f.is_file():
            continue
        rel = f.relative_to(v).as_posix()
        if rel in PRIVATE_EXCLUDED or ("docs/v2-128/" + rel not in changed and "proofs/v2/" + rel not in public):
            f.unlink()

    # Remove empty directories left after pruning non-public historical files
    for d in sorted((p for p in v.rglob("*") if p.is_dir()), reverse=True):
        if not any(d.iterdir()):
            d.rmdir()

    for i in range(0, len(restore), 800):
        export_tree(PUBLIC, out, restore[i : i + 800])

    export_tree(
        PUBLIC,
        out,
        [
            "demo-solflare-browser/vendor/solana-system-interface-1.0.0/Cargo.toml",
            "history/v5-mainnet-release/v5-mainnet-demo.md",
            "README.md",
            "REVIEWERS.md",
            "TRUST.md",
            "docs/COVERAGE.md",
            "docs/V1.md",
            "CITATION.cff",
        ],
    )

    for rel in PRIVATE_EXCLUDED:
        p = v / rel
        if p.exists():
            shutil.rmtree(p) if p.is_dir() else p.unlink()

    # Keep the live relocation tooling in out/proofs/v2/relocate/
    here = Path(__file__).resolve().parent
    rel_dst = v / "relocate"
    rel_dst.mkdir(parents=True, exist_ok=True)
    for src in here.iterdir():
        if src.name == "__pycache__" or src.suffix == ".pyc":
            continue
        dst = rel_dst / src.name
        if src.is_dir():
            if dst.exists():
                shutil.rmtree(dst)
            shutil.copytree(src, dst)
        else:
            shutil.copy2(src, dst)
