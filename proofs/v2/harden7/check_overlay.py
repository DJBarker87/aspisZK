"""Verify the exact output set of the overlay against a fresh PIN-5 source copy."""
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def snapshot(root):
    return {p.relative_to(root).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in root.rglob("*") if p.is_file()}


with tempfile.TemporaryDirectory(dir=HERE) as scratch:
    tree = Path(scratch)
    for name in ("Cargo.lock", "Cargo.toml"):
        shutil.copyfile(ROOT / name, tree / name)
    for name in ("programs", "crates", "v2-browser-wallet", "v2-wallet-service", "docs/v2-128/cli-wallet"):
        shutil.copytree(ROOT / name, tree / name,
                        ignore=shutil.ignore_patterns("target", "node_modules", "__pycache__"))
    before = snapshot(tree)
    cmd = [sys.executable, "-B", HERE / "overlay.py", tree, "--fixtures"]
    subprocess.run(cmd, check=True)
    after = snapshot(tree)
    delta = {name for name in before.keys() | after.keys() if before.get(name) != after.get(name)}
    expected = {line.split()[1] for line in (HERE / "outputs.sha256").read_text().splitlines()}
    expected.add("v2-wallet-service/src/bin/fixture_setup.rs")
    assert delta == expected, delta ^ expected
    subprocess.run([sys.executable, "-B", HERE.parent / "xclient6/closure_check6.py",
                    tree, "--release-tree"], check=True)
    assert subprocess.run(cmd, stderr=subprocess.PIPE).returncode != 0 and snapshot(tree) == after
    print("PASS only the eleven named off-chain files changed, repeat application refused")
