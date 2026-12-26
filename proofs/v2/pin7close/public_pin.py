"""Compare files in the main layout directly with the PIN-7 records."""
import argparse
from hashlib import sha256
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions")
ap = argparse.ArgumentParser()
ap.add_argument("root", type=Path)
args = ap.parse_args()
v = args.root / "proofs/v2"


def check(base, name, digest):
    assert sha256((base / name).read_bytes()).hexdigest() == digest, name


def manifest(name):
    return {key.removeprefix("./"): digest for digest, key in
            (line.split() for line in (v / name).read_text().splitlines())}


delta = manifest("vaultbump/src6.sha256") | manifest("pin21/client-delta.sha256")
assert len(delta) == 11
for name, digest in delta.items():
    check(args.root, name.removeprefix("docs/v2-128/"), digest)
# Compare the other 783 files with the first published main manifest.
# The full manifest is independently compared with disk by pin_check_main.
changed = {name.removeprefix("docs/v2-128/") for name in delta}
lines = (v / "relocate/main-files.sha256").read_text().splitlines(keepends=True)
unchanged = "".join(line for line in lines if line.split()[1] not in changed)
assert len(lines) == 794 and len(unchanged.splitlines()) == 783
assert sha256(unchanged.encode()).hexdigest() == "f8a0474f8a0814c2d939689ef36cb760c51fe70a46ef8606d53fe5b3960aa1e7"
