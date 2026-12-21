"""Prepare an isolated Lean source tree from raw PIN-3 Pool output and previous proofs."""
from hashlib import sha256
from pathlib import Path
import runpy
import subprocess
import sys

base = Path(__file__).resolve().parent
if len(sys.argv) != 3:
    sys.exit("Usage: prepare.py RAW_POOL_MODULE_DIR PRIVATE_SRC")
raw, src = (Path(x).resolve() for x in sys.argv[1:])
if raw == src / "AspisV2Pool" or src == base.parent:
    sys.exit("Supply a separate build directory")
subprocess.run([sys.executable, str(base / "port.py"), str(src)], check=True)

# The raw external templates have the same hashes as in pass four.
# Change only the two translated input digests in memory.
joint = runpy.run_path(str(base.parent / "funds4/joint_externals.py"))
joint["EXPECTED_SHAS"].update(
    Types="9efb4f949da12e6faea3245ba82efedd2fa1bc02effdbd73427797d0930fbf96",
    Funs="e8d69bd3acb4da5f4f7790cde7e2d8da378224ddaa5a6d5e5c76c2c953867caa",
)
sys.argv[1:] = [str(raw), str(src / "AspisV2Pool")]
joint["main"]()
for name, digest in [
    ("TypesExternal", "0a3d594fcc0bed26c8ee8af4d39f69580e88e21baf0ffde48152ccc9fa39de74"),
    ("FunsExternal", "80604dc38c2c2437dcb51831964ea3394e5f3b820218e3c0b7c02013b9c69722"),
]:
    if sha256((src / "AspisV2Pool" / f"{name}.lean").read_bytes()).hexdigest() != digest:
        sys.exit(f"Unexpected joint external module {name}")
