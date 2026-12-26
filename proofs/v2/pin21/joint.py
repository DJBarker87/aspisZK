"""Generate shared Pool and verifier sources in a fresh PIN-7 workspace."""
from hashlib import sha256
from pathlib import Path
import shutil
import subprocess
import sys

p = Path(__file__).resolve().parent
v = p.parent
sys.path[:0] = [str(v / "pin5"), str(v / "clientproof10")]
import joint_externals_pin5 as pool
import externals10 as ext

if not __debug__:
    raise SystemExit("Enable Python assertions")
base = Path(sys.argv[1])  # prepared prover inputs to clientproof10/externals10.py
raw = Path("emit")
joint = Path("joint")
joint.mkdir()
src = joint / "src"
pinned = {}
for row in (p / "pin21-raw-lean.sha256").read_text().splitlines():
    digest, path = row.split()
    program, _, ns, name = path.split("/")
    pinned.setdefault(ns, {})[name] = digest
    if program != "prover":
        assert sha256((raw / program / "emission/raw" / ns / name).read_bytes()).hexdigest() == digest
stage = joint / "stage"
shutil.copytree(raw / "verifier/emission/src/AspisV2", stage / "AspisV2")
for script in ("library.py", "library4.py"):
    subprocess.run([sys.executable, "-B", str(v / "refine" / script), str(stage)], check=True)
for name in ("Funs.lean", "Types.lean"):
    ext.EXPECTED_V2_IN[name] = pinned["AspisV2"][name]
ext.generate_v2(stage, src / "AspisV2")
ext.generate_prover(base, src / "AspisV2Prover")
pool.EXPECTED_POOL_RAW = pinned["AspisV2Pool"]
pool.generate_pool(raw / "pool/emission/raw/AspisV2Pool", src / "AspisV2Pool", with_prover=True)
for ns in pinned:
    for name in ("Funs.lean", "Types.lean"):
        assert sha256((src / ns / name).read_bytes()).hexdigest() == pinned[ns][name]
for file in sorted(src.rglob("*.lean")):
    print(sha256(file.read_bytes()).hexdigest(), "", file.relative_to(src))
