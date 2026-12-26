"""Stage the payment-independent legacy mask geometry chain (prover11 Rows11) on V2-PIN-5."""
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
v2 = here.parent
out = Path(sys.argv[1])
funs = Path(sys.argv[2])
out.mkdir(parents=True, exist_ok=True)

# 1. Pure stdlib contract modules (preserving prover-refine5's 262,144-byte ReserveElemSize-restricted TryReserveExactSpec)
for rel in (
    "prover7/Contracts7.lean",
    "prover8/Contracts8.lean",
    "prover9/Contracts9.lean",
    "prover10/Boundary10.lean",
    "prover11/Contracts11.lean",
):
    src = v2 / rel
    (out / src.name).write_text(src.read_text())

# 2. Layout10 retargeted to ArithGeomShim (removing Geometry9 / withdrawal chain)
l10 = (v2 / "prover10/Layout10.lean").read_text()
assert "import Geometry9" in l10
(out / "Layout10.lean").write_text(l10.replace("import Geometry9", "import ArithGeomShim"))

# 3. prover11 geometry source modules
for name in (
    "Dedup11", "Basic11", "Sim11", "Cells11", "Any11", "Count11",
    "Columns11", "Ops11", "Sparse11", "Ends11", "Mark11", "Rows11",
):
    txt = (v2 / f"prover11/{name}.lean").read_text()
    (out / f"{name}.lean").write_text(txt)

# 4. Run prover11/layout.py against a temporary link to PIN-5 Funs.lean
link_dir = out / "AspisV2Prover"
link_dir.mkdir(exist_ok=True)
link_funs = link_dir / "Funs.lean"
if link_funs.exists() or link_funs.is_symlink():
    link_funs.unlink()
link_funs.symlink_to(funs.resolve())
try:
    subprocess.run([sys.executable, "-B", str(v2 / "prover11/layout.py"), str(out)], check=True)
    subprocess.run([sys.executable, "-B", str(v2 / "prover11/layout.py"), str(out), "--check"], check=True)
finally:
    link_funs.unlink()
    try:
        link_dir.rmdir()
    except OSError:
        pass

# 5. Copy ArithGeomShim & ArithMaskBridge
for name in ("ArithGeomShim.lean", "ArithMaskBridge.lean"):
    (out / name).write_text((here / name).read_text())

order = [
    "ArithGeomShim", "Contracts7", "Contracts8", "Contracts9", "Boundary10",
    "Layout10", "Contracts11", "Dedup11", "Basic11", "Sim11", "Cells11",
    "Bases11", "Aux11", "Any11", "Free11", "Count11",
    *[f"Column11_{c}" for c in range(16)],
    "Total11", "Columns11", "Ops11", "Capacity11", "Sparse11", "Loops11",
    "Tree11", "Retained11", "Path11", "Schedule11", "Ends11", "Numbers11",
    "Ids11", "Mark11", "Rows11", "ArithMaskBridge",
]
print("STAGED:", " ".join(order))
