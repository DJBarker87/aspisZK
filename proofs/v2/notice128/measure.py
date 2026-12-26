"""Append a test module to a disposable R13 notices build, after notices/overlay.py."""
from hashlib import sha256
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
root = Path(sys.argv[1]).resolve()
source = root / "v2-browser-wallet/src/notice.rs"
if root == here.parents[2] or source.resolve() != source:
    raise SystemExit("supply a separate build tree")
original = source.read_bytes()
if sha256(original).hexdigest() != "bfd187f150fa47836a497b477ee10b7a98ca5a52b787c9a5eeec26358646c7c8":
    raise SystemExit("expected the R13 notice module")
source.write_bytes(original + (here / "measure.rs").read_bytes())
