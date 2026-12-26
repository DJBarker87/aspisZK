"""Compare Charon outputs using the two path substitutions of emit_v2_pin5."""
from hashlib import sha256
import json
from pathlib import Path
import sys

path = Path(sys.argv[1]).resolve()
raw = path.read_bytes()
doc = json.loads(raw)
if doc["has_errors"] is not False:
    sys.exit("Charon reported errors")
print("has_errors=false")
print("declarations", sum(f is not None for f in doc["translated"]["fun_decls"]))
normal = raw.replace(bytes(path), b"out.llbc").replace(bytes(Path.cwd()), b"source")
print("normalised_sha256", sha256(normal).hexdigest())
