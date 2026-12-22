"""Reuse the symbolic round proofs with the current Pool emission."""
from pathlib import Path

base = Path(__file__).resolve().parent.parent
def lines(path, a, b):
    return ''.join((base / path).read_text().splitlines(True)[a-1:b])

f = "funds3/Poseidon24Match.lean"
print(lines(f, 1, 5))
print("namespace V2.ClientProof.Perm")
print("set_option autoImplicit false")
print("open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool V2.Funds.BoundedCollision")
print(lines("funds2/CheckpointProvenance24.lean", 48, 49))
print(lines(f, 46, 103))
print(lines(f, 140, 146).replace("  nodeCompress :=", "def nodeCompress : Digest24 → Digest24 → Digest24 :="))
print(lines(f, 150, 1654).replace("private theorem ext_", "theorem ext_")
      .replace("private theorem internal_rc_match", "theorem internal_rc_match"))
print(lines(f, 1658, 1829).replace('poseidon24Ops.nodeCompress', 'nodeCompress').replace('poseidon24Ops', 'nodeCompress'))
print("end V2.ClientProof.Perm")
