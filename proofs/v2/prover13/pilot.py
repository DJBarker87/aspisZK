"""The first 25 interior noise counters occupy 50 compression blocks."""
import struct
import sys
from hashlib import sha256
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "prover9"))
from recording import calls, emit, groups
from record import literal, sha


def pilot():
    keys = calls()
    name, start, size, width = groups[1]
    assert (name, size, width) == ("noise", 8246, 8)
    pre = keys[start][:-width]
    out = ["""import Compression13
namespace V2.Prover13.Pilot
open V2.Prover8 V2.ProverRefine2 V2.Sound.RO.Exchange
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000"""]
    for j in range(1, 26):
        msg = pre + j.to_bytes(width, "little")
        assert msg == keys[start+j]
        padded = msg + b"\x80" + bytes((55-len(msg)) % 64) + struct.pack(">Q", len(msg)*8)
        assert len(padded) == 128
        a, b = padded[:64], padded[64:]
        s = sha["compress"](sha["IV"], a)
        t = sha["compress"](s, b)
        digest = sha256(msg).digest()
        assert struct.pack(">8I", *t) == digest
        out.append(f"""private def a{j} : Bytes := {literal(a)}
private def b{j} : Bytes := {literal(b)}
private def s{j} : State := #{literal(s)}
private def t{j} : State := #{literal(t)}
private theorem first{j} : compress initial a{j} = s{j} :=
  compression (by decide +kernel)
private theorem last{j} : compress s{j} b{j} = t{j} :=
  compression (by decide +kernel)
theorem noise{j} : Sha256.hashBytes {literal(msg)} = {literal(digest)} :=
  (two (a := a{j}) (b := b{j}) (by decide +kernel) rfl rfl first{j} last{j}).trans
    (by decide +kernel)
#print axioms noise{j}""")
    return "\n\n".join(out) + "\nend V2.Prover13.Pilot\n"


if __name__ == "__main__":
    emit([("Pilot13", pilot())])
