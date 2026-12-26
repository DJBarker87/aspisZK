"""Certify the SHA-256 calls between the last semantic record and the first claim."""
import struct
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "prover9"))
import audit
from recording import emit
from record import literal, sha

HEAD = """
namespace V2.Prover14.Frames
open V2.Prover8 V2.Prover8.Witness V2.Prover13 V2.ProverRefine2
open V2.Sound.RO V2.Sound.RO.Exchange
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
"""
END = "\nend V2.Prover14.Frames\n"


def key(q, i):
    if i == 0:
        return "domain ++ V2.Prover9.publicKey ++ startBytes.drop 16"
    if i < 82:
        row = (i-1)//3
        base = row*3
        if i == base+1:
            return f"octets (value d{base}) ++ [0,{160+row}] ++ sumcheckPart{row}"
        return f"octets (value d{base+1}) ++ [{i-base-1}]"
    if i == 87:
        return "transcriptP3Domain ++ [2] ++ octets (value d86)"
    k = q[i]["key"]
    j = next(j for j in range(i-1, 80, -1) if k[:32] == q[j]["digest"])
    state = f"octets (value d{j})"
    if i == 82:
        return state + " ++ [0,187] ++ sumcheckPart27"
    if i in [88, 148, 151, 155, 159, 166]:
        row, length = k[33], len(k)-38
        assert k[32] == 0 and k[34:38] == struct.pack("<I", length)
        data = f"foldsPart{row-190}" if i != 166 else "[]"
        return f"{state} ++ ([0,{row}] ++ le32 {length} ++ {data})"
    return f"{state} ++ {literal(k[32:])}"


def source():
    f = audit.fixture()
    q = f["trans_qs"]
    defs = ["import Compression13\nimport Wire8\nimport ProverTranscript" + HEAD]
    for i in range(81,169):
        defs.append(f"def d{i} : Block := blockOfBytes {literal(q[i]['digest'])}")
    yield "Digests14", "\n".join(defs) + END
    assert q[0]["key"] == q[0]["key"][:74] + f["pub_bytes"] + f["proof_bytes"][16:48]
    defs = ["import Digests14\nimport Recording9" + HEAD,
            "def domain : Bytes := " + literal(q[0]["key"][:74])]
    for i in range(81):
        defs.append(f"def d{i} : Block := blockOfBytes {literal(q[i]['digest'])}")
    yield "Early14", "\n".join(defs) + END
    for lo, hi in [(0,1),(1,52),(52,67),(67,82),(83,88),(82,83),(88,89),(89,148),(148,159),(159,160),(160,169)]:
        lines = [("import Early14" if lo < 82 else "import Digests14") + HEAD]
        for i in range(lo,hi):
            msg = q[i]["key"]
            pad = msg + b"\x80" + bytes((55-len(msg)) % 64) + struct.pack(">Q", 8*len(msg))
            n = len(pad)//64
            a = sha["IV"]
            prev = "initial"
            for j in range(n):
                b = pad[64*j:64*(j+1)]
                a = sha["compress"](a,b)
                lines.append(f"""private def b{i}_{j} : Bytes := {literal(b)}
private def t{i}_{j} : State := #{literal(a)}
private theorem step{i}_{j} : compress {prev} b{i}_{j} = t{i}_{j} :=
  compression (by decide +kernel)""")
                prev = f"t{i}_{j}"
            assert struct.pack(">8I", *a) == q[i]["digest"]
            bs = "".join(f"b{i}_{j} ++ (" for j in range(n))+"[]"+")"*n
            lines.append(f"""theorem hash{i} : sha256Real ({key(q,i)}) = d{i} := by
  let bs := {bs}
  have chain : process initial {n} bs = {prev} := by
    unfold bs""")
            lines.extend(f"    refine block_step (b := b{i}_{j}) (n := {n-j-1}) rfl step{i}_{j} ?_" for j in range(n))
            lines.append(f"""    rfl
  have pad : Sha256.padMessage ({key(q,i)}) = bs := by unfold bs; decide +kernel
  exact congrArg blockOfBytes ((finish (n := {n}) pad (by unfold bs; decide +kernel) chain).trans
    (show output {prev} = {literal(q[i]['digest'])} by decide +kernel))
#print axioms hash{i}""")
        yield f"Digest14_{lo}", "\n".join(lines) + END


if __name__ == "__main__":
    emit(source())
