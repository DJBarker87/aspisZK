"""One block for the first C1 salt visible in the recorded wire image."""
from pathlib import Path
from hashlib import sha256
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "prover9"))
import recording
import log
import record


def source():
    f = log.fixture()
    q = f["ord"][0]
    key = sha256(recording.calls()[recording.fixed["tree1"]]).digest() + q.to_bytes(4, "little")
    if q != 929484 or sha256(key).digest() != f["proof_bytes"][13624:13656]:
        raise ValueError("opening differs")
    out = ["""import Blocks8
import Recording9
namespace V2.Prover10
open V2.Prover8 V2.Prover9 V2.ProverRefine2 V2.Sound.RO.Exchange
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
def firstKey : Bytes := tree1Bytes ++ le32 929484"""]
    record.blocks(out, "firstSalt", key, "firstKey")
    return "\n\n".join(out) + "\nend V2.Prover10\n"


if __name__ == "__main__":
    recording.emit([("FirstSalt10", source())])
