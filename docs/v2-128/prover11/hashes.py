"""Check four SHA-256 blocks per transcript step in separate Lean modules."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "prover9"))
import recording
import log
from record import blocks


def sources():
    f = log.fixture()
    qs = f["trans_qs"]
    answers = {q["key"]: q["digest"] for q in qs}
    state = qs[f["row_adv_idx"][35][-1]]["digest"]
    claims = log.rd.encode_g10(f["second_out"]) + log.rd.encode_g10(f["ordered_query_claim"])
    for j in range(6):
        offset = 64472 + (j-1)*80
        msg = claims if j == 0 else f["proof_bytes"][offset:offset+80]
        key = state + bytes([0, 209+j]) + (80).to_bytes(4, "little") + msg
        digest = answers[key]
        state = answers[digest+b"\x02"]
        out = ["""import Blocks8
import Answers10
namespace V2.Prover11
open V2.Prover8 V2.Prover10.Frames V2.ProverRefine2 V2.Sound.RO.Exchange
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000"""]
        blocks(out, f"absorb{j}", key, f"key fixture {j}")
        for i in (1, 2):
            blocks(out, f"child{j}_{i}", digest + bytes([i]),
                   f"child (fixture.digest {j}) {i}")
        out.append(f"""theorem read{j} : sha256Real (key fixture {j}) = fixture.digest {j} ∧
    sha256Real (child (fixture.digest {j}) 1) = fixture.coin {j} ∧
    sha256Real (child (fixture.digest {j}) 2) = fixture.state ({j}+1) := by
  unfold sha256Real
  rw [absorb{j}_hash,child{j}_1_hash,child{j}_2_hash]
  exact ⟨rfl,rfl,rfl⟩

#print axioms read{j}
end
end V2.Prover11""")
        yield f"Hash11_{j}", "\n\n".join(out) + "\n"


if __name__ == "__main__":
    recording.emit(sources())
