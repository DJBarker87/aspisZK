"""Extract just the transcript replies used to form the six certificate messages."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "prover9"))
import recording
import log
from record import literal


def source():
    f = log.fixture()
    qs = f['trans_qs']
    replies = {q['key']: q['digest'] for q in qs}
    claims = log.rd.encode_g10(f["second_out"]) + log.rd.encode_g10(f["ordered_query_claim"])
    states = [qs[f['row_adv_idx'][35][-1]]['digest']]
    digests, coins, keys = [], [], []
    for j in range(6):
        start = 64472 + (j-1)*80
        msg = claims if j == 0 else f["proof_bytes"][start:start+80]
        absorb = states[-1] + bytes([0, 209+j]) + (80).to_bytes(4, 'little') + msg
        d = replies[absorb]
        keys.extend((absorb, d+b'\x01', d+b'\x02'))
        digests.append(d)
        coins.append(replies[d+b'\x01'])
        states.append(replies[d+b'\x02'])
    if len(set(keys)) != 18:
        raise ValueError("expected 18 distinct certificate inputs")

    def fun(xs):
        return 'fun j => blockOfBytes (([\n      ' + ',\n      '.join(
            map(literal, xs)) + '][j]?).getD [])'

    return f"""import Six10
import Events9

namespace V2.Prover10.Frames
open V2.Prover9 V2.ProverRefine2
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

def fixture : Record where
  state := {fun(states)}
  digest := {fun(digests)}
  coin := {fun(coins)}
  claims := {literal(claims)}

theorem answered : Reads fixture Events.combined := by
  intro j hj
  interval_cases j <;> decide +kernel

#print axioms answered
end
end V2.Prover10.Frames
"""


if __name__ == "__main__":
    recording.emit([("Answers10", source())])
