"""Generate decoder equations for the three distinct signed master records."""
from pathlib import Path
import struct
import sys

p = Path(__file__).resolve().parent
rows = (p.parent / "funds2/RuntimeRows24.lean").read_text()
ops = (p.parent / "compose6/codecs.py").read_text()
offset = rows[rows.index("theorem usize_add_eq_ok "):rows.index("theorem pair_let ", rows.index("theorem usize_add_eq_ok "))]
rules = ops[ops.index("theorem count8 "):ops.index('"""', ops.index("theorem count8 "))]
rules = rules.replace("V2.Funds2.RuntimeRows24.", "")

def literal(xs, t="u8"):
    return f"(Array.make {len(xs)}#usize [" + ",".join(f"{x}#{t}" for x in xs) + "])"

data = {}
for line in (p / "receipts/masters.txt").read_text().splitlines():
    asset, raw = line.split()
    b = bytes.fromhex(raw)
    assert len(b) == 384 and b[:7] == b"ASM8\x05\x08\x01"
    assert b[20] == 5 and b[49] == 1 and b[51:64] == bytes(13)
    data[asset + str(b[50])] = b
assert set(data) == {"SOL0", "SPL241", "SPL254"}
k = data["SOL0"][8:40]
lines = ["""import Codec7
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
open Aeneas Aeneas.Std
namespace V2.Compose.Codec.Pin7
""", offset, "def k := " + literal(k)]
for n, b in data.items():
    assert b[8:40] == k
    lines.append(f"def image{n} := {literal(b)}")
for side, ns in [("Pool", "AspisV2Pool"), ("Verifier", "AspisV2")]:
    lines.extend([f"namespace {side}", f"open {ns} {ns}.aspis_statement.pool_v1.pair_forest_accounts", rules])
    for n, b in data.items():
        def field(i):
            return literal(b[i:i+32])
        lines.append(f"""def master{n} : PoolV1PairForestMasterV1 :=
  ⟨{b[7]}#u8,{b[50]}#u8,
   ⟨{field(72)},{field(104)},{field(136)},{int.from_bytes(b[168:172], 'little')}#u32,{field(176)}⟩,
   ⟨{b[213]}#u8,{field(216)},{field(248)},{field(280)}⟩,
   {b[48]}#u8,true,{int.from_bytes(b[40:48], 'little')}#u64,{literal(struct.unpack('<8Q', b[320:]), 'u64')}⟩

theorem read{n} : decode_pool_v1_pair_forest_master_v1 image{n}.to_slice =
    .ok (.Ok master{n}) := by
  runCodec [count8, formatOK, policyOffset]
#print axioms read{n}
""")
    lines.append(f"end {side}")
lines.append("end V2.Compose.Codec.Pin7\n")
Path(sys.argv[1]).write_text("\n".join(lines))
