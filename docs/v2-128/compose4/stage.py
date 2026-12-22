"""Check the signed Step 3 byte images and stage the focused Lean files."""
from hashlib import sha256
import json
import re
from pathlib import Path
import shutil
import sys

if not __debug__:
    raise RuntimeError("Enable Python assertions to check the signed receipt")

here = Path(__file__).resolve().parent
v = here.parent
src = Path(sys.argv[1])
out = src / "compose4"
out.mkdir(exist_ok=True)
chain = v / "b3replay/chain-fixtures"
receipt = json.loads((v / "funds9/withdrawal.json").read_text())
stem = "step3_withdrawal_C1_to_C2."


def check(name, data):
    if sha256(data).hexdigest() != receipt["sha256"][name]:
        raise ValueError(name)
    return data


def read(name):
    return check(name, (chain / name).read_bytes())


def excerpt(path, start, stop):
    text = path.read_text()
    i = text.index(start)
    return text[i:text.index(stop, i)]


record = json.loads(read(stem + "json"))
for item in record["artefacts"].values():
    raw = (chain / item["file"]).read_bytes()
    assert len(raw) == item["bytes"] and sha256(raw).hexdigest() == item["sha256"]
assert record["transaction_cu"] == receipt["cu"]["ASQ2_withdrawal"] == 1264808
assert record["withdrawal_amount"] == 250 and record["fee_amount"] == 37
assert record["output_lane"] == 3 and record["output_pair_index"] == 1
assert receipt["sha256"]["aspis_pool.so"].startswith("48502802")
assert receipt["sha256"]["aspis_r1_cost_probe_program.so"].startswith("72256713")
ix = check("withdrawal.ix", bytes.fromhex(receipt["instruction"]))
ret = read(stem + "return_data.bin")
proof = read(stem + "proof.bin")
state = read(stem + "afterstate.bin")
statement = (chain / (stem + "statement.bin")).read_bytes()
lane = read("step3_out_lane.bin")
page = (chain / "step3_out_page0.bin").read_bytes()
check("after-page.bin", page)
check("before-buf.bin", state + proof)
check("after-buf.bin", state + proof)
assert len(statement) == 2037 and statement[324:341] == bytes([3]) + (1).to_bytes(8, "little") * 2
assert statement[341:349] == (1).to_bytes(8, "little") and state[:8] == (2).to_bytes(8, "little")
assert len(ix) == 433 and ix[429:] == bytes([255, 0, 254, 253])
assert read(stem + "payment.bin") == ix[113:429] == statement[8:324]
assert len(proof) == 65372 and len(state) == 848 and len(ret) == 888
assert bytes.fromhex(receipt["return_data"]) == ret
assert ret[:8] == b"ASR24V01" and ret[40:] == state == lane[80:] == statement[1189:]
assert read("step3_marker.bin") == b"ASNF24V1" + ix[237:277]
assert page[56:58] == bytes([3, 0]) and page[144:184] == ret[48:88]
old = check("before-page.bin", page[:56] + bytes([2, 0]) + page[58:144] + bytes(40) + page[184:])
assert old[104:144] == statement[349:389]
for name, data in receipt["spl"].items():
    check(name + ".bin", bytes.fromhex(data))
for account, start, amount in (("vault", 970000, 683000), ("dest", 23000, 273000), ("payout", 54000, 91000)):
    before = bytes.fromhex(receipt["spl"]["before-" + account])
    after = bytes.fromhex(receipt["spl"]["after-" + account])
    assert int.from_bytes(before[64:72], "little") == start
    assert before[:64] + amount.to_bytes(8, "little") + before[72:] == after


def array(name, bs):
    words = ",".join(f"{b}#u8" for b in bs)
    return f"def {name} := Array.make {len(bs)}#usize [{words}]\n"


# Reuse the public declarations without importing the prover execution.
# Use the verifier's own translated type for the statement.
data = """import compose4.Tape
import compose.Blocks
import f10.Projection

noncomputable section
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
namespace V2.Compose.Step3
open Aeneas Aeneas.Std V2.Sound V2.Sound.IOP V2.Redirect V2.Redirect2
open AspisV2.aspis_statement.pool_v1.f5w24_types V2.Refine V2Model.D1Inst V2Model.D1Inst.Chain
"""
data += excerpt(src / "Withdrawal7.lean", "def pool :=", "theorem valid :")
data += excerpt(src / "compose/Linked.lean", "def address ", "/-- A constant")
data += excerpt(src / "compose/Serial.lean", "def key :=", "def mid :")
data += array("laneHeader", lane[:80])
data += array("newRoot", ret[48:88])
data += array("midVault", bytes.fromhex(receipt["spl"]["before-vault"])[:64]
              + (720000).to_bytes(8, "little") + bytes.fromhex(receipt["spl"]["before-vault"])[72:])
data += "open Aeneas.Std V2.Refine\n"
data += excerpt(v / "refine/iff/NonVacuity.lean", "private theorem fromLEBytes_cons_nat_iff",
                "private def addrOfNats").replace("private theorem u64_to", "theorem u64_to")
data += "#print axioms validated\nend V2.Compose.Step3\n"
(out / "Data.lean").write_text(data)
for f in here.glob("*.lean"):
    shutil.copyfile(f, out / f.name)
for name in ("Blob", "FixtureBlobs"):
    target = src / "b3replay" / (name + ".lean")
    target.parent.mkdir(exist_ok=True)
    shutil.copyfile(v / "b3replay" / target.name, target)
print("Checked Step 3 receipt and staged withdrawal data")
serial = (src / "compose/Serial.lean").read_text()
serial = serial.replace("import compose.Blocks\nimport Withdrawal7", "import compose4.Data")
serial = serial.replace("V2.Compose.Linked", "V2.Compose.Step3").replace("open V2.Prover7.Withdrawal", "")
(out / "Serial.lean").write_text(serial[:serial.index("def key :=")] + serial[serial.index("def mid :"):])

# Only the witness-side entry and dispatch lemmas, without importing the
# prover or changing the original soundness modules.
entry = excerpt(src / "compose/NonVacuity.lean", "import compose.DispatchFacts", "theorem receipt_fields")
entry = entry.replace("import compose.Visible", "import compose4.ReturnLength")
entry = entry.replace(" V2.Sound.Concrete", "").replace(" V2.Campaign V2Model", "")
entry = entry.replace("open V2.ZK V2.Sound.RO.Exchange", "")
entry = entry.replace("namespace V2.Compose\n", "namespace V2.Compose.Step3\n")
entry = entry.replace("slice_eq_u8_iff_val_eq", "V2.Compose.Linked.Withdrawal.slice_eq_u8_iff_val_eq")
(out / "Dispatch.lean").write_text(entry + "end V2.Compose.Step3\n")

# The Pool modules need only the three byte arrays from Data.
pool = "import f10.Projection\nset_option maxRecDepth 4096\nopen Aeneas Aeneas.Std\nnamespace V2.Compose.Step3\n"
pool += next(line for line in data.splitlines() if line.startswith("def next_root :=")) + "\n"
pool += data[data.index("def laneHeader :="):data.index("open Aeneas.Std V2.Refine\n", data.index("def midVault :="))]
(out / "PoolData.lean").write_text(pool.replace("namespace V2.Compose.Step3", "namespace V2.Compose.Step3.Pool") +
                                   "end V2.Compose.Step3.Pool\n")

# Retain the returning program ID as well as the bytes.
tag = excerpt(src / "f10/Calls.lean", "def TerminalVerifierCpiReturn24", "theorem terminalVerifierCpiReturn24_unique")
tag = tag.replace("TerminalVerifierCpiReturn24", "TaggedReturn")
tag = tag.replace("alloc.vec.Vec.deref ret_vec =", "ret_prog = ai8.key ∧ alloc.vec.Vec.deref ret_vec =")
(out / "Tag.lean").write_text("""import compose4.Terminal
namespace V2.Compose.Step3
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24 V2.Funds5
""" + tag + "end V2.Compose.Step3\n")

# Each proof applies the same symbolic four-byte step ten times.
def encode(name, digest, target, raw):
    lines = [f"theorem {name} : encode_digest24_canonical {digest} = .ok {target} := by",
             "  unfold encode_digest24_canonical"]
    for i in range(10):
        j = i + 1
        chunk = raw[4*i:4*j]
        output = target
        if j < 10:
            output = f"cell{j}"
            lines.append("  let " + array(output, raw[:4*j] + bytes(40 - 4*j))[4:].strip())
        octets = " ".join(str(b) + "#u8" for b in chunk)
        lines.extend([f"  refine word {j}#usize {output} {int.from_bytes(chunk, 'little')}#u32 {octets}",
                      "    (by decide) rfl rfl ?_ rfl ?_",
                      "  · unfold core.num.U32.to_le_bytes",
                      "    rw [Array.from_val," + "BitVec.toLEBytes,ite_eq_left (by decide),\n      " * 4 +
                      "BitVec.toLEBytes,ite_eq_right (by decide)]",
                      "    rfl"])
    return "\n".join(lines + ["  exact done _ _", "", "#print axioms " + name, ""])


(out / "Digests.lean").write_text("""import compose4.Encode
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace V2.Compose.Step3
open Aeneas Aeneas.Std AspisV2Pool.aspis_statement.poseidon24 V2.Funds10.Sample Pool

""" + encode("serial_encoding", "nf", "serialBytes", ix[237:277]) +
    encode("root_encoding", "next_root", "newRoot", ret[48:88]) + "end V2.Compose.Step3\n")

# Instantiate the two checked theorems at exactly the same parameters.
# Keep the open SDK and internal subcall hypotheses explicit in the type.

step = here / "Step.lean"
joint = here / "Joint.lean"
params = excerpt(step, " a clk rent k s prep", " :\n    ∃ t, Matches")
params = params.replace(" a clk rent k s prep", "    {a clk rent k s prep", 1)
for var in ("p", "sys", "cb", "rb", "cl"):
    field = "pid" if var == "p" else var
    params = re.sub(r"\b" + var + r"\b", "E.pool." + field, params)
params = params.replace("(publish :", "(setReturn :")
names = re.findall(r"\(([a-zA-Z0-9]+) : ", params)
assert names[0] == "sdk" and names[-1] == "mo"
proof = "  obtain ⟨t,matched,top,run,accepted,size,start,inter,stop,frame,lane,page,mark⟩ :=\n    step"
for i in range(0, len(names), 8):
    proof += "\n      " + " ".join(names[i:i+8])
result = excerpt(joint, "    ∃ full r w,", " := by\n  obtain ⟨full")
result = result.replace("∃ full r w,", "∃ t, processor.process_instruction E.pool.pid a instruction = .ok (.Ok ()) ∧\n"
                        "      AcceptedW24 E.pool.pid (withdrawal k) ∧\n"
                        "      cash ⟨k.vault,false⟩ mid = 720000 ∧\n"
                        "      ∃ full r w,")
# Additional opens in the Pool files would introduce ambiguous names in the sample.
params = params.replace("clock : sysvarLivenessRow", "clock : V2.Compose.Step3.Linked.Withdrawal.sysvarLivenessRow")
recorded = """import compose4.Joint

noncomputable section
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

namespace V2.Compose.Step3
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Sound.RO V2.Sound.RO.Exchange V2.Refine V2.Refine.Fwd8 V2.Refine.Rev
open V2.Funds10 V2.Funds10.Sample V2.Funds2.RuntimeRows24 V2.Redirect2
open V2Model.B3Replay V2.ZK
open V2.Compose.Step3.Pool (newRoot)
open V2.Compose.Step3.Linked.Withdrawal (instruction)

variable {R I V : Type} (E : Experiment R I V 1 1 Qpriv 1)
""" + excerpt(joint, "theorem joint", "    (sdk :").replace("theorem joint", "theorem recorded").replace("(alloc :", "(reservations :") + (
    "    (external : JointExternalAgreement24)\n" + params + " :\n" + result +
    " := by\n" + proof + """
  exact ⟨t,top,accepted,inter,joint E spec reservations sound clean fixture fits sdk external matched run start stop⟩

#print axioms recorded
end V2.Compose.Step3
""")
(out / "Recorded.lean").write_text(recorded)
