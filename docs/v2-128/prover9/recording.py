"""Encode the initial withdrawal calls as five counter ranges and fixed inputs."""
import argparse
import sys
from pathlib import Path
from hashlib import sha256

here = Path(__file__).resolve().parent
prior = here.parent / "prover8"
sys.path.insert(0, str(prior))
import receipt
from inputs import calls
from record import literal

fixed = {
    "public": 0, "maskNonce": 1, "bind": 2, "fieldEntropy": 3, "leafSeed": 4,
    "maskSeed": 5, "sourceSeed": 2675, "saltBind": 2676, "noiseSeed": 2677,
    "helperSeed": 2679, "dSeed": 10926, "h1Seed": 11951, "h2Seed": 12976,
    "treeSeed": 14002, "tree1": 14003, "tree2": 14004, "tree3": 14005,
}
groups = [
    ("legacy", 6, 2669, 8), ("noise", 2680, 8246, 8),
    ("d", 10927, 1024, 4), ("h1", 11952, 1024, 4), ("h2", 12977, 1024, 4),
]


def literal_key(data):
    chunks = [literal(data[i:i+64]) for i in range(0, len(data), 64)]
    return "List.flatten [\n  " + ",\n  ".join(chunks) + "]"


def recording():
    keys = calls()
    seen = set(fixed.values())
    for j in (2678, 14001):
        assert keys[j] == keys[2676]
        seen.add(j)
    assert len(set(keys)) == 14004
    out = ["""import Counter9
import Receipt9

namespace V2.Prover9
open V2.ProverRefine2 V2.Sound.RO.Exchange
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
def reply (xs : List ℕ) (i : ℕ) := blockOfBytes (unpack (xs[i]?.getD 0))
"""]
    fields, table, proofs = [], [], []
    for name, i in fixed.items():
        key = keys[i]
        out.append(f"def {name}Key : Bytes := {literal_key(key)}")
        out.append(f"def {name}Bytes : Bytes := {literal(sha256(key).digest())}")
        fields.append(f"  {name}_eq : O {name}Key = blockOfBytes {name}Bytes")
        table.append(f"  if k = {name}Key then blockOfBytes {name}Bytes else")
        proofs.append(f"  {name}_eq := by decide +kernel")

    # The key lengths distinguish the two long streams. The first bytes of
    # the three column seeds are distinct. The rest of a key is unconstrained
    # outside the recording.
    streams = []
    for name, i, size, width in groups:
        pre = keys[i][:-width]
        for j in range(size):
            assert keys[i+j] == pre + j.to_bytes(width, "little")
            seen.add(i+j)
        out.append(f"def {name}Pre : Bytes := {literal(pre)}")
        left, right = (literal(sha256(keys[k]).digest()) for k in (i, i+size-1))
        out.append(f"""def {name}First : Bytes := {left}
def {name}Last : Bytes := {right}
def {name}At (j : ℕ) : Block :=
  if j = 0 then blockOfBytes {name}First else
  if j = {size-1} then blockOfBytes {name}Last else reply Record.{name} (j-1)""")
        code = "le64" if width == 8 else "le32"
        fields.append(f"  {name}_eq : ∀ j < {size}, O ({name}Pre ++ {code} j) = {name}At j")
        cond = f"k.length = {len(keys[i])}"
        if width == 4:
            cond += f" ∧ k.head? = some {pre[0]}"
        streams.append(f"  if {cond} then {name}At (readWord {name}Pre k) else")
        proofs.append(f"""  {name}_eq := by
    intro j hj
    have len : ({name}Pre ++ {code} j).length = {len(keys[i])} := by
      rw [List.length_append]
      rfl
    have hd : ({name}Pre ++ {code} j).head? = some {pre[0]} := rfl
    simp only [recordedOracle,len,hd,read{width*8} {name}Pre j (by omega : j < {8246 if width==8 else 1024})]
    <;> norm_num""")
    assert seen == set(range(14006))
    out.extend(["", "structure Answers (O : Bytes → Block) : Prop where", *fields,
                "", "def fixedReply (k : Bytes) : Block :=", *table, "  blockOfBytes []",
                "", "def recordedOracle (k : Bytes) : Block :=", *streams, "  fixedReply k",
                "", "theorem consistent : Answers recordedOracle where", *proofs, """
class Tape where
  O : Bytes → Block
  answers : Answers O

def recordedTape : Tape := ⟨recordedOracle, consistent⟩

#print axioms consistent
end
end V2.Prover9"""])
    return "\n".join(out)+"\n"


def sources():
    bounds = (prior / "Bounds8.lean").read_text()
    bounds = bounds.replace("import Draw8\nimport Expansion8", "import Prover4Base")
    bounds = bounds.replace("V2.Prover7.Withdrawal ", "")
    yield "Bounds9", bounds.replace("Prover8", "Prover9")
    yield "Receipt9", receipt.source().replace("Prover8", "Prover9").replace("Bounds8", "Bounds9")
    yield "Recording9", recording()


def emit(items):
    parser = argparse.ArgumentParser()
    parser.add_argument("dest", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for name, src in items:
        path = args.dest / (name + ".lean")
        if args.check:
            if path.read_text() != src:
                raise ValueError(name)
        else:
            path.write_text(src)


if __name__ == "__main__":
    emit(sources())
