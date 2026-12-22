"""Specialise the PIN-5 payment slots to M31 and prove the embedding."""
import argparse
import re
from pathlib import Path

HEADER = """import Pose12
namespace V2.Prover12.Slots
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK.P15 V2.ZK3.P15
open scoped V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
variable (s : Statement)

local instance (b : ℕ) : Decidable (node b) := by unfold node; infer_instance
local instance (b : ℕ) : Decidable (fixedD1 s b) := by unfold fixedD1; infer_instance
local instance (b : ℕ) : Decidable (fixed s b) := by unfold fixed; infer_instance
local instance (b : ℕ) : Decidable (note s b) := by unfold note; infer_instance

"""


def reflect(src):
    lanes = (src / "P6/Lanes.lean").read_text()
    model = (src / "d1sound/Base.lean").read_text()
    text = (lanes[lanes.index("def chunk "):lanes.index("def occupancy ")] +
            model[model.index("def initialD1"):model.index("/-- Both squeeze")] +
            lanes[lanes.index("def path "):lanes.index("def carry ")] +
            lanes[lanes.index("def digests "):lanes.index("def payment ")] +
            model[model.index("def occupancyB3"):model.index("def lanesD1")])
    terms = re.findall(r"^def (\w+)", text, re.M)
    base = re.sub(r"(?<!\.)\b(" + "|".join(terms) + r")\b", r"\1Base", text)
    base = base.replace("algebraMap M F ", "").replace("State", "StateM")
    base = re.sub(r"\bF\b", "M", base)
    return HEADER + base + """theorem chunk_eq (b : ℕ) : chunkBase s b = chunk s b := by
  unfold chunkBase chunk
  split_ifs <;> rfl

theorem embedding (r i : ℕ) (z y x : StateM) :
    algebraMap M F (paymentD1Base s r z y x i) =
      paymentD1 s r (liftState z) (liftState y) (liftState x) i := by
  simp only [chunk_eq,paymentD1Base,paymentD1,occupancyB3Base,occupancyB3,initialD1Base,initialD1,
    pathBase,path,amountBase,amount,conservationBase,conservation,bitsBase,bits,
    binaryValueBase,binaryValue,digestsBase,digests,scalarBase,scalar,liftState,
    apply_ite (algebraMap M F),apply_dite (algebraMap M F),map_sub,map_add,map_mul,
    map_pow,map_sum,map_natCast,map_ofNat,map_one,map_zero]
  congr! <;> apply Subsingleton.elim

#print axioms embedding
end
end V2.Prover12.Slots
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("src", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    file = args.src / "Reflect12.lean"
    contents = reflect(args.src)
    if args.check:
        if file.read_text() != contents:
            raise SystemExit("Stale payment slots")
    else:
        file.write_text(contents)
