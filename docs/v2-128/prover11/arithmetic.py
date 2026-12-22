"""Reuse the PIN-5 tuple arithmetic only. No fixture or SHA table is imported."""
from prefix import pinned
import argparse
from pathlib import Path


def algebra(root):
    data = pinned(root, "iff/Pin3AlgebraData",
                  "6c5687b7b8e1b9dcb96981e71d158a1fdc246f2ce97ed337540b7c4cefe6e88b")
    core = pinned(root, "iff/Pin3AlgebraCore",
                  "41b1e1ec4ea5b2cdda2fae163178092efcbb04fcc8a31f675c119d08d24d6e34")

    def part(i, j):
        return "".join(core.splitlines(True)[i-1:j])

    return ("""import Reads11
import DecicProduct
import Basis
namespace V2.Prover11.Arith
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange V2.ProverRefine2
open V2.Refine (root5 root2 basis5)
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
def pNat : ℕ := 2147483647
""" + data[data.index("abbrev FNat"):data.index("def readFNat")]
            + part(39, 62) + part(72, 79) + part(84, 98) + part(107, 109)
            + part(119, 124) + part(131, 138) + part(218, 223)
            + part(244, 291).replace("RO.reduce bF", "RO.reduce sampleBasis")
            .replace("rw [reduce_basis]; ", "").replace("rw [hdig, basis5]", "rw [hdig, basis5]")
            + """
#print axioms evalG_gMul
#print axioms evalG_gMulF
#print axioms evalF_reduceFNat
end
end V2.Prover11.Arith
""")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("root", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for name, data in [("Algebra11", algebra(args.root))]:
        path = args.root / (name + ".lean")
        if args.check:
            if path.read_text() != data:
                raise ValueError(name)
        else:
            path.write_text(data)


if __name__ == "__main__":
    main()
