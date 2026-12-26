"""Emit bounded certificates for the PIN-5 withdrawal."""
import argparse
from pathlib import Path

HEADER = """
namespace V2.Prover12
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
"""
END = """
end
end V2.Prover12
"""


def groups():
    for start in range(0, 57, 3):
        proofs = []
        for b in range(start, start + 3):
            proofs.append(f"theorem block_{b} : block {b} = true := by decide +kernel\n"
                          f"#print axioms block_{b}\n")
        yield f"Block12_{start}", "import Pose12\n" + HEADER + "\n".join(proofs) + END


def poseidon():
    tests = "".join(f"  · exact block_{b}\n" for b in range(57))
    code = """theorem all_blocks (b : Fin 57) : block b.val = true := by
  fin_cases b
""" + tests + """
theorem poseidon_valid (r g : ℕ) (hg : g < 7) :
    poseidon r (cell baseTrace r) (cell baseTrace (r+1)) (cell baseTrace (r ^^^ 12)) g = 0 := by
  by_cases act : r / 16 < 57 ∧ r % 16 < 11
  · have ok := all_blocks ⟨r / 16,act.1⟩
    rw [block,List.all_eq_true] at ok
    have h := ok (r % 16) (List.mem_range.mpr act.2)
    rw [Nat.div_add_mod] at h
    exact step_valid r (by omega) h g hg
  · rw [poseidon,ite_eq_right act]

#print axioms poseidon_valid
"""
    return "".join(f"import {name}\n" for name, _ in groups()) + HEADER + code + END


def payments():
    for start in range(0, 24, 6):
        code = "import Payment12\n" + HEADER
        for k in range(start, start + 6):
            code += f"""theorem paid_{k} : checkLane {k} = true := by decide +kernel
#print axioms paid_{k}
"""
        yield f"Slots12_{start}", code + END


def combined():
    imports = "import Blocks12\n" + "".join(f"import {name}\n" for name, _ in payments())
    code = """open V2.Prover7.Withdrawal (statement)
attribute [local irreducible] statement Payment.poseidon Payment.pack

theorem instance_ok (j : Fin 31)
    (paid : 7 ≤ j.val → checkLane (j.val-7) = true) (i : Row) :
    Pin3.lanes statement baseTrace i j = 0 := by
  unfold Pin3.lanes
  dsimp only
  split
  · exact poseidon_valid _ _ ‹_›
  · exact lane _ (paid (by omega)) _ (number i).isLt

"""
    for j in range(31):
        fact = f"fun h => False.elim ((by decide : ¬ 7 ≤ ({j} : ℕ)) h)" if j < 7 else f"fun _ => paid_{j - 7}"
        code += f"""theorem lane_{j} (i : Row) : Pin3.lanes statement baseTrace i ⟨{j},by decide⟩ = 0 :=
  instance_ok ⟨{j},by decide⟩ ({fact}) i
"""
    code += """
theorem all_lanes (i : Row) (j : Fin 31) : Pin3.lanes statement baseTrace i j = 0 := by
  fin_cases j
"""
    code += "".join(f"  · exact lane_{j} i\n" for j in range(31))
    return imports + HEADER + code + "\n#print axioms all_lanes\n" + END


def sources():
    yield from groups()
    yield "Blocks12", poseidon()
    yield from payments()
    yield "Lanes12", combined()


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("src", type=Path)
    cli.add_argument("--check", action="store_true")
    args = cli.parse_args()
    for name, contents in sources():
        file = args.src / (name + ".lean")
        if args.check:
            if file.read_text() != contents:
                raise SystemExit(f"Unexpected contents in {file}")
        else:
            file.write_text(contents)
