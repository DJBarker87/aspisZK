"""Certify the two nullifier blocks from the public PIN-5 withdrawal recording."""
import json
from pathlib import Path
import sys

v2 = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(v2 / "d1inst"))
from chain import rounds
sys.path.insert(0, str(v2 / "prover7"))
from withdrawal import load, free


def certificate():
    ix = bytes.fromhex(json.loads((v2 / "funds9/withdrawal.json").read_text())["instruction"])
    assert ix[429:] == bytes([255, 0, 254, 253])
    _, fixture, _, cols, _ = load()
    positions = [(c, 412) for c in range(14)] + [(c, 428) for c in range(6)]
    assert all(not free(r, c) for c, r in positions)
    words = [cols[c][r] for c, r in positions]
    lines = ["""import compose.Blocks
import Withdrawal7
noncomputable section
namespace V2.Compose.Linked
open V2.Sound V2.Redirect V2.Redirect2 V2Model V2Model.D1Inst V2Model.D1Inst.Chain
open V2.Prover7.Withdrawal
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
""", f"def key := dig {words[:10]}", f"def salt := dig {words[10:]}"]
    state = [0] * 14 + [0x41530002, 20] + [0] * 8
    for name, start, message in [("mid", "(tag 0x41530002 20)", words[:14]),
                                 ("last", "mid", words[14:])]:
        # One external layer, four pairs of full rounds and eleven pairs of partial rounds.
        steps = list(rounds(state, message))
        assert len(steps) == 16 and all(len(s) == 24 for s in steps)
        state = steps[-1]
        lines += [f"def {name} : List ℕ := {state}",
                  f"theorem {name}Block : poseidonBlockNat {start} {message} = {name} :=",
                  f"  @poseidonBlockNat_steps2 {start} {message}",
                  *[f"    {s}" for s in steps[:-1]], f"    {name}",
                  "    " + " ".join(["(Eq.refl _)"] * 16)]
    assert state[:10] == list(fixture["pub"]["nullifier"])
    lines.append("""
theorem serial_eq : nf (joinInput key salt) = statement.nullifier := by
  have h : StateMatches (nullifierFinalState key salt) last :=
    serial _ _ (by decide) (by decide) midBlock lastBlock
  refine (low h).trans ?_
  funext i
  fin_cases i <;> rfl

#print axioms serial_eq
end V2.Compose.Linked
""")
    return "\n".join(lines)


if __name__ == "__main__":
    out = Path(sys.argv[1])
    # Keep the two generic arithmetic lemmas independent of Priv3.Premises,
    # whose campaign interface duplicates the definitions in compose.Live.
    src = out.parent.parent / "d1inst"
    blocks = (src / "Blocks.lean").read_text().split("abbrev Table", 1)[0]
    cells = (src / "Cells.lean").read_text()
    core = (blocks.replace("import d1inst.Generic", "import model.SpendRelation")
            + "end V2Model.D1Inst\nend\n"
            + cells[cells.index("noncomputable section"):cells.index("def ownerMsg")]
            + cells[cells.index("theorem serial "):cells.index("def packed")]
            + "#print axioms serial\nend V2Model.D1Inst.Chain\n")
    out.with_name("Blocks.lean").write_text(core)
    out.write_text(certificate())
