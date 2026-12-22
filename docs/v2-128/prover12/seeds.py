"""Use the earlier fixed SHA-256 results and check only the five missing keys."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "prover9"))
import recording
from record import blocks

NEW = ("sourceSeed", "treeSeed", "tree1", "tree2", "tree3")
HEADER = """
namespace V2.Prover12.Seeds
open V2.Prover9 V2.ProverRefine2 V2.Sound.RO.Exchange
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
"""
END = """
end
end V2.Prover12.Seeds
"""


def sources():
    keys = recording.calls()
    for name in NEW:
        out = ["import Blocks8\nimport Recording9" + HEADER + "open V2.Prover8"]
        blocks(out, "new" + name, keys[recording.fixed[name]], name + "Key")
        yield "Seed12_" + name, "\n\n".join(out) + END

    imports = "".join(f"import Seed12_{n}\n" for n in NEW)
    out = [imports + "import Inputs8\nimport Record8\nimport Reads11" + HEADER + """
open V2.Prover10 V2.Prover11

def Interior : Prop := """]
    fields, items, hypotheses = [], [], []
    for n, _, size, width in recording.groups:
        key = f"({n}Pre ++ le{width*8} j)"
        items.append(f"(∀ j, 0 < j → j < {size-1} → sha256Real {key} = {n}At j)")
        hypotheses.append(f"fun j lo hi => a.{n}_eq j (by omega)")
    out.append("  " + " ∧\n  ".join(items))
    out.append("""
theorem initial_iff_interior : Answers sha256Real ↔ Interior := by
  constructor
  · intro a
    exact ⟨""" + ",\n      ".join(hypotheses) + """⟩
  rintro ⟨legacy,noise,d,h1,h2⟩
  constructor""")
    for n in recording.fixed:
        name = "new" + n if n in NEW else "V2.Prover8." + n
        fields.append(f"""  · exact congrArg blockOfBytes {name}_hash""")
    for n, _, size, _ in recording.groups:
        prefix = "expand" if n == "legacy" else n
        fields.append(f"""  · intro j hj
    by_cases z : j = 0
    · subst j
      exact congrArg blockOfBytes V2.Prover8.{prefix}Start_hash
    by_cases e : j = {size-1}
    · subst j
      exact congrArg blockOfBytes V2.Prover8.{prefix}End_hash
    exact {n} j (by omega) (by omega)""")
    out.extend(fields)
    out.append("""
theorem selected_domain :
    corrected = sha256Real ↔ Interior ∧ Events.Contains sha256Real := by
  rw [corrected,extension_iff,← selected_exact,initial_iff_interior]

theorem needed_domain : Agrees Inputs Events.combined sha256Real ↔ Interior :=
  remaining.trans initial_iff_interior

#print axioms initial_iff_interior
#print axioms selected_domain
#print axioms needed_domain""")
    yield "Seeds12", "\n".join(out) + END


if __name__ == "__main__":
    recording.emit(sources())
