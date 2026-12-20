"""Expose the symbolic single-row equality proved inside P15's private block lemma."""
from hashlib import sha256
from pathlib import Path

path = Path(__file__).resolve().parents[1] / "lean436/Priv/P15/NonVacuity.lean"
source = path.read_bytes()
if sha256(source).hexdigest() != "b6798a5899e7aee97ec0c5b692d6f1253ed6a6a036b84504d57f37a783572124":
    raise ValueError("P15 source mismatch")
lines = source.decode().splitlines()


def section(start, end):
    return "\n".join(lines[start - 1:end]) + "\n"


print("""import Priv.P15.NonVacuity
noncomputable section
namespace V2.Redirect
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK.P15
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 600000
""")
for a, b in [(49, 100), (138, 140), (147, 250), (265, 271)]:
    print(section(a, b).replace("private ", ""))
print("theorem reference (init abs : StateM) (lr : ℕ) (hlr : lr < 11) :")
print(section(289, 293))
print(section(285, 287))
print(section(294, 372).replace("\n    ", "\n  ").lstrip('  ').replace("interval_cases lr", "  interval_cases lr"))
print("#print axioms reference\nend V2.Redirect")
