"""Retain the two good events before Campaign.simulate projects to batchOK."""
from hashlib import sha256
from pathlib import Path

path = Path(__file__).resolve().parents[1] / "campaign/Simulation.lean"
data = path.read_bytes()
if sha256(data).hexdigest() != "1b83e4c8e3921a87f2db7e25ad63aed4fb6bb98885167e6dc73709f26ae369a8":
    raise ValueError("Campaign simulation source mismatch")
s = data.decode()
pre = s[s.index("noncomputable section"):s.index("abbrev View")]
var = s[s.index("variable {I V"):s.index("def sim (sw")]
proof = s[s.index("private theorem combineStore"):s.index("#print axioms allBatches")]
proof = proof.replace("theorem simulate (k : ℕ)", "theorem coupled")
proof = proof.replace("batchOK family client k sw", "(¬ TxDigestHit (sim family client sw).toSimState ∧ ¬ missing family client sw)")
proof = proof.replace("allBatches family client k sw (fun h => hn (.inl h)) (fun h => hn (.inr h))",
                      "⟨fun h => hn (.inl h), fun h => hn (.inr h)⟩")
print("import Campaign\n" + pre + var + proof + "#print axioms coupled\nend V2.Campaign")
