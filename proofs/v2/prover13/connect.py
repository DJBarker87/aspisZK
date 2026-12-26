"""Connect the fifty pilot compressions to the exact equations in Seeds.Interior."""
from pilot import emit


def source():
    start = """import Recording9
import Pilot13

namespace V2.Prover13
open V2.Prover9 V2.ProverRefine2 V2.Sound.RO.Exchange
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def Span (P : ℕ → Prop) (lo hi : ℕ) := ∀ j, lo ≤ j → j < hi → P j

theorem glue {P : ℕ → Prop} {lo mid hi : ℕ}
    (l : Span P lo mid) (r : Span P mid hi) : Span P lo hi := by
  intro j a b
  rcases lt_or_ge j mid with h|h
  · exact l j a h
  · exact r j h b

theorem single {P : ℕ → Prop} {i : ℕ} (h : P i) : Span P i (i+1) := by
  intro j a b
  rwa [show j = i by omega]

def noiseAtOK (j : ℕ) := sha256Real (noisePre ++ le64 j) = noiseAt j
"""
    out = [start]
    for j in range(1, 26):
        out.append(f"""private theorem ok{j} : Span noiseAtOK {j} {j+1} := by
  apply single
  unfold noiseAtOK sha256Real
  exact (congrArg blockOfBytes Pilot.noise{j}).trans (by decide +kernel)""")

    def join(lo, hi):
        if hi-lo == 1:
            return f"ok{lo}"
        mid = (lo+hi)//2
        return f"(glue {join(lo, mid)} {join(mid, hi)})"

    out.append(f"""theorem noisePilot : Span noiseAtOK 1 26 :=
  {join(1, 26)}

theorem rest_iff :
    (∀ j, 0 < j → j < 8245 → sha256Real (noisePre ++ le64 j) = noiseAt j) ↔
    Span noiseAtOK 26 8245 := by
  exact ⟨fun h j a b => h j (by omega) b, fun h => glue noisePilot h⟩

#print axioms noisePilot
#print axioms rest_iff
end V2.Prover13
""")
    return "\n\n".join(out)


if __name__ == "__main__":
    emit([("Connect13", source())])
