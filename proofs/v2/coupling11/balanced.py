"""Use the balanced test at both ends of the independent report comparison."""
from hashlib import sha256
from pathlib import Path
import os

src = Path(os.environ["MAIN"]) / "src/Priv3/Priv/P14/Attempted.lean"
if sha256(src.read_bytes()).hexdigest() != "64923e85b9e0011d1237ed67387bf5fbe6c2cdb2eae53564bc77e89115c05969":
    raise ValueError(src)
s = src.read_text()
code = s[s.index("noncomputable section"):s.index("namespace Attempted")]
code += """
namespace Attempted.Balanced11
open V2.Coupling.R3 V2.Coupling.R3.Balanced
attribute [local irreducible] Concrete.blocks Concrete.full Concrete.freeMap Trial.pointsOf

theorem jointPass (e : Fin orderF ≃ F) (a : Trial.Pool)
    (four : StrictRank.four (Trial.model e node a).joint) :
    (Trial.model e node a).joint.Pass :=
  StrictRank.joint _ four (Concrete.joint_strict (Trial.pointsOf e node (Trial.remaining a)))

theorem coversOffset (e : Fin orderF ≃ F) (a : Trial.Pool)
    (cols : Lower7.passes (Trial.pointsOf e node (Trial.remaining a))) (v : IOP.Witness M)
    (norm : Joint.normal v) :
    (Trial.model e node a).full v ∈ LinearMap.range (Trial.model e node a).pub.trace :=
  Lower7.membership _ cols v norm

"""
code += s[s.index("section Observe8"):s.index("end Campaign8")+len("end Campaign8")]
code = code.replace("StrictRank.check e node", "Balanced.test e").replace("StrictRank.check", "Balanced.test")

i = code.index("theorem stopped8")
j = code.index("    (encode :", i)
code = code[:j] + "    (norm : Joint.normal v.val)\n" + code[j:]
code = code[:code.index("        have z := coeffZeroLoss")] + """        obtain ⟨_,_,basis,four,cols,rfl⟩ := (win e a i).mp h
        have ok := jointPass e a four
        have tr : (priv a).offset ∈ LinearMap.range (pub a).trace :=
          coversOffset e a cols _ norm
        have z : V2.ZK3.loss (pub a) (priv a) = 0 := by
          simp only [priv, V2.ZK3.loss,avg,
            coeffGood s e D (f (Fin.ofNat 8 rs.length)) v a basis four,
            if_true,mul_zero,Finset.sum_const_zero]
""" + code[code.index("        have eq1 :"):]
i = code.index("theorem conditional8")
code = code[:i] + """def generate (render : Online.Renderer) (u : Schedule.Rest) :=
  retry (uniformOfFintype Trial.Pool) (Balanced.test e)
    (simulated (publicData (Trial.model e node))
      (fun rs i b v => PMF.pure (render u rs i b v))
      (fun rs z => PMF.pure (Online.failed rs z))) 8 []

def simulate (render : Online.Renderer) := (uniformOfFintype Schedule.Rest).bind (generate e render)

""" + code[i:].replace("(f : Family8 a D)", "(f : Family8 a D) (norm : Joint.normal vt.val)").replace(
    "Online.generate", "Balanced11.generate").replace("Online.simulate", "Balanced11.simulate").replace(
    "stopped8 e a.statement D (f u) vt", "stopped8 e a.statement D (f u) vt norm").replace(
    "(conditional8 e render D vt f)", "(conditional8 e render D vt f norm)")
i = code.index("theorem projected8Privacy")
code = code[:i] + """
def simulateCampaign {I V : Type} (R : Finset Bytes)
    (input : I → Online.Input) (render : Online.Input → Online.Renderer) :
    {n r : ℕ} → Strategy I V n r → Store → PMF V
  | _,_,.done v,_ => v
  | _,_,.ask b k,h => (uniformOfFintype Digest).bind fun z =>
      simulateCampaign R input render (k (response R h b z)) (save R h b z)
  | _,_,.pay i k,h => (Balanced11.simulate e (render (input i))).bind fun o =>
      simulateCampaign R input render (k o) (Online.publish h o)

""" + code[i:].replace("(w : ∀ i, Witness8 (input i))", """(w : ∀ i, Witness8 (input i))
    (norm : ∀ i, Joint.normal (w i).2.1.val)""").replace(
    "(w i).2.2) next", "(w i).2.2 (norm i)) next").replace(
    "simulator R e", "simulateCampaign e R").replace("simulator", "simulateCampaign")
code += """

#print axioms coversOffset
#print axioms observation8
#print axioms stopped8
#print axioms masked8
#print axioms projected8Privacy
end Attempted.Balanced11
end V2.ZK3.Campaign.Seeded.Online.Wire
"""
with Path("src/Reports11.lean").open("x") as f:
    f.write("import Balanced11\n" + code)

# Keep the canonicality, line permutation and joint rank premises of Decide9.
here = Path(__file__).resolve().parent
d = (here.parent / "coupling9/Decide9.lean").read_text()
r = (here.parent / "coupling9/Rank9.lean").read_text()
code = "import Balanced11\n" + d[d.index("noncomputable section"):d.index("theorem serial")]
code += "variable (p : Points)\n"
code += r[r.index("theorem traceDecision"):r.index("#print axioms balanced")]
code = code.replace("traceDecision", "balancedTraceTest").replace("¬ strict", "¬ passes")
code = code.replace("(strict (permute p σ) ↔ ¬indicator p)", "passes (permute p σ)")
code = code.replace("exactTest,(invariant p σ).1,indicatorOrder", "(invariant p σ).1")
code = code.replace("and_iff_right h", "h").replace("h.1 j", "h j")
code += d[d.index("theorem decision"):d.index("#print axioms serial")].replace(
    "theorem decision", "theorem balancedDecision").replace(
    "StrictRank.check e Trial.Domain.node z = .inr (some z) ↔ accept ∧ ¬indicator p₀",
    "Balanced.test e z = .inr (some z) ↔ accept").replace(
    "  have flag : indicator p ↔ indicator p₀ := by rw [matchPoints,indicatorOrder]\n", "").replace(
    "traceDecision", "balancedTraceTest").replace(
    "rw [afterScan e z circle scan]", """rw [Balanced.win]
  change (_ ∧ _ ∧ _ ∧ StrictRank.four (blocks p₀) ∧ _ ∧ _) ↔ _
  rw [and_iff_right circle,and_iff_right scan]""").replace(
    "rw [undo,flag]", "rw [undo]").replace(
    "y,yes,iff", "y,yes,holds").replace(
    "simp [yes,iff,ok]", "simp [yes,holds,ok]")
code += """
#print axioms balancedTraceTest
#print axioms balancedDecision
end V2.Coupling.R3.Lower7
"""
with Path("src/Decision11.lean").open("x") as f:
    f.write(code)
