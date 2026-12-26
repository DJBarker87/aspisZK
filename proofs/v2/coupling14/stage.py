"""Stage the focused predecessor proofs without the recorded withdrawal."""
from pathlib import Path
import os
from hashlib import sha256
import subprocess
import sys

v = Path(__file__).resolve().parents[1]
out = Path("src")
root = Path(os.environ["MAIN"]) / "src"
def read(path):
    return (v / path).read_text()
def emit(name, text):
    (out / (name + ".lean")).write_text(text)
def section(text, a, b):
    i = text.index(a)
    return text[i:text.index(b, i)]

for name in ("retry5/Driver", "coupling/Seed", "coupling/Parametric", "coupling/Running",
             "coupling/Stopping", "coupling12/Guard12", "coupling5/WalletDriver",
             "coupling10/Meter10", "coupling11/Order11", "coupling11/Campaign11",
             "coupling12/Prefixes12", "coupling12/Cuts12", "coupling13/Journal13"):
    emit(name.split("/")[1], read(name+".lean"))

# Use just the actual adapter call, omitting the unused recorded hash handler.
a = (root / "compose/Adapter.lean").read_text()
assert sha256(a.encode()).hexdigest() == '307b80a095d186f04990673c16070904881f6cd118fad3d03ee29752cac6d00d'
a = a.replace("import compose.RefinementInterfaces", "import Seed")
emit("Accepted14", a.replace(section(a,"def Call.recorded","def VerifiedAt"),""))
emit("History11",read("coupling11/History11.lean").replace("compose6.Withdrawal","Accepted14"))
s = read("coupling2/SettlementLog.lean").replace("import Logged","import Seed")
emit("SettlementLog",s[:s.index("variable {I V E Q")] + "#print axioms hostCalls\n#print axioms ordered\nend V2.Coupling.Settlement\n")

# Use the original wire result and ledger definitions.
s = read("coupling/ClientRun.lean").replace("import Monitor\n","")
emit("Projection14", s[:s.index("variable {I V :")]+"end V2.Coupling\n")
emit("WalletRun",read("coupling5/WalletRun.lean").replace("import Adaptive","import Projection14"))

subprocess.run([sys.executable,"-B",v/"coupling13/stage.py"],check=True)
p = read("prover-refine5/Prover4Base.lean")
w = read("prover-refine5/WireAssemblyPart1.lean")
h = read("prover-refine5/HidingElimRefine.lean")
helpers = """import Running
import ExecutionTotal
open Aeneas Aeneas.Std AspisV2Prover f5w24_format
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace V2.Prover8.Term
theorem bind_result {α β : Type} {x : Result α} {f : α → Result β} {z : β}
    (h : Std.bind x f = .ok z) : ∃ a, x = .ok a ∧ f a = .ok z := by
  rcases Refine.outcome x with rfl|⟨e,rfl⟩|⟨a,rfl⟩
  · simp at h
  · simp at h
  · exact ⟨a,rfl,by simpa only [bind_ok] using h⟩
end V2.Prover8.Term
namespace V2.ProverRefine4
"""
helpers += section(p,"private theorem rbind_ok","/-! ### 1.")
helpers += section(p,"theorem usize_lt_pow_big","theorem u64_val_lt")
helpers += section(p,"theorem vec_extend_u8 ","theorem heap_filled_ok")
helpers += section(h,"theorem spec_elim_hr","theorem result_ok_inj_hr")
helpers += section(w,"private theorem usize_add_checked_ok","theorem vec_push_ok'")
helpers += section(w,"theorem vec_index_mut_range_u8_ok","theorem slice_copy_u8_ok")
emit("Layout14",helpers+"end V2.ProverRefine4\n")
s = (out/"Writes13.lean").read_text()
emit("Writes13","""import Layout14
namespace V2.Prover13
open Aeneas Aeneas.Std AspisV2Prover aspis_statement.pool_v1.f5w24_types
open V2.ProverRefine4 f5w24_prover f5w24_one_tx alloc.vec
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
abbrev Exec (α : Type) := Result (core.result.Result α verifier.Error)
""" + s[s.index("namespace Back"):])
emit("Publish13", read("coupling13/Publish13.lean"))
emit("Observer13",read("coupling13/Observer13.lean").replace("Prover8.Term.outcome","Refine.outcome"))
for file in (v/"coupling14").glob("*.lean"):
    emit(file.stem,file.read_text())

# Keep the balanced decision, live indices and terminal result from COUPLING12.
import re
s = read("coupling/Stopping.lean").replace("import Running","import Stopping\nimport Guard12")
s = s.replace("V2.Coupling","V2.Coupling.R3.Stop12").replace("StrictRank.publishes ", "StrictRank.publishes12 ")
s = s[:s.index("/-- Retain")] + s[s.index("variable (e :"):]
def online(part):
    return (root/("Priv3/Priv/P11/"+part+".lean")).read_text()
defs = section(online("PublicReads"),"def verdict (","def needed (").replace("StrictRank.check ", "StrictRank.check12 ")
defs += section(online("Paths"),"def finish : Outcome","def Consistent {")
i = s.index("/-- Only attempts")
s = s[:i]+"open Honest\n"+defs+s[i:]
emit("Stop12", re.sub(r'(?<!\.)\b(live|verdict|finish|AtLive)\b',r'\g<1>12',s))

# Reproduce the balanced input schedule without importing the discarding rule
# for the earlier rank test into the comparison.
parts = section(online("PublicReads"),"def needed (","def record (")
parts += section(online("Cache"),"def fill (","attribute [local irreducible] next")
parts = re.sub(r'\b(needed|next|fill|live|verdict)\b', r'\g<1>12', parts)
emit("Log14", """import Stop12
noncomputable section
namespace V2.Coupling.R3.Stop12
open Sound Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid ZK3.Hybrid.Lazy ZK3.Honest
open ZK3.Campaign.Seeded.Online Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
variable (e : Fin orderF ≃ F) (c : Request) (w : Coins) (l : Log)
""" + parts + """
def log12 (H : MultiRho3.Hash) :=
  fill12 e c w H (8 * widthAttempt) order.symm (fun _ => none)
#print axioms log12
end V2.Coupling.R3.Stop12
""")

# Reuse the all-slot reservation calculation and the driver ledger invariant.
for path in ("coupling6/Birthday","coupling7/Charge","coupling7/LedgerLaw"):
    emit(path.split("/")[1],read(path+".lean"))
c = read("coupling/Distance.lean")
emit("Coins14",c[:c.index("/-- Test")].replace("import Adaptive\nimport Domain","import WalletDriver") +
     section(c,"def coins (","variable {I V : Type}")+"end V2.Coupling\n")
emit("RetryLaw",read("coupling7/RetryLaw.lean").replace("import Distance","import Coins14"))
i = read("coupling5/Issued.lean")
c = read("coupling5/CampaignWallet.lean")
emit("Issued",i[:i.index("variable (H :")].replace("import Prefix","import WalletDriver") +
     "end V2.Coupling.R3\n" + section(c,"noncomputable section","def execute") +
     section(c,"def clean","variable (hl :")+"end V2.Coupling.R3\n")
