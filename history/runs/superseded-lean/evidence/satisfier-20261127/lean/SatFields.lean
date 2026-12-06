import FieldInstanceVb
import AspisV8R15.ExactTowerBase

noncomputable section
namespace PTOP.Satisfier
open AspisV8R15.ExactTowerBase

/-- The two existing quadratic-tower presentations have the same definitions. -/
abbrev F := QM31Exact
abbrev E := FieldInstance54.WideE

def base : Subfield F := FieldInstanceVb.baseF
def words : ComposeArithmetic18P.CanonicalWords18 base := FieldInstanceVb.words54
def tower : LinkModel.TowerBasis base := FieldInstanceVb.tower54
def ext : _root_.Equiv PVSim.Causal.E5 E := FieldInstanceVb.ext54

#check (inferInstance : Field F)
#check (inferInstance : Fintype F)
#check (inferInstance : Field E)
#check (inferInstance : Fintype E)
#print axioms words
#print axioms tower
#print axioms ext
end PTOP.Satisfier
end
