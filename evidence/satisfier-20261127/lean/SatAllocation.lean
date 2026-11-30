import ComposeCheckZeroCore

namespace PTOP.Satisfier
open PVSim.Causal

def allocateWeights (_ : OpeningMaterial21) (_ : E5) : Bool := true
def allocateEvaluation (_ : Vector5 256) : Bool := true

theorem weights_total : ∀ m k, allocateWeights m k = true := fun _ _ => rfl
theorem evaluation_total : ∀ q, allocateEvaluation q = true := fun _ => rfl

#print axioms weights_total
#print axioms evaluation_total
end PTOP.Satisfier
