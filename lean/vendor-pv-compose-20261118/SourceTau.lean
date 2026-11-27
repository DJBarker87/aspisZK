import SourceCells
import GuardWeights

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std ProverAspis

theorem tau_table (word64 : PlatformWord64) (d : Fin 5) :
    (transport.TAU.val[d.val]!).val = PVSim.Guard.tau d := by
  unfold transport.TAU PVSim.Guard.tau
  fin_cases d
  · change (3#usize).val = 3
    scalar_tac
  · change (4#usize).val = 4
    scalar_tac
  · change (2#usize).val = 2
    scalar_tac
  · change (0#usize).val = 0
    scalar_tac
  · change (1#usize).val = 1
    scalar_tac

#print axioms tau_table
end PVSim.SourceGuard
