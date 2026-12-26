import Join
import Checkpoint7

open Lean
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

-- Give the existing symbolic proof a name in the list of namespaces
-- traversed by abstractHash. The kernel checks the new proof term.
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let .thmInfo h ← getConstInfo ``V2.Prover7.checkpoint_state | throwError "expected theorem"
    let n := `V2.Prover9.arbitraryCheckpoint
    addDecl (.thmDecl ⟨⟨n,h.levelParams,h.type⟩,h.value,[n]⟩)
    let _ ← (V2.Coupling.abstractHash n (mkFVar (← mkFreshFVarId))
      (mkFVar (← mkFreshFVarId))).run {}

#print axioms OpenHash.V2.Prover9.arbitraryCheckpoint
