import UniversalProject

open Lean
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

run_cmd do
  Lean.Elab.Command.liftCoreM do
    for (orig,n) in [(``V2.Prover11.Pads.checkpoint_pad,`V2.Prover9.generalPad),
                     (``V2.Prover11.toSum,`V2.Prover9.generalSum)] do
      let .thmInfo h ← getConstInfo orig | throwError "expected theorem"
      addDecl (.thmDecl ⟨⟨n,h.levelParams,h.type⟩,h.value,[n]⟩)
    for n in [`V2.Prover9.generalPad,`V2.Prover9.generalSum,``V2.Prover9.preservedFor] do
      let _ ← (V2.Coupling.abstractHash n (mkFVar (← mkFreshFVarId))
        (mkFVar (← mkFreshFVarId))).run {}

#print axioms OpenHash.V2.Prover9.generalPad
#print axioms OpenHash.V2.Prover9.generalSum
#print axioms OpenHash.V2.Prover9.preservedFor
