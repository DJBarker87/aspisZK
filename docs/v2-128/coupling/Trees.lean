import Parametric
import Trees9
import Contracts11

open Aeneas Aeneas.Std AspisV2Prover V2.ProverRefine2 V2.Sound.RO.Exchange
open Lean

/-- The two operations are parameters. Digest and fast calls read the
same function on byte strings. -/
structure OpenHash.V2.Prover9.Joint
    (_host : Slice (Slice U8) → Result Block) (kernel : Slice U8 → Result Block)
    {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H) (O : Bytes → Block) : Prop where
  digest : DigestSpec inst hash O
  fast : ∀ s, kernel s = Result.ok (O (V2.ProverRefine2.bytes s.val))

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

run_cmd do
  Lean.Elab.Command.liftCoreM do
    let (_,seen) ← (V2.Coupling.abstractHash
      ``V2.Prover9.Checked.commit_c1_f5_refines
      (mkFVar (← mkFreshFVarId)) (mkFVar (← mkFreshFVarId))).run {}
    logInfo m!"Hash-dependent declarations: {(seen.toList.filter (·.2)).length}"

#print axioms OpenHash.V2.Prover9.Checked.commit_c1_f5_refines
