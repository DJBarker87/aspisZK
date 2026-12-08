import R2LRepairCallbacksB3

/-!
# Template-record bridges (`R2LRepairJoinG`)

The row model's public record is `Compile.publicTemplate raw` while the Stage 6/7 callback
equivalences are stated for the fixture record `Native.g`.  They share every static field.  This
module proves the (static-field-only) bridge facts WITHOUT ever comparing the two records.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Repair

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue hiding CanonM31 CanonQM31
open PTOP.R2L.S57 PTOP.R2L.S8 PTOP.Satisfier PTOP.Satisfier.Native
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P

attribute [local instance high] AspisV8R15.ExactTowerBase.m31PrimeFact
  AspisV8R15.ExactTowerBase.cm31Rootless AspisV8R15.ExactTowerBase.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq

theorem nodes_template_eq
    (raw : PTOP.SpecAttempt.Public PTOP.Satisfier.F PTOP.Satisfier.E
      (SemanticChallenges22 PTOP.Satisfier.F) 10 64 22) :
    (Compile.publicTemplate raw).nodes = Native.g.nodes := rfl

theorem interpolate23_template_a
    (raw : PTOP.SpecAttempt.Public PTOP.Satisfier.F PTOP.Satisfier.E
      (SemanticChallenges22 PTOP.Satisfier.F) 10 64 22)
    (rep : _root_.Equiv Q4 PTOP.Satisfier.F) :
    interpolate23 (Compile.publicTemplate raw) rep = interpolate23 Native.g rep := by
  funext v
  unfold interpolate23
  rw [nodes_template_eq]

end PTOP.R2L.Repair
end
