import R2LRepairJoinColumns

/-! The row model's arithmetic callback uses the concrete payment terminal. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PTOP.R2L.Repair
open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue hiding CanonM31 CanonQM31
open PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8 PTOP.Satisfier PTOP.Satisfier.Native
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.Quick PTOP.R2L.Asm3 PTOP.R2L.Asm2
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.Quick
open PTOP.AspisPrivacyCertificate50P V1Close
attribute [local instance high] AspisV8R15.ExactTowerBase.m31PrimeFact
  AspisV8R15.ExactTowerBase.cm31Rootless AspisV8R15.ExactTowerBase.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] Compile.unissuedPublic

theorem rowOf_arith4_eq (c : CompiledPayment) (g4 : PublicChallenges7 → Bool) :
    (rowOf c g4).arith4 = arithmetic423 modelPivot (PR c).g MBase (protocolLayout (PR c))
      MWords MTower MRep (WR c).pre (WR c).index (WR c).variant
      (I3.terminal40 (I3.terminalTransport42 PTOP.Satisfier.base
        (I3.canonicalEmbedding42 PTOP.Satisfier.base))
        (Compile.semanticView (I3.publicOf32 c.payment c.compiled))) realModelEarlyGuard := by
  dsimp only [rowOf, rowQuickInputAllSlots, rowQuickInput, ManySpend.input,
    PTOP.ComposeFinal52P.I52, PTOP.ComposeArithmetic23P.instance23]
  rfl

#print axioms rowOf_arith4_eq
end PTOP.R2L.Repair
end
