import R2LRepairJoinG
import R2LRepairHelperMatch

/-!
# Definitional unfolding of the all-slots row model input (`R2LRepairJoinInput`)

For ONE compiled payment `c : CompiledPayment`, the model input
`rowOf c g4 := rowQuickInputAllSlots (fun _ : Fin 1 => compiledRow c) g4 0` is unfolded to its
named fields.  Every statement is by `rfl` (no effect, no hypothesis).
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
open PTOP.Quick PTOP.R2L.Asm3 PTOP.R2L.Asm2
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.Quick
open PTOP.AspisPrivacyCertificate50P

attribute [local instance high] AspisV8R15.ExactTowerBase.m31PrimeFact
  AspisV8R15.ExactTowerBase.cm31Rootless AspisV8R15.ExactTowerBase.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

/-- The all-slots model input of ONE compiled payment (exactly row `0` of the singleton schedule). -/
abbrev rowOf (c : CompiledPayment) (g4 : PublicChallenges7 → Bool) :=
  rowQuickInputAllSlots (fun _ : Fin 1 => compiledRow c) g4 0

theorem rowOf_publicInput (c : CompiledPayment) (g4 : PublicChallenges7 → Bool) :
    (rowOf c g4).publicInput = Compile.sourcePublic (I3.publicOf32 c.payment c.compiled) := rfl

theorem rowOf_variant (c : CompiledPayment) (g4 : PublicChallenges7 → Bool) :
    (rowOf c g4).variant = 2 := rfl

theorem rowOf_available (c : CompiledPayment) (g4 : PublicChallenges7 → Bool) (k : Nat) :
    ((rowOf c g4).data k).available = (c.effects.data k).available := rfl

theorem rowOf_witness (c : CompiledPayment) (g4 : PublicChallenges7 → Bool) (k : Nat) :
    ((rowOf c g4).data k).witness = (c.effects.data k).witness := rfl

theorem rowOf_traceGuard (c : CompiledPayment) (g4 : PublicChallenges7 → Bool) :
    (rowOf c g4).traceGuard = c.effects.traceGuard := rfl

theorem rowOf_guard4 (c : CompiledPayment) (g4 : PublicChallenges7 → Bool) :
    (rowOf c g4).guard4 = g4 := rfl

theorem rowOf_history (c : CompiledPayment) (g4 : PublicChallenges7 → Bool) :
    (rowOf c g4).history = c.effects.history := rfl

theorem rowOf_g (c : CompiledPayment) :
    ((compiledRow c).protocol).g = Compile.publicTemplate Compile.unissuedPublic := rfl

end PTOP.R2L.Repair
end
