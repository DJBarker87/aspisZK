import F2MorningPreparedRoster
import MultiRpl

/-! Select the exact public simulator code at the allowed request's
ordinal. The code uses the restored protocol, supplied row tape and
readiness, and has no access to a compiler witness. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2 AspisRR.RealCoupling
open ManySpend ManySpend.Multi ManySpend.RrFix ManySpend.AdaptivePublic
open ManySpend.PublicSampler ManySpend.PublicProvider
open PTOP.R2L PTOP.Satisfier PVSim.Causal
open PTOP.AspisPrivacyCertificate50P (PC50)
open AspisE2E.WitnessHardnessN1 (Key)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open V1Close (PublicProtocol protocolLayout)
open V1Close

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

variable {K E : Type} [Field K] [Field E] [Fintype K] [Fintype E] {pivot : Fin 10 → Bool}

abbrev SimulatorTape (P : PublicProtocol pivot K E) :=
  Tape pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
    P.terminal P.queryPoint P.foldPoint

abbrev SimReply := Reply ManySpend2.AspisPublication.Publication × Patch Bytes State

/-- An allowed row's literal adapter. The protocol variant in the
precommit frame is fixed by the existing modeled source constructor. -/
def publicCode (P : PublicProtocol pivot K E)
    (ready : AspisRR.Public → Nat → Fin 16 → Bool) (serialize : Serializer8)
    (x : AspisRR.Public) (st : WalletStore) (pc : PC50) (tape : SimulatorTape P) :
    Program Bytes State (SimReply × WalletStore) :=
  .ask x.pubBytes fun dig => ManySpend.Rpl.adapterProgram pivot P.g P.base P.words
    (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard
    P.guard4 serialize (fun _ => 2) (fun x _ => ready x) x st pc tape dig

theorem sourceVariant_fixed (P : PublicProtocol pivot K E)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (w : ManySpend.PrefixCandidates.Start K) : sourceVariant P aw ae w = 2 := by
  rfl

attribute [local irreducible] ManySpend.Rpl.adapterProgram sourceVariant

#print axioms sourceVariant_fixed
end AspisE2E.F2Morning.Probe
