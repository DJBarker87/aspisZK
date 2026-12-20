import F2MorningPublicSimulatorCode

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

attribute [local irreducible] ManySpend.Rpl.adapterProgram sourceVariant

set_option maxHeartbeats 20000 in
theorem simulatorCode_at {K E : Type} [Field K] [Field E] [Fintype K] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat} (rows : Fin m → Row pivot K E)
    (fallback j : Fin m) (serialize : Serializer8) (r : Request) (i : Nat) (st : WalletStore)
    (hlookup : Multi.lookup rows fallback r.publicInput = j)
    (sample : MultiTable.SimSample rows) (seed : MultiTable.Seed rows) :
    (MultiRpl.phases rows fallback serialize).code i () r r.publicInput sample st seed =
      publicCode (rows j).protocol (rows j).ready serialize r.publicInput st sample.1 (sample.2 j) := by
  let codeAt (j : Fin m) : Program Bytes State (SimReply × WalletStore) :=
    let row := rows j
    let P := row.protocol
    (ManySpend.Rpl.phases pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
      P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 serialize
      (fun _ => sourceVariant P row.aw row.ae ⟨row.witness,row.publicInput,row.wallet⟩)
      (fun x _ => row.ready x)).code i () r r.publicInput (sample.1, sample.2 j) st
      (Multi.projectSeed (MultiTable.protocols rows) j seed)
  calc
    _ = codeAt (Multi.lookup rows fallback r.publicInput) :=
      MultiRpl.phases_code_eq_row rows fallback serialize i () r r.publicInput sample st seed
    _ = codeAt j := congrArg codeAt hlookup
    _ = _ := by
      simp only [codeAt, ManySpend.Rpl.phases, publicCode, sourceVariant_fixed]

/-- The original simulator code uses the request's active row. Distinct
public rows make the old table lookup coincide with direct dispatch. -/
theorem simulatorCode_allowed {K E : Type} [Field K] [Field E] [Fintype K] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat} (rows : Fin m → Row pivot K E)
    (fallback : Fin m) (entry : Nat → Fin m)
    (hdistinct : Function.Injective (fun j : Fin m => (rows j).publicInput))
    (serialize : Serializer8) (r : Request) (i : Nat) (st : WalletStore)
    (h : Allowed (schedulePolicy rows entry) r)
    (sample : MultiTable.SimSample rows) (seed : MultiTable.Seed rows) :
    let j := entry r.note
    let row := rows j
    (MultiRpl.phases rows fallback serialize).code i () r r.publicInput sample st seed =
      publicCode row.protocol row.ready serialize r.publicInput st sample.1 (sample.2 j) := by
  exact simulatorCode_at rows fallback _ serialize r i st
    (allowed_lookup rows fallback entry hdistinct r h) sample seed

#print axioms simulatorCode_at
#print axioms simulatorCode_allowed
end AspisE2E.F2Morning.Probe
