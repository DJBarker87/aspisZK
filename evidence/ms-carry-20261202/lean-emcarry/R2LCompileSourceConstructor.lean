import R2LCompileBIssuedRecord

noncomputable section
namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
open PTOP.Satisfier
open PVSim PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P
open AspisV8R19.SourceDuplexStep
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Only residual execution/environment operands. No candidate public record,
terminal polynomial, serialized public input or ModelData can be supplied. The
laws of these effects are separate package obligations, not discharged here. -/
structure SourceEffects where
  allocateWeights : OpeningMaterial21 → E5 → Bool
  allocateEvaluation : Vector5 256 → Bool
  data : Nat → AttemptData
  history : AspisRR.History
  earlyGuard : List Q4 → Bool
  traceGuard : PublicChallenges7 → Bool
  guard4 : PublicChallenges7 → Bool
  store : Store
  mu : PC50 → ℚ
  nu : CoinCoord50 → State → ℚ

/-- Fixed unissued seed. Every dynamic field is overwritten by challengeOf22;
issued_template_independent supplies that statement without fixture data. -/
def unissuedPublic : PTOP.SpecAttempt.Public F E
    (PTOP.ComposeArithmetic22P.SemanticChallenges22 F) 10 64 22 :=
  { order := PTOP.TracePhysP.coefficientChart
    first := fun i => ⟨i.val,by omega⟩
    inactive := inactiveCode.erase maskPivot
    alpha := fun _ => 0
    shift := Native.shift
    zx := fun _ => 0
    zy := fun _ => 0
    embedding := wideEmbedding
    gamma := 0
    kappa := 0
    alpha0 := 0
    alpha1 := 0
    node := interpolationNode
    queries := fun _ => 0
    cx := fun _ => 0
    cy := fun _ => 0
    lx := fun _ => 0
    ly := fun _ => 0
    nodes := PTOP.Satisfier.nodes
    w := Native.weights
    challenge := ⟨0,0,0,fun _ => 0,0⟩
    eta := 0 }

def sourceInputs (effects : SourceEffects) (p : I3.Payment32) (c : I1.Compilation) : Inputs :=
  { raw := unissuedPublic
    terminal := CompileB.sourceTerminal p c
    publicInput := sourcePublic (I3.publicOf32 p c)
    allocateWeights := effects.allocateWeights
    allocateEvaluation := effects.allocateEvaluation
    data := effects.data
    history := effects.history
    earlyGuard := effects.earlyGuard
    traceGuard := effects.traceGuard
    guard4 := effects.guard4
    store := effects.store
    mu := effects.mu
    nu := effects.nu }

/-- A deterministic source-model construction from this payment/compiler
return and named residual effects, with no candidate model parameter. -/
def compiledSourceModel (effects : SourceEffects) (p : I3.Payment32) (c : I1.Compilation) :=
  CompileB.terminalModel (sourceInputs effects p c) p c

def constructSource (effects : SourceEffects) (p : I3.Payment32) (c : I1.Compilation) :=
  fromSource (CompileB.terminalInputs (sourceInputs effects p c) p c) p c

/-- Every actual compile return supplies the constructor return, exact emitted
serialized bytes, CompileBinding and all Package2 fields, with only the three
named rows. The source terminal and its degree are supplied in the same result.
This is not whole-attempt/effect/transcript refinement. -/
theorem source_constructor_returns (effects : SourceEffects) (p : I3.Payment32)
    (c : I1.Compilation) (platform : I1.PlatformWord64)
    (std : I2.StdRangeInclusiveContains) (mapRow : I2.StdArrayMapIdentityM31)
    (returned : I3.CompileReturn32 p c) :
    constructSource effects p c=ok (.Ok (compiledSourceModel effects p c)) ∧
      (∃ bytes : alloc.vec.Vec U8,
        aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes
          (I3.publicOf32 p c)=ok (.Ok bytes) ∧
        (compiledSourceModel effects p c).publicInput.pubBytes=bytes.val.map modelByte) ∧
      PTOP.R2L.CompileBinding (compiledSourceModel effects p c) p c ∧
      PTOP.R2L.Package2 (compiledSourceModel effects p c) ∧
      (compiledSourceModel effects p c).degree ∧
      (compiledSourceModel effects p c).terminal=CompileB.sourceTerminal p c := by
  obtain ⟨hc,hbytes,hbinding,hpackage⟩ := CompileB.terminal_model_returns
    (sourceInputs effects p c) p c platform std mapRow returned
  exact ⟨hc,hbytes,hbinding,hpackage,
    CompileB.terminal_model_degree (sourceInputs effects p c) p c platform,rfl⟩

/-- Any prior arbitrary seed selects exactly this same issued record. In
particular the fixed seed's zero coordinates do not select challenge values. -/
theorem source_constructor_issued (effects : SourceEffects) (p : I3.Payment32)
    (c : I1.Compilation) (i : Inputs) (ch : PublicChallenges7) :
    CompileB.issuedSourcePublic (sourceInputs effects p c) p c ch =
      CompileB.issuedSourcePublic i p c ch :=
  CompileB.issued_source_public_independent _ _ _ _ _

#print axioms source_constructor_returns
#print axioms source_constructor_issued
end PTOP.R2L.Compile
end
