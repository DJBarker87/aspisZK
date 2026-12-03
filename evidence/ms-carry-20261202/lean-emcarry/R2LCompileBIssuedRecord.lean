import R2LCompileBCoefficientRecord
import ComposeDegree42

noncomputable section
namespace PTOP.R2L.CompileB
open Aeneas Aeneas.Std Result ProverAspis
open PTOP.Satisfier PTOP.ComposeArithmetic22P PTOP.SpecAttemptPivot
open PTOP.AspisPrivacyCertificate50P
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

/-- Every decoded issued record has the three exact static source suppliers;
raw template operands and payment contents cannot alter them. -/
theorem issued_source_oracle_record (i : Compile.Inputs) (p : I3.Payment32)
    (c : I1.Compilation) (ch : PVSim.Causal.PublicChallenges7)
    (platform : I1.PlatformWord64) :
    I3.OraclePublicRecord42 (issuedSourcePublic i p c ch) transport.Variant.S2 := by
  apply I3.record_challenge42
  exact source_model_oracle_record (terminalInputs i p c) p c platform

/-- A terminal degree supplier for every compiler payment and issued challenge
record. The former added record bundle is supplied, not a new hypothesis.
Execution-to-issued-challenges attachment remains a separate obligation. -/
theorem issued_source_terminal_degree (i : Compile.Inputs) (p : I3.Payment32)
    (c : I1.Compilation) (ch : PVSim.Causal.PublicChallenges7)
    (platform : I1.PlatformWord64) :
    terminalDegree (terminalModel i p c).terminal (issuedSourcePublic i p c ch) := by
  exact I3.terminalDegree42_of_record base (sourceSemantic p c)
    (issuedSourcePublic i p c ch) platform transport.Variant.S2
    (issued_source_oracle_record i p c ch platform)

/-- The literal ModelData.degree interface, for the terminal-specialized
source candidate. Only PlatformWord64 remains; neither a fixture identity nor
an added public-record premise is required. Whole source execution is separate. -/
theorem terminal_model_degree (i : Compile.Inputs) (p : I3.Payment32)
    (c : I1.Compilation) (platform : I1.PlatformWord64) :
    (terminalModel i p c).degree := by
  intro pc
  exact I3.composeFinalV_degree42 (terminalModel i p c).pivot
    (terminalModel i p c).g base
    (canonicalRep22 base words tower) ext
    (terminalModel i p c).queryPoint (terminalModel i p c).foldPoint
    (withCoins50 (terminalModel i p c).s pc.2) (terminalModel i p c).store
    (sourceSemantic p c) platform transport.Variant.S2
    (source_model_oracle_record (terminalInputs i p c) p c platform)

#print axioms terminal_model_degree
#print axioms issued_source_oracle_record
#print axioms issued_source_terminal_degree
end PTOP.R2L.CompileB
end
