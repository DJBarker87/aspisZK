import R2LCompileCanonicalComplete
import RecordJoin42

noncomputable section
namespace PTOP.R2L.CompileB
open Aeneas Aeneas.Std Result ProverAspis
open PTOP.Satisfier PTOP.ComposeArithmetic22P
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

/-- This public record is read from the payment and this compiler's return. -/
def sourceSemantic (p : I3.Payment32) (c : I1.Compilation) : I3.DigestPublic :=
  Compile.semanticView (I3.publicOf32 p c)

def sourceTerminal (p : I3.Payment32) (c : I1.Compilation) :=
  I3.terminal40 (I3.terminalTransport42 base (I3.canonicalEmbedding42 base))
    (sourceSemantic p c)

/-- Specialize the existing candidate, supplying the source terminal rather
than keeping an arbitrary terminal function as environment data. -/
def terminalInputs (i : Compile.Inputs) (p : I3.Payment32) (c : I1.Compilation) : Compile.Inputs :=
  { i with terminal := sourceTerminal p c }

def terminalModel (i : Compile.Inputs) (p : I3.Payment32) (c : I1.Compilation) :=
  Compile.sourceModel (terminalInputs i p c) p c

theorem source_semantic_spec (p : I3.Payment32) (c : I1.Compilation) :
    aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (I3.publicOf32 p c) = ok (sourceSemantic p c) :=
  Compile.semantic_spec _

theorem terminal_model_terminal (i : Compile.Inputs) (p : I3.Payment32) (c : I1.Compilation) :
    (terminalModel i p c).terminal = sourceTerminal p c := rfl

/-- The existing source serializer constructor returns this terminal-specialized
candidate on every actual compile return, under only the three named rows. -/
theorem terminal_model_returns (i : Compile.Inputs) (p : I3.Payment32) (c : I1.Compilation)
    (platform : I1.PlatformWord64) (std : I2.StdRangeInclusiveContains)
    (mapRow : I2.StdArrayMapIdentityM31) (returned : I3.CompileReturn32 p c) :
    Compile.fromSource (terminalInputs i p c) p c = ok (.Ok (terminalModel i p c)) ∧
      (∃ bytes : alloc.vec.Vec U8,
        aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes
          (I3.publicOf32 p c) = ok (.Ok bytes) ∧
        (terminalModel i p c).publicInput.pubBytes = bytes.val.map Compile.modelByte) ∧
      PTOP.R2L.CompileBinding (terminalModel i p c) p c ∧
      PTOP.R2L.Package2 (terminalModel i p c) :=
  Compile.from_source_compiler_returns _ _ _ platform std mapRow returned

/-- Source terminal-polynomial component transport on all symbolic columns,
points and coordinates, including both shifted claim points. This does not
claim whole-attempt returningness or attach the remaining static source fields. -/
theorem terminal_model_component_match (i : Compile.Inputs) (p : I3.Payment32) (c : I1.Compilation) :
    I3.TerminalMatch41 base (I3.terminalTransport42 base (I3.canonicalEmbedding42 base))
      (sourceSemantic p c) (terminalModel i p c).g
      (I3.emittedChallenge42 (terminalModel i p c).g.challenge (terminalModel i p c).g.eta)
      I3.encodeColumns42 := by
  apply I3.terminal_match42_of_record
  exact Native.shift_coordinates

/-- Decode the received challenge record in its original query order. -/
def issuedSourcePublic (i : Compile.Inputs) (p : I3.Payment32) (c : I1.Compilation)
    (ch : PVSim.Causal.PublicChallenges7) :=
  challengeOf22 (terminalModel i p c).g
    (canonicalRep22 base words tower) ext (terminalModel i p c).queryPoint
    (terminalModel i p c).foldPoint ch

theorem issued_terminal_component_match (i : Compile.Inputs) (p : I3.Payment32)
    (c : I1.Compilation) (ch : PVSim.Causal.PublicChallenges7) :
    I3.TerminalMatch41 base (I3.terminalTransport42 base (I3.canonicalEmbedding42 base))
      (sourceSemantic p c) (issuedSourcePublic i p c ch)
      (I3.emittedChallenge42 (issuedSourcePublic i p c ch).challenge
        (issuedSourcePublic i p c ch).eta) I3.encodeColumns42 := by
  apply I3.terminal_match42_of_record
  exact Native.shift_coordinates

/-- The raw dynamic template operands cannot choose a different issued record. -/
theorem issued_source_public_independent (a b : Compile.Inputs) (p : I3.Payment32)
    (c : I1.Compilation) (ch : PVSim.Causal.PublicChallenges7) :
    issuedSourcePublic a p c ch = issuedSourcePublic b p c ch := by
  exact Compile.issued_template_independent a.raw b.raw _ _ _ _ ch

#print axioms source_semantic_spec
#print axioms terminal_model_terminal
#print axioms terminal_model_returns
#print axioms terminal_model_component_match
#print axioms issued_terminal_component_match
#print axioms issued_source_public_independent
end PTOP.R2L.CompileB
end
