import R2LInterfaces
import SatNativeDegree

noncomputable section
namespace PTOP.R2L.AttemptSum
open Aeneas Aeneas.Std ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeInstance42P
open PTOP.ComposeReadback50P PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PVSim.Causal PVSim.Prelude
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- The degree interface under the explicit terminal, weight and shift bindings.
The canonical line supplier removes platform and coefficient-encoding premises;
none of the retained bindings is inferred from CompileReturn32. -/
theorem degree_of_terminal_binding {E : Type} [Field E]
    (m : ModelData QM31Exact E) (sp : I3.DigestPublic)
    (ht : m.terminal = I3.terminal40 (I3.terminalTransport42 m.base (I3.canonicalEmbedding42 m.base)) sp)
    (hw : I3.PublicWeightsOnPoints42 m.g.w)
    (hs : I3.PublicShiftCoordinates42 m.g.shift) : m.degree := by
  intro pc c _
  rw [ht]
  exact PTOP.Satisfier.degree_platform_free m.base sp
    (issued42 m.g (canonicalRep22 m.base m.words m.tower) m.ext m.queryPoint m.foldPoint
      (withCoins50 m.s pc.2) m.store c) hw hs

/-- Degree for arbitrary arithmetic columns, not only well-formed parsed material. -/
theorem arithmetic_degree_of_terminal_binding {E : Type} [Field E]
    (g : PTOP.SpecAttempt.Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (base : Subfield QM31Exact) (rep : _root_.Equiv Q4 QM31Exact) (sp : I3.DigestPublic)
    (hw : I3.PublicWeightsOnPoints42 g.w) (hs : I3.PublicShiftCoordinates42 g.shift)
    (z : ArithmeticColumns23 QM31Exact) (alpha : Fin 10 → QM31Exact) :
    Degree27 10 alpha
      (oracle23 g rep (I3.terminal40 (I3.terminalTransport42 base (I3.canonicalEmbedding42 base)) sp) z) := by
  let pub : PTOP.SpecAttempt.Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22 :=
    { g with
      alpha := alpha
      challenge := semanticChallenges22 rep z.2
      eta := rep (z.2.later.getD 12 PVSim.Semantic.zero) }
  exact (PTOP.Satisfier.degree_platform_free base sp pub hw hs) z.1

/-- All-material Package5 interface, including parse defaults. The three source
record bindings are retained explicitly, rather than packaged as discharged. -/
theorem material_degree_of_terminal_binding {E : Type} [Field E]
    (m : ModelData QM31Exact E) (sp : I3.DigestPublic)
    (ht : m.terminal = I3.terminal40 (I3.terminalTransport42 m.base (I3.canonicalEmbedding42 m.base)) sp)
    (hw : I3.PublicWeightsOnPoints42 m.g.w)
    (hs : I3.PublicShiftCoordinates42 m.g.shift) : m.material_degree_added := by
  intro mat alpha
  rw [ht]
  exact arithmetic_degree_of_terminal_binding m.g m.base
    (canonicalRep22 m.base m.words m.tower) sp hw hs _ alpha

#print axioms degree_of_terminal_binding
#print axioms arithmetic_degree_of_terminal_binding
#print axioms material_degree_of_terminal_binding
end PTOP.R2L.AttemptSum
