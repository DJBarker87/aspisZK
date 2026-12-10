import R2LMaterialBoundary
import SatCubeEquation

noncomputable section
namespace PTOP.R2L.Material
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PVSim.Causal
open I3
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

/-- Replacing only challenges leaves the public trace geometry unchanged. -/
def challengePublic {E : Type} [Field E] (m : ModelData QM31Exact E)
    (ch : SemanticChallenges22 QM31Exact) := { m.g with challenge := ch }

theorem challenge_shape {E : Type} [Field E] (m : ModelData QM31Exact E)
    (ch : SemanticChallenges22 QM31Exact) :
    PTOP.TraceReadsP.TerminalShape m.pivot (challengePublic m ch) :=
  ⟨⟨⟨m.terminalShape.toSelectedShape.toPublicShape.lastInactive⟩,
    m.terminalShape.toSelectedShape.shiftedPoint⟩, m.terminalShape.inactiveCopy⟩

/-- Challenge replacement changes neither trace overwrite nor mask source. -/
theorem challenge_witness {E : Type} [Field E] (m : ModelData QM31Exact E)
    (ch : SemanticChallenges22 QM31Exact) (pre : Columns QM31Exact 10)
    (index : Nat) (variant : R0P.Variant) (lambda chi : QM31Exact) :
    witnessAt23 m.pivot (challengePublic m ch) pre index variant lambda chi =
      witnessAt23 m.pivot m.g pre index variant lambda chi := by
  rfl

theorem challenge_bSource {E : Type} [Field E] (m : ModelData QM31Exact E)
    (ch : SemanticChallenges22 QM31Exact) :
    PTOP.ConcreteSources2Pivot.bSource2 m.pivot (challengePublic m ch) m.base
      (PTOP.TraceModelP.elig m.pivot (challengePublic m ch))
      (PTOP.TraceModelP.depR m.pivot (challengePublic m ch)) =
    PTOP.ConcreteSources2Pivot.bSource2 m.pivot m.g m.base
      (PTOP.TraceModelP.elig m.pivot m.g) (PTOP.TraceModelP.depR m.pivot m.g) := by
  rfl

/-- Exact fourth Package4 field, at every material and every clear helper.
The source public equation, shift chart and terminal binding are retained. -/
theorem material_cube_clear {E : Type} [Field E] (m : ModelData QM31Exact E)
    (contents : I2.StdVecTryReserveExactContents)
    (trailing : StdU16TrailingZerosAdopted16Nov) (platform : I1.PlatformWord64)
    (payment : Payment32) (compiled : I1.Compilation) (hcompile : CompileReturn32 payment compiled)
    (binding : CompileBinding m payment compiled) (sp : DigestPublic)
    (public_eq : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (publicOf32 payment compiled) = ok sp)
    (shift : PublicShiftOn10_45 m.g.shift)
    (terminal_eq : m.terminal = terminal40 (terminalTransport42 m.base (canonicalEmbedding42 m.base)) sp) :
    m.material_cube_clear_added := by
  intro mat z clear
  let rep := canonicalRep22 m.base m.words m.tower
  let pub := challengePublic m (semanticChallenges22 rep z.2)
  have hc : helperClear23 (preOf39 (canonicalEmbedding42 m.base) compiled)
      (indexOf47 compiled) (modelVariantOf48 payment) pub.challenge.lambda pub.challenge.chi := by
    simpa only [pub, challengePublic, semanticChallenges22, binding.1, binding.2.1, binding.2.2]
      using clear
  have boundary := boundary_compiled contents trailing platform m.base m.pivot pub
    (challenge_shape m _) m.hfacts.pv_notin shift payment compiled hcompile sp public_eq hc
  let p := readyPair23 m.pivot m.g m.base
    (PTOP.ComposeArithmetic25P.layout25 m.pivot m.g m.terminalShape.toSelectedShape.toPublicShape
      m.hfacts.pv_notin (PTOP.ComposeFinal53.countShape_of_family m.pivot m.g m.hfacts m.hcode)) m.words m.tower (restrictMaterial21 mat).ready
  have hz := boundary p.1 p.2
  dsimp only [pub] at hz
  rw [challenge_bSource, challenge_witness] at hz
  have hz' : cube 10 (fun x => (terminal40 (terminalTransport42 m.base (canonicalEmbedding42 m.base)) sp)
      ((traceClaims (row25 (extraCoefficients m.g.order m.g.first) m.g.shift x z.1)).1) x
        (semanticChallenges22 rep z.2)) = 0 := by
    simpa only [pub, challenge_bSource, challenge_witness, challengePublic, semanticChallenges22, z, arithmeticColumns23, columnsAt23, rep,
      binding.1, binding.2.1, binding.2.2, p] using hz
  change row14 m.g.w (extraCoefficients m.g.order m.g.first) z.1 =
    cube 10 (oracle m.g.w (extraCoefficients m.g.order m.g.first) m.g.shift m.terminal
      (semanticChallenges22 rep z.2) (rep (z.2.later.getD 12 PVSim.Semantic.zero)) z.1)
  rw [terminal_eq, PTOP.Satisfier.CubeEquation.oracle_cube, hz', mul_zero, add_zero]

/-- Package4 assembly after the explicit compiler/public/terminal bindings.
This is the mathematical material contract, not a whole emitted-prefix equation. -/
theorem package4 {E : Type} [Field E] (m : ModelData QM31Exact E)
    (contents : I2.StdVecTryReserveExactContents)
    (trailing : StdU16TrailingZerosAdopted16Nov) (platform : I1.PlatformWord64)
    (payment : Payment32) (compiled : I1.Compilation) (hcompile : CompileReturn32 payment compiled)
    (binding : CompileBinding m payment compiled) (sp : DigestPublic)
    (public_eq : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (publicOf32 payment compiled) = ok sp)
    (shift : PublicShiftOn10_45 m.g.shift)
    (terminal_eq : m.terminal = terminal40 (terminalTransport42 m.base (canonicalEmbedding42 m.base)) sp) :
    Package4 m :=
  ⟨helper_balance m contents platform payment compiled hcompile binding sp public_eq,
   material_cube_clear m contents trailing platform payment compiled hcompile binding sp
     public_eq shift terminal_eq,
   padding_support m, padding_total m⟩

/-- Unconditional material cube identity at EVERY material (no `helperClear23` guard)
under the muted copy residual. -/
theorem material_cube_total {E : Type} [Field E] (m : ModelData QM31Exact E)
    (trailing : StdU16TrailingZerosAdopted16Nov) (platform : I1.PlatformWord64)
    (payment : Payment32) (compiled : I1.Compilation) (hcompile : CompileReturn32 payment compiled)
    (binding : CompileBinding m payment compiled) (sp : DigestPublic)
    (public_eq : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (publicOf32 payment compiled) = ok sp)
    (shift : PublicShiftOn10_45 m.g.shift)
    (terminal_eq : m.terminal = terminal40 (terminalTransport42 m.base (canonicalEmbedding42 m.base)) sp) :
    ∀ mat : Material4,
      let z := arithmeticColumns23 m.pivot m.g m.base
        (PTOP.ComposeArithmetic25P.layout25 m.pivot m.g m.terminalShape.toSelectedShape.toPublicShape
          m.hfacts.pv_notin (PTOP.ComposeFinal53.countShape_of_family m.pivot m.g m.hfacts m.hcode))
        m.words m.tower (canonicalRep22 m.base m.words m.tower) m.pre m.index m.variant
        (restrictMaterial21 mat)
      row14 m.g.w (LateRowsPivot.extraCoefficients m.g.order m.g.first) z.1 =
        cube 10 (oracle23 m.g (canonicalRep22 m.base m.words m.tower) m.terminal z) := by
  intro mat
  let rep := canonicalRep22 m.base m.words m.tower
  let pub := challengePublic m (semanticChallenges22 rep
    (arithmeticColumns23 m.pivot m.g m.base
      (PTOP.ComposeArithmetic25P.layout25 m.pivot m.g m.terminalShape.toSelectedShape.toPublicShape
        m.hfacts.pv_notin (PTOP.ComposeFinal53.countShape_of_family m.pivot m.g m.hfacts m.hcode))
      m.words m.tower rep m.pre m.index m.variant (restrictMaterial21 mat)).2)
  have boundary := boundary_compiled_total trailing platform m.base m.pivot pub
    (challenge_shape m _) m.hfacts.pv_notin shift payment compiled hcompile sp public_eq
  let p := readyPair23 m.pivot m.g m.base
    (PTOP.ComposeArithmetic25P.layout25 m.pivot m.g m.terminalShape.toSelectedShape.toPublicShape
      m.hfacts.pv_notin (PTOP.ComposeFinal53.countShape_of_family m.pivot m.g m.hfacts m.hcode)) m.words m.tower (restrictMaterial21 mat).ready
  have hz := boundary p.1 p.2
  dsimp only [pub] at hz
  rw [challenge_bSource, challenge_witness] at hz
  let z := arithmeticColumns23 m.pivot m.g m.base
    (PTOP.ComposeArithmetic25P.layout25 m.pivot m.g m.terminalShape.toSelectedShape.toPublicShape
      m.hfacts.pv_notin (PTOP.ComposeFinal53.countShape_of_family m.pivot m.g m.hfacts m.hcode))
    m.words m.tower rep m.pre m.index m.variant (restrictMaterial21 mat)
  have hz' : cube 10 (fun x => (terminal40 (terminalTransport42 m.base (canonicalEmbedding42 m.base)) sp)
      ((traceClaims (row25 (extraCoefficients m.g.order m.g.first) m.g.shift x z.1)).1) x
        (semanticChallenges22 rep z.2)) = 0 := by
    simpa only [pub, challenge_bSource, challenge_witness, challengePublic, semanticChallenges22, z, arithmeticColumns23, columnsAt23, rep,
      binding.1, binding.2.1, binding.2.2, p] using hz
  change row14 m.g.w (extraCoefficients m.g.order m.g.first) z.1 =
    cube 10 (oracle m.g.w (extraCoefficients m.g.order m.g.first) m.g.shift m.terminal
      (semanticChallenges22 rep z.2) (rep (z.2.later.getD 12 PVSim.Semantic.zero)) z.1)
  rw [terminal_eq, PTOP.Satisfier.CubeEquation.oracle_cube, hz', mul_zero, add_zero]

#print axioms challenge_shape
#print axioms challenge_witness
#print axioms challenge_bSource
#print axioms material_cube_clear
#print axioms material_cube_total
#print axioms package4
end PTOP.R2L.Material
end
