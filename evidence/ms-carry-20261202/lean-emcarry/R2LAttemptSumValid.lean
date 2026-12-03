import R2LInterfaces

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

/-- The literal all-coin Package5 validity interface. The six adopted library
rows, successful compile, compiler-to-model binding, native semantic-public
execution, terminal equation and length-ten shift are ALL retained. -/
theorem valid_of_compilation_binding {E : Type} [Field E]
    (m : ModelData QM31Exact E) (payment : I3.Payment32) (compiled : I1.Compilation)
    (std : I2.StdRangeInclusiveContains) (contents : I2.StdVecReserveContents)
    (mapRow : I2.StdArrayMapIdentityM31) (optU32 : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov) (platform : I1.PlatformWord64)
    (hc : I3.CompileReturn32 payment compiled) (hb : CompileBinding m payment compiled)
    (sp : I3.DigestPublic)
    (ht : m.terminal = I3.terminal40 (I3.terminalTransport42 m.base (I3.canonicalEmbedding42 m.base)) sp)
    (hpub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (I3.publicOf32 payment compiled) = Result.ok sp)
    (hshift : I3.PublicShiftOn10_45 m.g.shift) : m.valid := by
  rcases hb with ⟨hpre,hindex,hvariant⟩
  unfold ModelData.valid
  dsimp only
  rw [ht,hpre,hindex,hvariant]
  intro pc
  exact I3.validCov_join49_literal std contents mapRow optU32 andT andW trailing platform
    m.pivot m.g m.base (canonicalRep22 m.base m.words m.tower) m.ext payment compiled
    m.queryPoint m.foldPoint (withCoins50 m.s pc.2) m.store sp m.terminalShape hpub hshift hc

#print axioms valid_of_compilation_binding
end PTOP.R2L.AttemptSum
