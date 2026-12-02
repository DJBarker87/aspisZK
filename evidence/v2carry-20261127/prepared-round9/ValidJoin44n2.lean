import ValidJoin44n
import ValidJoin44m

noncomputable section
namespace I3
open AspisV8R15.ExactTowerBase
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.TypedSpecPivot PTOP.SpecAttemptPivot
open PTOP.ComposeArithmetic22P PTOP.ComposeInstance42P PTOP.ComposeStop45P PTOP.ComposeStopV
open PTOP.SpecAttempt (Public)
open PVSim.Causal PVSim.Prelude
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

attribute [local irreducible] terminal40 encodeColumns42

/-- Conditional assembly only: ADDED ModelCopyJoin44 remains unresolved.
No statement here discharges that source/model obligation. -/
theorem valid_covered44 {E C D : Type} [Field E]
    (std : I2.StdRangeInclusiveContains) (mapRow : I2.StdArrayMapIdentityM31)
    (optU32 : I1.StdOptionEqU32) (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) (trailing : StdU16TrailingZerosAdopted16Nov)
    (platform : I1.PlatformWord64)
    (pivot : Fin 10 → Bool) (g : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (base : Subfield QM31Exact) (rep : _root_.Equiv Q4 QM31Exact) (ext : _root_.Equiv E5 E)
    (payment : Payment32) (compiled : I1.Compilation) (index : ℕ) (variant : R0P.Variant)
    (queryPoint : Nat → QM31Exact × QM31Exact) (foldPoint : Nat → E × E)
    (s : CallInputs21 C D) (store : Store)
    (sp : DigestPublic)
    (shape : PTOP.TraceReadsP.TerminalShape pivot g)
    (added_public44 : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (publicOf32 payment compiled) = Aeneas.Std.Result.ok sp)
    (added_shift44 : PublicShiftCoordinates42 g.shift)
    (added_copy_join44 : ModelCopyJoin44 pivot g base rep ext payment compiled index variant
      queryPoint foldPoint s store sp) :
    ValidCovered44 pivot g base rep ext payment compiled index variant queryPoint foldPoint s store sp := by
  intro hcompile tc hcov hclear hp
  have hcopy := added_copy_join44 hcompile tc hcov hclear hp
  have hshape := issued_terminal_shape44 pivot g shape rep ext queryPoint foldPoint s store tc
  have hpivot : pivot ∉ (issued42 g rep ext queryPoint foldPoint s store tc).inactive := by
    rcases hp with ⟨_, _, _, hgeo, _⟩
    exact hgeo.1
  have hshift : PublicShiftCoordinates42
      (issued42 g rep ext queryPoint foldPoint s store tc).shift := added_shift44
  have hw := issued_witness44 pivot g rep ext (preOf39 (canonicalEmbedding42 base) compiled)
    index variant queryPoint foldPoint s store tc
  rw [hw] at hcopy
  rw [hw]
  exact model_zero_mask44 std mapRow optU32 andT andW trailing platform base pivot
    (issued42 g rep ext queryPoint foldPoint s store tc) hshape hpivot payment compiled hcompile
    sp added_public44 index variant
    (issued42 g rep ext queryPoint foldPoint s store tc).challenge.lambda
    (issued42 g rep ext queryPoint foldPoint s store tc).challenge.chi
    (PTOP.ConcreteSources.aSource base 10)
    (PTOP.ConcreteSources2Pivot.bSource2 pivot g base (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g))
    hshift hcopy.1 hcopy.2

#print axioms valid_covered44
end I3
