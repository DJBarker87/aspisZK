import ValidJoin49af
noncomputable section
namespace I3
open AspisV8R15.ExactTowerBase
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.TypedSpecPivot PTOP.SpecAttemptPivot
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeInstance42P PTOP.ComposeStop45P PTOP.ComposeStopV
open PTOP.SpecAttempt (Public)
open PVSim.Causal PVSim.Prelude
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

attribute [local irreducible] terminal40 encodeColumns42

attribute [local irreducible] PTOP.EarlyRows.mle PTOP.MaskValidity2.view
attribute [local irreducible] evaluatedCopyRow44 copyPolyRow

/-- Covered-clear all-mask validity at the exact composition consumer.
ADDED native public correspondence, length-ten shift and registry success
are retained explicitly; the copy join and all-mask step are discharged. -/
theorem validCov_join49 {E C D : Type} [Field E]
    (std : I2.StdRangeInclusiveContains) (contents : I2.StdVecReserveContents) (mapRow : I2.StdArrayMapIdentityM31)
    (optU32 : I1.StdOptionEqU32) (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) (trailing : StdU16TrailingZerosAdopted16Nov)
    (platform : I1.PlatformWord64)
    (pivot : Fin 10 → Bool) (g : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (base : Subfield QM31Exact) (rep : _root_.Equiv Q4 QM31Exact) (ext : _root_.Equiv E5 E)
    (payment : Payment32) (compiled : I1.Compilation)
    (queryPoint : Nat → QM31Exact × QM31Exact) (foldPoint : Nat → E × E)
    (s : CallInputs21 C D) (store : Store)
    (sp : DigestPublic)
    (shape : PTOP.TraceReadsP.TerminalShape pivot g)
    (added_public49 : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (publicOf32 payment compiled) = Aeneas.Std.Result.ok sp)
    (added_shift49 : PublicShiftOn10_45 g.shift)
    (R : Aeneas.Std.alloc.vec.Vec CLink)
    (added_registry_success49 : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.build_pool_v1_pair_forest_copy_registry_v1 =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok R)) :
    ValidCovTarget46 pivot g base rep ext payment compiled (indexOf47 compiled) (modelVariantOf48 payment) queryPoint foldPoint s store sp := by
  intro hcompile tc hcov hclear hp
  let pub := issued42 g rep ext queryPoint foldPoint s store tc
  let T := witnessAt23 pivot pub (preOf39 (canonicalEmbedding42 base) compiled)
    (indexOf47 compiled) (modelVariantOf48 payment) pub.challenge.lambda pub.challenge.chi
  let c := emittedChallenge42 pub.challenge pub.eta
  have hcopy := model_copy_join49 std contents mapRow platform pivot g base rep ext payment compiled
    queryPoint foldPoint s store sp shape added_public49 R added_registry_success49 hcompile tc hcov hclear hp
  have hshape := issued_terminal_shape44 pivot g shape rep ext queryPoint foldPoint s store tc
  have hpivot : pivot ∉ pub.inactive := by
    rcases hp with ⟨_, _, _, hgeo, _⟩
    exact hgeo.1
  have hshift : PublicShiftOn10_45 pub.shift := added_shift49
  have hw := issued_witness44 pivot g rep ext (preOf39 (canonicalEmbedding42 base) compiled)
    (indexOf47 compiled) (modelVariantOf48 payment) queryPoint foldPoint s store tc
  rw [hw] at hcopy
  rw [hw]
  have hag := model_trace_agreements44 base pivot pub hshape.toSelectedShape.toPublicShape platform
    payment compiled hcompile (indexOf47 compiled) (modelVariantOf48 payment) pub.challenge.lambda pub.challenge.chi
  exact model_all_masks49 std mapRow optU32 andT andW trailing platform pivot pub base hshape hpivot hshift
    (PTOP.ConcreteSources.aSource base 10) T payment compiled hcompile sp added_public49 hag.1 hag.2
    (model_trace_partial44 base pivot pub hshape.toSelectedShape.toPublicShape platform
      payment compiled hcompile (indexOf47 compiled) (modelVariantOf48 payment) pub.challenge.lambda pub.challenge.chi)
    (witness_at_balanced43 pivot pub hshape hpivot _ (indexOf47 compiled) (modelVariantOf48 payment)
      pub.challenge.lambda pub.challenge.chi)
    c (emitted_rep_canonical49 _)
    (terminal_match_on10_45 base (terminalTransport42 base (canonicalEmbedding42 base)) sp pub c encodeColumns42
      (terminalChallenge42_canonical base (canonicalEmbedding42 base) pub)
      (terminalClaims45_of_shift pub hshift)) hcopy.1 hcopy.2

#print axioms validCov_join49
#check @validCov_join49
end I3
