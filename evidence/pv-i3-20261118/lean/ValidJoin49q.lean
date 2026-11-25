import ValidJoin49p
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.TypedSpecPivot PTOP.SpecAttemptPivot
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeInstance42P PTOP.ComposeStop45P PTOP.ComposeStopV
open PTOP.SpecAttempt (Public)
open PVSim.Causal PVSim.Prelude
open I2 aspis_statement.pool_v1.pair_forest_trace
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
attribute [local irreducible] encodeColumns42

/-- Concrete inhabitant of the copy-join conjunction at the fixed index and
payment variant. ADDED public correspondence and registry-constructor
success are explicit; no added_copy_join44 is retained. -/
theorem model_copy_join49 {E C D : Type} [Field E]
    (std : StdRangeInclusiveContains) (contents : StdVecReserveContents) (mapRow : StdArrayMapIdentityM31)
    (platform : I1.PlatformWord64)
    (pivot : Fin 10 → Bool) (g : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (base : Subfield QM31Exact) (rep : _root_.Equiv Q4 QM31Exact) (ext : _root_.Equiv E5 E)
    (payment : Payment32) (compiled : I1.Compilation)
    (queryPoint : Nat → QM31Exact × QM31Exact) (foldPoint : Nat → E × E)
    (s : CallInputs21 C D) (store : Store) (sp : DigestPublic)
    (shape : PTOP.TraceReadsP.TerminalShape pivot g)
    (added_public49 : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (publicOf32 payment compiled) = ok sp)
    (R : alloc.vec.Vec CLink)
    (added_registry_success49 : build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok R)) :
    ModelCopyJoin44 pivot g base rep ext payment compiled (indexOf47 compiled) (modelVariantOf48 payment)
      queryPoint foldPoint s store sp := by
  intro hcompile tc hcov hclear hp
  let pub := issued42 g rep ext queryPoint foldPoint s store tc
  let pre := preOf39 (canonicalEmbedding42 base) compiled
  let c := emittedChallenge42 pub.challenge pub.eta
  have hshape := issued_terminal_shape44 pivot g shape rep ext queryPoint foldPoint s store tc
  have hc : helperClear23 pre (indexOf47 compiled) (modelVariantOf48 payment)
      pub.challenge.lambda pub.challenge.chi := by
    exact Classical.not_not.mp hclear
  have hcn : helperClear23 pre (indexOf47 compiled) (modelVariantOf48 payment)
      (absQM31 c.lambda) (absQM31 c.chi) := by
    simpa only [c, emittedChallenge42, abs_emittedRep42] using hc
  have hlam : CanonQM31 c.lambda := emitted_rep_canonical49 _
  have hpar := public_copy_parameters49 payment compiled sp added_public49
  have hg := genuine_columns49 platform pivot pub hshape.toSelectedShape.toPublicShape pre
    compiled.public_statement.live_snapshot.next_pair_index (modelVariantOf48 payment) sp hpar.1 hpar.2 c hlam hcn
  have hs := model_helper_sums49 std contents mapRow platform base pivot pub hshape.toSelectedShape.toPublicShape
    payment compiled hcompile sp added_public49 R added_registry_success49 c hlam hcn
  rw [issued_witness44]
  constructor
  · simpa only [c, pub, pre, indexOf47, emittedChallenge42, abs_emittedRep42] using hg
  · simpa only [c, pub, pre, indexOf47, emittedChallenge42, abs_emittedRep42] using hs

#print axioms model_copy_join49
end I3
