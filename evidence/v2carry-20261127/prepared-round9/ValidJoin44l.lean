import ValidJoin44d
import ValidJoin44j

noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] encodeColumns42 actualSelectedPolynomial

/-- The trace agreements and base-lift premises of challenge_general_comp_zero44
are discharged for the data-map witness. ADDED public readback and genuine
copy-helper column match remain explicit; late challenges are arbitrary. -/
theorem model_comp_zero44 {E : Type} [Field E]
    (std : I2.StdRangeInclusiveContains) (mapRow : I2.StdArrayMapIdentityM31)
    (optU32 : I1.StdOptionEqU32) (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) (platform : I1.PlatformWord64)
    (base : Subfield QM31Exact) (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (shape : PTOP.TraceModelP.PublicShape pivot pub)
    (payment : Payment32) (compiled : I1.Compilation)
    (hcompile : CompileReturn32 payment compiled) (sp : DigestPublic)
    (added_public44 : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (publicOf32 payment compiled) = ok sp)
    (index : ℕ) (variant : R0P.Variant) (lambda chi : QM31Exact)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (added_genuine_columns44 : GenuineColumns44 sp c
      (encodeColumns42 (witnessAt23 pivot pub (preOf39 (canonicalEmbedding42 base) compiled)
        index variant lambda chi))) :
    CompZero31 sp c (encodeColumns42 (witnessAt23 pivot pub
      (preOf39 (canonicalEmbedding42 base) compiled) index variant lambda chi)) := by
  have ht := model_trace_agreements44 base pivot pub shape platform payment compiled hcompile index variant lambda chi
  exact challenge_general_comp_zero44 std mapRow optU32 andT andW platform payment compiled hcompile sp added_public44
    _ ht.1 ht.2 (model_trace_partial44 base pivot pub shape platform payment compiled hcompile index variant lambda chi)
    (model_trace_lift44 base pivot pub compiled index variant lambda chi) c added_genuine_columns44

#print axioms model_comp_zero44
end I3
