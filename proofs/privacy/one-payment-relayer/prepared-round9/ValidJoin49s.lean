import ValidJoin49r2
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] actualTerminalPolynomial terminal40 encodeColumns42
attribute [local irreducible] completeCompositionPolynomial actualSelectedPolynomial colCell23

/-- Conditional covered-clear core. Only the ADDED public correspondence,
shift coordinates, genuine copy-helper readback and helper sums remain, in
addition to the named adopted std rows, platform, compile return and shape.
MaskNoninterference43 is neither a premise nor used in this reduction. -/
theorem model_zero_mask49 {E A B : Type} [Field E] [AddCommGroup A] [AddCommGroup B]
    (std : I2.StdRangeInclusiveContains) (mapRow : I2.StdArrayMapIdentityM31)
    (optU32 : I1.StdOptionEqU32) (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) (trailing : StdU16TrailingZerosAdopted16Nov)
    (platform : I1.PlatformWord64) (base : Subfield QM31Exact) (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (shape : PTOP.TraceReadsP.TerminalShape pivot pub) (hpivot : pivot ∉ pub.inactive)
    (payment : Payment32) (compiled : I1.Compilation) (hcompile : CompileReturn32 payment compiled)
    (sp : DigestPublic)
    (added_public49 : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (publicOf32 payment compiled) = ok sp)
    (index : ℕ) (variant : R0P.Variant) (lambda chi : QM31Exact)
    (aSource : A →+ Columns QM31Exact 10) (bSource : B →+ Columns QM31Exact 10)
    (added_shift49 : PublicShiftOn10_45 pub.shift)
    (added_genuine_columns49 : GenuineColumns44 sp (emittedChallenge42 pub.challenge pub.eta)
      (encodeColumns42 (witnessAt23 pivot pub (preOf39 (canonicalEmbedding42 base) compiled) index variant lambda chi)))
    (added_helper_sums49 : LaneSums31
      (encodeColumns42 (witnessAt23 pivot pub (preOf39 (canonicalEmbedding42 base) compiled) index variant lambda chi))) :
    cube 10 (fun x => terminal40 (terminalTransport42 base (canonicalEmbedding42 base)) sp
      ((traceClaims (row25 (extraCoefficients pub.order pub.first) pub.shift x
        (sourceColumns pivot pub.inactive aSource bSource
          (witnessAt23 pivot pub (preOf39 (canonicalEmbedding42 base) compiled) index variant lambda chi) 0 0))).1)
      x pub.challenge) = 0 := by
  rw [zero_mask_witness44 pivot pub aSource bSource _ shape hpivot]
  have hm := terminal_match_on10_45 base (terminalTransport42 base (canonicalEmbedding42 base)) sp pub
    (emittedChallenge42 pub.challenge pub.eta) encodeColumns42
    (terminalChallenge42_canonical base (canonicalEmbedding42 base) pub)
    (terminalClaims45_of_shift pub added_shift49)
  exact model_terminal_cube_zero49 base sp pub platform trailing
    (emittedChallenge42 pub.challenge pub.eta) hm _
    (model_comp_zero44 std mapRow optU32 andT andW platform base pivot pub shape.toSelectedShape.toPublicShape
      payment compiled hcompile sp added_public49 index variant lambda chi _ added_genuine_columns49)
    added_helper_sums49

#print axioms model_zero_mask49
end I3
