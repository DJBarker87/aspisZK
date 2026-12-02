import ValidJoin49af

/-! Route C generic core. `masked_comp_zero49` and `model_all_masks49` with every
use of a compile return replaced by an explicit bundle of finite bank facts at an
arbitrary compilation value. No client execution, no StdVecReserveContents,
StdArrayMapIdentityM31 or StdOptionEqU32. Retained: PlatformWord64,
StdRangeInclusiveContains, StdU16TrailingZerosAdopted16Nov. -/
noncomputable section
namespace PTOP.Satisfier.Close
open Classical Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.SpecAttempt (Public)
open I3
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
attribute [local irreducible] encodeColumns42 R0P.copyLinks actualTerminalPolynomial

/-- The finite facts about the bank words that `I2.facts_transfer28`,
`digest_cells_of_forest28` and `compile_poseidon_rows44` derive from a compile
return, stated at an arbitrary compilation value (transfer tag). -/
structure BankFacts (cc : I1.Compilation) (sp : DigestPublic) : Prop where
  nz : I2.NodeZeroRows25 cc
  sched : I2.SchedBank26 cc true
  path : I2.PathBank26 cc
  cons : absM31 (I2.bankWord9 cc 0 1014) - absM31 (I2.bankWord9 cc 1 1014) -
      absM31 (I2.bankWord9 cc 2 1014) = 0 ∧
    absM31 (I2.bankWord9 cc 0 1015) - absM31 (I2.bankWord9 cc 1 1015) - absM31 sp.fee_amount = 0
  partialRows : I2.PartialRows22 cc
  range : ∀ j, j < 3 → I2.ValueRangeRows22 cc j
  occ : OccBank27 cc true
  asset : I2.AssetBank26 cc true sp.asset_id
  digest : DigestCells27 cc sp
  variant : sp.variant = .PrivateTransfer
  poseidon : I2.PoseidonRows25 cc

theorem sem_zero_of_bank (platform : I1.PlatformWord64) (std : I2.StdRangeInclusiveContains)
    (cc : I1.Compilation) (sp : DigestPublic) (facts : BankFacts cc sp)
    (columns : QColumns) (hag23 : ColumnsAgree23 columns cc) (hagC : ColumnsAgreeCopy27 columns cc)
    (hagP : ColumnsAgreePartial23 columns cc)
    (point : Nat → Polynomial QM31Exact) (x : QM31Exact) (r : Nat) (hr : r < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r / 2 ^ (9-i)) % 2 = 0 then 0 else 1) (j : Nat) :
    (semanticPackedPolynomial sp (pointHighPolynomial point) (pointLowPolynomial point)
      (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i => point i.val)) 0)
      (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i => point i.val)) 1)
      (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i => point i.val)) 2)
      (publicDigestPolynomial sp (pointHighPolynomial point) (pointLowPolynomial point)
        (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i => point i.val)) 0)) j).eval x = 0 :=
  terminal_summands_zero27 platform std cc true sp facts.nz facts.sched facts.path facts.cons facts.range
    facts.occ sp.asset_id facts.asset facts.digest (by simp only [facts.variant, if_true]) rfl
    (fun hf => absurd hf (by simp)) columns hag23 hagC point _ _ _ x r hr hp
    (fun i hi => selected_opening_claim26 columns _ 0 (by omega) i hi)
    (fun i hi => selected_opening_claim26 columns _ 1 (by omega) i hi)
    (fun i hi => selected_opening_claim26 columns _ 2 (by omega) i hi)
    (partial_block_zero23 platform cc columns hag23 hagP facts.partialRows point _ _ _ x r hr hp
      (fun i hi => selected_opening_claim26 columns _ 0 (by omega) i hi)
      (fun i hi => selected_opening_claim26 columns _ 1 (by omega) i hi)
      (fun i hi => selected_opening_claim26 columns _ 2 (by omega) i hi)) j

attribute [local irreducible] PTOP.EarlyRows.mle PTOP.MaskValidity2.view
attribute [local irreducible] evaluatedCopyRow44 copyPolyRow
attribute [local irreducible] PTOP.ConcreteSources2Pivot.bSource2

/-- Composition vanishing at every Boolean row on arbitrary model b-masks,
from the bank facts, the two column agreements and the genuine helper. -/
theorem masked_comp_zero_of_bank {E : Type} [Field E]
    (platform : I1.PlatformWord64) (std : I2.StdRangeInclusiveContains)
    (trailing : StdU16TrailingZerosAdopted16Nov) (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (PTOP.ComposeArithmetic22P.SemanticChallenges22 QM31Exact) 10 64 22)
    (base : Subfield QM31Exact) (shape : PTOP.TraceReadsP.TerminalShape pivot pub)
    (added_shift : PublicShiftOn10_45 pub.shift) (T : Columns QM31Exact 10)
    (cc : I1.Compilation) (sp : DigestPublic) (facts : BankFacts cc sp)
    (variant : R0P.Variant) (hvariant : copyVariantModel sp.variant = copyVariantOf48 variant)
    (agree_value : ColumnsAgree23 (encodeColumns42 T) cc)
    (agree_copy : ColumnsAgreeCopy27 (encodeColumns42 T) cc)
    (agree_partial : ColumnsAgreePartial23 (encodeColumns42 T) cc)
    (bmask : PTOP.LinkModelPivot.BIndependent pivot pub base (PTOP.TraceModelP.elig pivot pub))
    (c : aspis_core.state_only_prefix.r0.Challenges) (hlam : CanonQM31 c.lambda)
    (genuine : GenuineColumns44 sp c (encodeColumns42 T)) :
    CompZero31 sp c (encodeColumns42 (T + PTOP.ConcreteSources2Pivot.bSource2 pivot pub base
      (PTOP.TraceModelP.elig pivot pub) (PTOP.TraceModelP.depR pivot pub) bmask)) := by
  let columns := encodeColumns42 (T + PTOP.ConcreteSources2Pivot.bSource2 pivot pub base
      (PTOP.TraceModelP.elig pivot pub) (PTOP.TraceModelP.depR pivot pub) bmask)
  have hag := masked_trace_agreements49 pivot pub base shape.toSelectedShape.toPublicShape T cc
    agree_value agree_copy bmask
  intro r hr point x hp
  unfold completeCompositionPolynomial assembledCompositionPolynomial
  apply comp_zero31
  · exact masked_copy_zero49 platform trailing pivot pub base shape added_shift T bmask sp
      variant hvariant c hlam genuine point ⟨r,hr⟩ x hp
  · intro j _
    exact sem_zero_of_bank platform std cc sp facts columns hag.1 hag.2
      (masked_trace_partial49 pivot pub base shape.toSelectedShape.toPublicShape T cc agree_partial bmask)
      point x r hr hp j
  · intro j hj
    exact composition_poseidon_arbitrary49 cc facts.poseidon columns
      (columns_agree_poseidon_of_copy27 columns cc hag.2) point x r hr hp j hj

/-- `model_all_masks49` without a compile return: for every pair of masks the
terminal cube of the source columns is zero. -/
theorem all_masks_of_bank {E A : Type} [Field E] [AddCommGroup A]
    (platform : I1.PlatformWord64) (std : I2.StdRangeInclusiveContains)
    (trailing : StdU16TrailingZerosAdopted16Nov) (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (PTOP.ComposeArithmetic22P.SemanticChallenges22 QM31Exact) 10 64 22)
    (base : Subfield QM31Exact) (shape : PTOP.TraceReadsP.TerminalShape pivot pub)
    (hpivot : pivot ∉ pub.inactive) (added_shift : PublicShiftOn10_45 pub.shift)
    (aSource : A →+ Columns QM31Exact 10) (T : Columns QM31Exact 10)
    (cc : I1.Compilation) (sp : DigestPublic) (facts : BankFacts cc sp)
    (variant : R0P.Variant) (hvariant : copyVariantModel sp.variant = copyVariantOf48 variant)
    (agree_value : ColumnsAgree23 (encodeColumns42 T) cc)
    (agree_copy : ColumnsAgreeCopy27 (encodeColumns42 T) cc)
    (agree_partial : ColumnsAgreePartial23 (encodeColumns42 T) cc)
    (balance : ∀ i, inactiveLAt pivot pub.inactive (T (uLane i)) = 0)
    (c : aspis_core.state_only_prefix.r0.Challenges) (hlam : CanonQM31 c.lambda)
    (match_terminal : TerminalMatchOn10_45 base (terminalTransport42 base (canonicalEmbedding42 base))
      sp pub c encodeColumns42)
    (genuine : GenuineColumns44 sp c (encodeColumns42 T))
    (sums : LaneSums31 (encodeColumns42 T)) :
    PTOP.SpecAttemptPivot.boundaryValid pivot aSource
      (PTOP.ConcreteSources2Pivot.bSource2 pivot pub base (PTOP.TraceModelP.elig pivot pub)
        (PTOP.TraceModelP.depR pivot pub))
      (terminal40 (terminalTransport42 base (canonicalEmbedding42 base)) sp) pub T := by
  intro a b
  let bSource := PTOP.ConcreteSources2Pivot.bSource2 pivot pub base
      (PTOP.TraceModelP.elig pivot pub) (PTOP.TraceModelP.depR pivot pub)
  have hbal := (PTOP.TraceReadsP.source_fields pivot pub base shape.toSelectedShape hpivot).1
  have hv : (fun x => (traceClaims (row25 (extraCoefficients pub.order pub.first) pub.shift x
      (sourceColumns pivot pub.inactive aSource bSource T a b))).1) =
      (fun x => PTOP.MaskValidity2.view pub.shift (T+bSource b) x) := by
    funext x
    rw [claims_view44]
    exact PTOP.MaskValidity2Pivot.source_view pivot pub.inactive aSource bSource T balance hbal
      pub.shift a b x
  have hz := model_terminal_cube_zero49 base sp pub platform trailing c match_terminal (T+bSource b)
    (masked_comp_zero_of_bank platform std trailing pivot pub base shape added_shift T cc sp facts
      variant hvariant agree_value agree_copy agree_partial b c hlam genuine)
    (encoded_lane_sums_add49 T (bSource b) sums (mask_lane_sums49 pivot pub base shape hpivot b))
  apply Eq.trans _ hz
  apply congrArg (cube 10)
  funext x
  exact congrArg (fun U => terminal40 (terminalTransport42 base (canonicalEmbedding42 base)) sp U x pub.challenge)
    (congrFun hv x)

#print axioms sem_zero_of_bank
#print axioms masked_comp_zero_of_bank
#print axioms all_masks_of_bank
end PTOP.Satisfier.Close
end
