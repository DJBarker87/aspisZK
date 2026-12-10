import ValidJoin49k
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.ComposeArithmetic23P
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
attribute [local irreducible] R0P.copyLinks encodeColumns42 actualSelectedPolynomial claimAtPolynomial

/-- Full genuine-column readback for the encoded model witness. ADDED
index/variant are local public binding equations; no copy join is assumed. -/
theorem genuine_columns49 {E : Type} [Field E] (platform : I1.PlatformWord64)
    (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (PTOP.ComposeArithmetic22P.SemanticChallenges22 QM31Exact) 10 64 22)
    (shape : PTOP.TraceModelP.PublicShape pivot pub) (pre : Columns QM31Exact 10)
    (append : U64) (variant : R0P.Variant) (sp : DigestPublic)
    (added_index49 : sp.transition.live_snapshot.next_pair_index = append)
    (added_variant49 : copyVariantModel sp.variant = copyVariantOf48 variant)
    (c : aspis_core.state_only_prefix.r0.Challenges) (hlam : CanonQM31 c.lambda)
    (clear : helperClear23 pre append.val variant (absQM31 c.lambda) (absQM31 c.chi)) :
    GenuineColumns44 sp c
      (encodeColumns42 (witnessAt23 pivot pub pre append.val variant (absQM31 c.lambda) (absQM31 c.chi))) := by
  intro r hr point x hp
  let b : Fin 1024 := ⟨r,hr⟩
  let opening := selectedOpeningPolynomial
    (actualSelectedPolynomial (encodeColumns42 (witnessAt23 pivot pub pre append.val variant
      (absQM31 c.lambda) (absQM31 c.chi))) (fun i => point i.val)) 0
  have hread :
      let row := fun s i => (copyPolyRow (copyFoldPolynomial (pointHighPolynomial point)
        (pointLowPolynomial point) (compressedPatternPolynomial c.lambda opening)
        append (copyVariantOf48 variant) 136) s i).eval x
      rowClear44 (absQM31 c.chi) row ∧
        PTOP.TraceValidityP.helperR pre append.val variant (absQM31 c.lambda) (absQM31 c.chi)
          (rowBits42 b) = genuineHelper44 (absQM31 c.chi) row := by
    by_cases ha : R0P.CopyActiveRow b
    · exact active_helper_readback49 platform pre c.lambda hlam (absQM31 c.chi) append variant
        opening point b x ha clear
        (active_opening_eval49 pivot pub shape pre append.val variant (absQM31 c.lambda)
          (absQM31 c.chi) point b x ha hp) hp
    · exact inactive_helper_readback49 platform pre c.lambda hlam (absQM31 c.chi) append variant
        opening point b x ha hp
  have hh := helper_lane_eval49 pivot pub pre append.val variant (absQM31 c.lambda)
    (absQM31 c.chi) point b x hp
  have erow : evaluatedCopyRow44 sp c.lambda
      (encodeColumns42 (witnessAt23 pivot pub pre append.val variant (absQM31 c.lambda) (absQM31 c.chi))) point x =
      (fun s i => (copyPolyRow (copyFoldPolynomial (pointHighPolynomial point)
        (pointLowPolynomial point) (compressedPatternPolynomial c.lambda opening)
        append (copyVariantOf48 variant) 136) s i).eval x) := by
    funext s i
    unfold evaluatedCopyRow44
    rw [added_index49, added_variant49]
  rw [erow]
  exact ⟨hread.1, hh.trans hread.2⟩

/-- The retained public correspondence supplies both code-determined copy
parameters: the live snapshot index and the payment-kind variant. -/
theorem public_copy_parameters49 (payment : Payment32) (compiled : I1.Compilation)
    (sp : DigestPublic)
    (added_public49 : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (publicOf32 payment compiled) = ok sp) :
    sp.transition.live_snapshot.next_pair_index = compiled.public_statement.live_snapshot.next_pair_index ∧
      copyVariantModel sp.variant = copyVariantOf48 (modelVariantOf48 payment) := by
  constructor
  · rw [public_transition_readback47 payment compiled sp added_public49]
  · cases payment with
    | PrivateTransfer p => rw [public_variant_transfer48 p compiled sp added_public49]; rfl
    | Withdrawal p => rw [public_variant_withdrawal48 p compiled sp added_public49]; rfl

/-- Unconditional genuine-column readback for the encoded model witness (no `helperClear23`). -/
theorem genuine_columns49_total {E : Type} [Field E] (platform : I1.PlatformWord64)
    (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (PTOP.ComposeArithmetic22P.SemanticChallenges22 QM31Exact) 10 64 22)
    (shape : PTOP.TraceModelP.PublicShape pivot pub) (pre : Columns QM31Exact 10)
    (append : U64) (variant : R0P.Variant) (sp : DigestPublic)
    (added_index49 : sp.transition.live_snapshot.next_pair_index = append)
    (added_variant49 : copyVariantModel sp.variant = copyVariantOf48 variant)
    (c : aspis_core.state_only_prefix.r0.Challenges) (hlam : CanonQM31 c.lambda) :
    GenuineColumns44Total sp c
      (encodeColumns42 (witnessAt23 pivot pub pre append.val variant (absQM31 c.lambda) (absQM31 c.chi))) := by
  intro r hr point x hp
  let b : Fin 1024 := ⟨r,hr⟩
  let opening := selectedOpeningPolynomial
    (actualSelectedPolynomial (encodeColumns42 (witnessAt23 pivot pub pre append.val variant
      (absQM31 c.lambda) (absQM31 c.chi))) (fun i => point i.val)) 0
  have hread :
      let row := fun s i => (copyPolyRow (copyFoldPolynomial (pointHighPolynomial point)
        (pointLowPolynomial point) (compressedPatternPolynomial c.lambda opening)
        append (copyVariantOf48 variant) 136) s i).eval x
      PTOP.TraceValidityP.helperR pre append.val variant (absQM31 c.lambda) (absQM31 c.chi)
        (rowBits42 b) = genuineHelper44 (absQM31 c.chi) row := by
    by_cases ha : R0P.CopyActiveRow b
    · exact active_helper_readback49_total platform pre c.lambda hlam (absQM31 c.chi) append variant
        opening point b x ha
        (active_opening_eval49 pivot pub shape pre append.val variant (absQM31 c.lambda)
          (absQM31 c.chi) point b x ha hp) hp
    · exact (inactive_helper_readback49 platform pre c.lambda hlam (absQM31 c.chi) append variant
        opening point b x ha hp).2
  have hh := helper_lane_eval49 pivot pub pre append.val variant (absQM31 c.lambda)
    (absQM31 c.chi) point b x hp
  have erow : evaluatedCopyRow44 sp c.lambda
      (encodeColumns42 (witnessAt23 pivot pub pre append.val variant (absQM31 c.lambda) (absQM31 c.chi))) point x =
      (fun s i => (copyPolyRow (copyFoldPolynomial (pointHighPolynomial point)
        (pointLowPolynomial point) (compressedPatternPolynomial c.lambda opening)
        append (copyVariantOf48 variant) 136) s i).eval x) := by
    funext s i
    unfold evaluatedCopyRow44
    rw [added_index49, added_variant49]
  rw [erow]
  exact hh.trans hread

#print axioms genuine_columns49
#print axioms genuine_columns49_total
#print axioms public_copy_parameters49
end I3
