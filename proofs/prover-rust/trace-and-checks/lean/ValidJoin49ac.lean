import ValidJoin49ab2
noncomputable section
namespace I3
open Classical Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
attribute [local irreducible] encodeColumns42 R0P.copyLinks



attribute [local irreducible] PTOP.EarlyRows.mle PTOP.MaskValidity2.view
attribute [local irreducible] evaluatedCopyRow44 copyPolyRow
attribute [local irreducible] PTOP.ConcreteSources2Pivot.bSource2

/-- Helper padding masks vanish on every active row, from TerminalShape. -/
theorem mask_helper_active49 {E Ch : Type} [Field E]
    (pivot : Fin 10 → Bool) (pub : Public QM31Exact E Ch 10 64 22)
    (base : Subfield QM31Exact) (shape : PTOP.TraceReadsP.TerminalShape pivot pub)
    (b : PTOP.LinkModelPivot.BIndependent pivot pub base (PTOP.TraceModelP.elig pivot pub))
    (r : Fin 1024) (active : R0P.CopyActiveRow r) :
    PTOP.ConcreteSources2Pivot.bSource2 pivot pub base (PTOP.TraceModelP.elig pivot pub)
      (PTOP.TraceModelP.depR pivot pub) b 26 (rowBits42 r) = 0 := by
  have hn : rowBits42 r ∉ PTOP.LinkModelPivot.allInactive pivot pub := by
    rw [rowBits42_physical47]
    intro h
    exact shape.inactiveCopy r h active
  exact PTOP.ConcreteSources2Pivot.paddingSupport pivot pub base (PTOP.TraceModelP.elig pivot pub)
    (PTOP.TraceModelP.depR pivot pub) b (rowBits42 r)
    (fun h => hn (h ▸ Finset.mem_insert_self _ _))
    (fun h => hn (Finset.mem_insert_of_mem h))

/-- The model helper is unchanged on active rows; off-active copy residuals
are handled by their selector and do not require genuine padding helpers. -/
theorem masked_copy_zero49 {E : Type} [Field E]
    (platform : I1.PlatformWord64) (trailing : StdU16TrailingZerosAdopted16Nov)
    (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (PTOP.ComposeArithmetic22P.SemanticChallenges22 QM31Exact) 10 64 22)
    (base : Subfield QM31Exact) (shape : PTOP.TraceReadsP.TerminalShape pivot pub)
    (added_shift49 : PublicShiftOn10_45 pub.shift) (T : Columns QM31Exact 10)
    (bmask : PTOP.LinkModelPivot.BIndependent pivot pub base (PTOP.TraceModelP.elig pivot pub))
    (sp : DigestPublic) (variant : R0P.Variant)
    (added_variant49 : copyVariantModel sp.variant = copyVariantOf48 variant)
    (c : ProverAspis.aspis_core.state_only_prefix.r0.Challenges) (hlam : CanonQM31 c.lambda)
    (added_genuine49 : GenuineColumns44 sp c (encodeColumns42 T))
    (point : Nat → Polynomial QM31Exact) (r : Fin 1024) (x : QM31Exact)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r.val / 2^(9-i)) % 2 = 0 then 0 else 1) :
    let columns := encodeColumns42 (T + PTOP.ConcreteSources2Pivot.bSource2 pivot pub base
      (PTOP.TraceModelP.elig pivot pub) (PTOP.TraceModelP.depR pivot pub) bmask)
    (copyOraclePolynomial c.lambda (absQM31 c.chi) (pointHighPolynomial point) (pointLowPolynomial point)
      (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i => point i.val)) 0)
      (actualSelectedPolynomial columns (fun i => point i.val) 26)
      sp.transition.live_snapshot.next_pair_index (copyVariantModel sp.variant)).eval x = 0 := by
  let M := PTOP.ConcreteSources2Pivot.bSource2 pivot pub base
      (PTOP.TraceModelP.elig pivot pub) (PTOP.TraceModelP.depR pivot pub) bmask
  let columns := encodeColumns42 (T+M)
  by_cases ha : R0P.CopyActiveRow r
  · have hg := added_genuine49 r.val r.isLt point x hp
    have hrow := masked_copy_row_eq49 platform pivot pub base shape.toSelectedShape added_shift49
      T bmask sp variant added_variant49 c.lambda hlam point r x hp
    have hmzero : M 26 (rowBits42 r) = 0 := mask_helper_active49 pivot pub base shape bmask r ha
    have hh : (actualSelectedPolynomial columns (fun i => point i.val) 26).eval x =
        (actualSelectedPolynomial (encodeColumns42 T) (fun i => point i.val) 26).eval x := by
      rw [hph_lane27, hph_lane27,
        claimAt_eval23 columns point x r.val r.isLt hp 0 26 (by omega) (by omega),
        claimAt_eval23 (encodeColumns42 T) point x r.val r.isLt hp 0 26 (by omega) (by omega),
        statementRow23_zero,encoded_add_cell49 _ _ 26 r.val (by omega) r.isLt]
      change colCell23 (encodeColumns42 T) 26 r.val + M 26 (rowBits42 r) = _
      rw [hmzero,add_zero]
    unfold evaluatedCopyRow44 at hrow hg
    apply copy_oracle_genuine_zero44
    · rw [hrow]
      exact hg.1
    · rw [hrow,hh]
      exact hg.2
  · apply copy_oracle_inactive_zero44
    rw [active_eval_bool26 platform trailing point x r.val r.isLt hp]
    have hn : (activeRowMasks[r.val / 16]!).val.testBit (r.val % 16) ≠ true := by
      rw [active_masks_model47 ⟨r.val / 16,by have := r.isLt; omega⟩]
      exact ha
    simp only [hn, Bool.false_eq_true, ite_false]

/-- Unconditional masked copy vanishing under the muted copy residual (no `rowClear44`). -/
theorem masked_copy_zero49_total {E : Type} [Field E]
    (platform : I1.PlatformWord64) (trailing : StdU16TrailingZerosAdopted16Nov)
    (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (PTOP.ComposeArithmetic22P.SemanticChallenges22 QM31Exact) 10 64 22)
    (base : Subfield QM31Exact) (shape : PTOP.TraceReadsP.TerminalShape pivot pub)
    (added_shift49 : PublicShiftOn10_45 pub.shift) (T : Columns QM31Exact 10)
    (bmask : PTOP.LinkModelPivot.BIndependent pivot pub base (PTOP.TraceModelP.elig pivot pub))
    (sp : DigestPublic) (variant : R0P.Variant)
    (added_variant49 : copyVariantModel sp.variant = copyVariantOf48 variant)
    (c : ProverAspis.aspis_core.state_only_prefix.r0.Challenges) (hlam : CanonQM31 c.lambda)
    (added_genuine49 : GenuineColumns44Total sp c (encodeColumns42 T))
    (point : Nat → Polynomial QM31Exact) (r : Fin 1024) (x : QM31Exact)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r.val / 2^(9-i)) % 2 = 0 then 0 else 1) :
    let columns := encodeColumns42 (T + PTOP.ConcreteSources2Pivot.bSource2 pivot pub base
      (PTOP.TraceModelP.elig pivot pub) (PTOP.TraceModelP.depR pivot pub) bmask)
    (copyOraclePolynomial c.lambda (absQM31 c.chi) (pointHighPolynomial point) (pointLowPolynomial point)
      (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i => point i.val)) 0)
      (actualSelectedPolynomial columns (fun i => point i.val) 26)
      sp.transition.live_snapshot.next_pair_index (copyVariantModel sp.variant)).eval x = 0 := by
  let M := PTOP.ConcreteSources2Pivot.bSource2 pivot pub base
      (PTOP.TraceModelP.elig pivot pub) (PTOP.TraceModelP.depR pivot pub) bmask
  let columns := encodeColumns42 (T+M)
  by_cases ha : R0P.CopyActiveRow r
  · have hg := added_genuine49 r.val r.isLt point x hp
    have hrow := masked_copy_row_eq49 platform pivot pub base shape.toSelectedShape added_shift49
      T bmask sp variant added_variant49 c.lambda hlam point r x hp
    have hmzero : M 26 (rowBits42 r) = 0 := mask_helper_active49 pivot pub base shape bmask r ha
    have hh : (actualSelectedPolynomial columns (fun i => point i.val) 26).eval x =
        (actualSelectedPolynomial (encodeColumns42 T) (fun i => point i.val) 26).eval x := by
      rw [hph_lane27, hph_lane27,
        claimAt_eval23 columns point x r.val r.isLt hp 0 26 (by omega) (by omega),
        claimAt_eval23 (encodeColumns42 T) point x r.val r.isLt hp 0 26 (by omega) (by omega),
        statementRow23_zero,encoded_add_cell49 _ _ 26 r.val (by omega) r.isLt]
      change colCell23 (encodeColumns42 T) 26 r.val + M 26 (rowBits42 r) = _
      rw [hmzero,add_zero]
    unfold evaluatedCopyRow44 at hrow hg
    apply copy_oracle_genuine_zero44_total
    rw [hrow,hh]
    exact hg
  · apply copy_oracle_inactive_zero44
    rw [active_eval_bool26 platform trailing point x r.val r.isLt hp]
    have hn : (activeRowMasks[r.val / 16]!).val.testBit (r.val % 16) ≠ true := by
      rw [active_masks_model47 ⟨r.val / 16,by have := r.isLt; omega⟩]
      exact ha
    simp only [hn, Bool.false_eq_true, ite_false]

#print axioms mask_helper_active49
#print axioms masked_copy_zero49
#print axioms masked_copy_zero49_total
end I3
