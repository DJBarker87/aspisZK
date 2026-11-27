import ValidJoin49ab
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
/-- Full copy-row equality for arbitrary b-masks, obtained by selected
read agreement, not equality of every active-row opening. ADDED shift and
public parameter equations remain explicit. -/
theorem masked_copy_row_eq49 {E : Type} [Field E]
    (platform : I1.PlatformWord64) (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (PTOP.ComposeArithmetic22P.SemanticChallenges22 QM31Exact) 10 64 22)
    (base : Subfield QM31Exact) (shape : PTOP.TraceReadsP.SelectedShape pivot pub)
    (added_shift49 : PublicShiftOn10_45 pub.shift) (T : Columns QM31Exact 10)
    (bmask : PTOP.LinkModelPivot.BIndependent pivot pub base (PTOP.TraceModelP.elig pivot pub))
    (sp : DigestPublic) (variant : R0P.Variant)
    (added_variant49 : copyVariantModel sp.variant = copyVariantOf48 variant)
    (lambda : aspis_core.field.QM31) (hlam : CanonQM31 lambda)
    (point : Nat → Polynomial QM31Exact) (b : Fin 1024) (x : QM31Exact)
    (hp : ∀ i, i < 10 → (point i).eval x = if (b.val / 2^(9-i)) % 2 = 0 then 0 else 1) :
    evaluatedCopyRow44 sp lambda (encodeColumns42 (T + PTOP.ConcreteSources2Pivot.bSource2 pivot pub base
      (PTOP.TraceModelP.elig pivot pub) (PTOP.TraceModelP.depR pivot pub) bmask)) point x =
    evaluatedCopyRow44 sp lambda (encodeColumns42 T) point x := by
  let M := PTOP.ConcreteSources2Pivot.bSource2 pivot pub base
      (PTOP.TraceModelP.elig pivot pub) (PTOP.TraceModelP.depR pivot pub) bmask
  let U := PTOP.MaskValidity2.view pub.shift (T+M) (PTOP.MaskValidity2.point (rowBits42 b))
  let V := PTOP.MaskValidity2.view pub.shift T (PTOP.MaskValidity2.point (rowBits42 b))
  have hf (C : Columns QM31Exact 10) := copy_fold_match49 platform lambda hlam
    (selectedOpeningPolynomial (actualSelectedPolynomial (encodeColumns42 C) (fun i => point i.val)) 0)
    point (fun l => PTOP.MaskValidity2.view pub.shift C (PTOP.MaskValidity2.point (rowBits42 b)) 0 ⟨l.val,by omega⟩)
    b x sp.transition.live_snapshot.next_pair_index variant
    (fun l => opening_view_eval49 pub added_shift49 C point b x hp 0 l) hp
  have hag : PTOP.TraceCoverageP.Agree b U V := by
    intro p l hr
    exact masked_view_agree49 pivot pub base shape T bmask _ p l
      ⟨b,(rowBits42_physical47 b).symm,hr⟩
  have hm := copy_accumulated_reads49 b U V hag (absQM31 lambda)
    sp.transition.live_snapshot.next_pair_index.val variant
  unfold evaluatedCopyRow44
  rw [added_variant49,copy_row_fields_eval49,copy_row_fields_eval49,hf (T+M),hf T]
  exact congrArg modelRowFields44 hm

#print axioms masked_copy_row_eq49
end I3
