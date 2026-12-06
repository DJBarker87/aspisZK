import ValidJoin49v
noncomputable section
namespace I3
open Classical Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
theorem mle_add_columns49 {F : Type} [Field F] {n : Nat}
    (C D : Column F n) (pt : List F) : mle (C+D) pt = mle C pt + mle D pt :=
  (mleL pt).map_add C D
attribute [local irreducible] encodeColumns42 R0P.copyLinks mle

/-- Selected trace claims are unchanged by an arbitrary b-mask. -/
theorem masked_view_agree49 {F E Ch : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool) (pub : Public F E Ch 10 64 22)
    (base : Subfield F) (shape : PTOP.TraceReadsP.SelectedShape pivot pub)
    (T : Columns F 10)
    (b : PTOP.LinkModelPivot.BIndependent pivot pub base (PTOP.TraceModelP.elig pivot pub))
    (r : Fin 10 → Bool) (p : Fin 3) (l : Fin 16)
    (read : PTOP.TraceReadsP.ReadSel r p l) :
    PTOP.MaskValidity2.view pub.shift (T + PTOP.ConcreteSources2Pivot.bSource2 pivot pub base
      (PTOP.TraceModelP.elig pivot pub) (PTOP.TraceModelP.depR pivot pub) b)
        (PTOP.MaskValidity2.point r) p ⟨l.val,by omega⟩ =
      PTOP.MaskValidity2.view pub.shift T (PTOP.MaskValidity2.point r) p ⟨l.val,by omega⟩ := by
  let M := PTOP.ConcreteSources2Pivot.bSource2 pivot pub base
      (PTOP.TraceModelP.elig pivot pub) (PTOP.TraceModelP.depR pivot pub) b
  change mle (T (uLane _) + M (uLane _)) _ = _
  rw [mle_add_columns49]
  suffices hz : mle (M (uLane ⟨l.val,by omega⟩))
      (claimPoints pub.shift (PTOP.MaskValidity2.point r) p) = 0 by rw [hz,add_zero]; rfl
  unfold mle
  change (∑ s, PTOP.MaskValidity2.basis (claimPoints pub.shift (PTOP.MaskValidity2.point r) p) s *
    M (uLane ⟨l.val,by omega⟩) s) = 0
  apply Finset.sum_eq_zero
  intro s _
  by_cases hs : PTOP.MaskValidity2.basis (claimPoints pub.shift (PTOP.MaskValidity2.point r) p) s = 0
  · rw [hs,zero_mul]
  · have hz : M (uLane ⟨l.val,by omega⟩) s = 0 :=
      PTOP.ConcreteSources2Pivot.readSupport pivot pub base (PTOP.TraceModelP.elig pivot pub)
      (PTOP.TraceModelP.depR pivot pub) PTOP.TraceReadsP.ReadSel
      (PTOP.TraceReadsP.publicReadSupport pivot pub shape) b r p l s read hs
    rw [hz,mul_zero]

/-- Generic model-fold congruence; the support certificate is integer-only. -/
theorem copy_accumulated_reads49 (b : Fin 1024) (U V : Fin 3 → Fin 17 → QM31Exact)
    (added_agree49 : PTOP.TraceCoverageP.Agree b U V)
    (lambda : QM31Exact) (index : Nat) (variant : R0P.Variant) :
    PTOP.TraceReadDecomposeP.accumulated (PTOP.TraceReadsP.openings U).z
      (R0P.copySelectors (R0P.rowSel b)) lambda index variant =
    PTOP.TraceReadDecomposeP.accumulated (PTOP.TraceReadsP.openings V).z
      (R0P.copySelectors (R0P.rowSel b)) lambda index variant := by
  unfold PTOP.TraceReadDecomposeP.accumulated
  apply PTOP.TraceCoverageP.foldl_congr
  intro link hl row
  obtain ⟨hp,hc⟩ := PTOP.TraceCopyCoverageP.registry_covered link hl
  dsimp only
  rw [PTOP.TraceCoverageP.endpoint_reads b U V added_agree49 link.producer hp,
      PTOP.TraceCoverageP.endpoint_reads b U V added_agree49 link.consumer hc]

#print axioms mle_add_columns49
#print axioms masked_view_agree49
#print axioms copy_accumulated_reads49
end I3
