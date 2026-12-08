import ValidJoin49m
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open I2
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

/-- The genuine emitted-fold helper equals the native registry's rational
row function. ADDED registry success and opening equations are explicit;
no successful helper-builder return and no pole premise is assumed. -/
theorem genuine_fold_registry49 (platform : I1.PlatformWord64) (contents : StdVecTryReserveExactContents)
    (R : alloc.vec.Vec CLink)
    (added_registry_success49 : build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok R))
    (trace : CTrace) (hs : I1.BankShape trace.stable.c1) (hl : I1.BankShape trace.late)
    (lambda : aspis_core.field.QM31) (hlam : CanonQM31 lambda) (chi : QM31Exact)
    (append : U64) (variant : CopyVariant) (hvar : VariantEq25 trace.variant variant)
    (point z : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat) (hr0 : r0 < 1024)
    (added_point49 : ∀ i, i < 10 → (point i).eval x = if (r0 / 2^(9-i)) % 2 = 0 then 0 else 1)
    (added_opening49 : CopyOpen25 trace z x r0) :
    genuineHelper44 chi (fun s i => (copyPolyRow (copyFoldPolynomial (pointHighPolynomial point)
      (pointLowPolynomial point) (compressedPatternPolynomial lambda z) append variant 136) s i).eval x) =
      regP chi trace append lambda R.val 136 r0 - regC chi trace append lambda R.val 136 r0 := by
  have hpow : ∀ k, k < 16 → absQM31 (patternPowerTable lambda)[k]! = (absQM31 lambda)^(k+1) :=
    fun k hk => pattern_power_table25 platform lambda hlam k hk
  have hlv := link_values26 platform contents R added_registry_success49 trace hs hl append lambda hlam
    variant hvar z x hpow r0 hr0 added_opening49
  have hlinks : ∀ i, i < 136 → ∃ link, R.val[i]? = some link ∧
      ((copyLinks[i]!).producer.row.val = r0 → Vp25 lambda z x i =
        absQM31 (successfulValue (linkCompressRes trace link.tag link.producer lambda))) ∧
      ((copyLinks[i]!).consumer.row.val = r0 → Vc25 lambda z x i =
        absQM31 (successfulValue (linkCompressRes trace link.tag link.consumer lambda))) ∧
      Wt25 append variant i = baseToQ (absM31 (linkW trace append link)) ∧
      link.producer.row.val = (copyLinks[i]!).producer.row.val ∧
      link.consumer.row.val = (copyLinks[i]!).consumer.row.val := by
    intro i hi
    obtain ⟨link,e,hrk,hek,hP,hC,hW,hpr,hcr⟩ := hlv i hi
    have hel : copyLinks.val.length = 136 := by
      have := copyLinks.property
      simpa using this
    have he : copyLinks[i]! = e := by
      rw [Array.getElem!_Nat_eq,List.getElem!_eq_getElem?_getD,hek]
      rfl
    refine ⟨link,hrk,?_,?_,?_,?_,?_⟩
    · intro h; rw [he] at h; unfold Vp25; rw [he]; exact hP h
    · intro h; rw [he] at h; unfold Vc25; rw [he]; exact hC h
    · unfold Wt25; rw [he]; exact hW
    · rw [he]; exact hpr
    · rw [he]; exact hcr
  have hregP : regP chi trace append lambda R.val 136 r0 =
      ∑ i ∈ Finset.range 136, if (copyLinks[i]!).producer.row.val = r0 then
        copyHelperTerm chi (Vp25 lambda z x i) (Wt25 append variant i) else 0 := by
    unfold regP
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨link,hrk,hV,_,hWl,hprow,_⟩ := hlinks i (Finset.mem_range.mp hi)
    rw [hrk]
    simp only [hprow]
    by_cases hrow : (copyLinks[i]!).producer.row.val = r0
    · simp only [hrow,↓reduceIte]
      unfold linkTP
      rw [hV hrow,hWl]
    · rw [if_neg hrow,if_neg hrow]
  have hregC : regC chi trace append lambda R.val 136 r0 =
      ∑ i ∈ Finset.range 136, if (copyLinks[i]!).consumer.row.val = r0 then
        copyHelperTerm chi (Vc25 lambda z x i) (Wt25 append variant i) else 0 := by
    unfold regC
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨link,hrk,_,hV,hWl,_,hcrow⟩ := hlinks i (Finset.mem_range.mp hi)
    rw [hrk]
    simp only [hcrow]
    by_cases hrow : (copyLinks[i]!).consumer.row.val = r0
    · simp only [hrow,↓reduceIte]
      unfold linkTC
      rw [hV hrow,hWl]
    · rw [if_neg hrow,if_neg hrow]
  rw [genuine_fold_terms49 point z lambda chi x r0 hr0 added_point49 append variant,
    hregP, hregC]

#print axioms genuine_fold_registry49
end I3
