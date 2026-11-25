import ValidJoin49aq
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding
open I2
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
/-- Descriptor readback with ADDED literal table, replacing native registry success. -/
theorem link_values_literal49 (platform : I1.PlatformWord64)
    (registry : alloc.vec.Vec PoolV1PairCopyLinkV1)
    (added_table49 : LiteralTable49 registry)
    (trace : PoolV1PairForestTraceV1) (hs : I1.BankShape trace.stable.c1) (hl : I1.BankShape trace.late)
    (append : U64) (lambda : aspis_core.field.QM31) (hlam : CanonQM31 lambda)
    (variant : CopyVariant) (hvar : VariantEq25 trace.variant variant)
    (z : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (hpow : ∀ k, k < 16 → absQM31 (patternPowerTable lambda)[k]! = (absQM31 lambda)^(k+1))
    (r0 : Nat) (hr0 : r0 < 1024)
    (hopen : CopyOpen25 trace z x r0) :
    ∀ k, k < 136 → ∃ link e, registry.val[k]? = some link ∧ copyLinks.val[k]? = some e ∧
      (e.producer.row.val = r0 → baseToQ (absM31 e.tag) +
        (compressedPatternPolynomial lambda z e.producer.pattern.val).eval x =
          absQM31 (successfulValue (linkCompressRes trace link.tag link.producer lambda))) ∧
      (e.consumer.row.val = r0 → baseToQ (absM31 e.tag) +
        (compressedPatternPolynomial lambda z e.consumer.pattern.val).eval x =
          absQM31 (successfulValue (linkCompressRes trace link.tag link.consumer lambda))) ∧
      copyLinkWeight e append variant = baseToQ (absM31 (linkW trace append link)) ∧
      link.producer.row.val = e.producer.row.val ∧ link.consumer.row.val = e.consumer.row.val := by
  intro k hk
  obtain ⟨s,link,e,hsk,hrk,hek,hl25,_,hok,hm⟩ := added_table49.2 k hk
  obtain ⟨hid,htag,hkind,hw,hprod,hcons⟩ := hl25
  obtain ⟨⟨hc1,hc2⟩,⟨h81,h82⟩,⟨hst1,hst2⟩⟩ := params25_side s
  obtain ⟨hmt,hmw,hmpr,_,hmcr,_⟩ := hm
  have hu : (u16n9 k).val < 1000 := by simp [u16n9]; omega
  have he : copyLinks[k]! = e := by
    rw [Array.getElem!_Nat_eq,List.getElem!_eq_getElem?_getD,hek]
    rfl
  have tagc : CanonM31 link.tag := by rw [htag]; exact tag_canon25 _ hu
  simp only [entryOk25,Bool.and_eq_true,decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,hprow⟩,hcrow⟩,hpp⟩,hcp⟩,hppat⟩,hcpat⟩ := hok
  refine ⟨link,e,hrk,hek,?_,?_,?_,?_,?_⟩
  · intro hr
    have hrv : (UScalar.cast .Usize s.producer_row).val = r0 := by
      rw [cast_usize_val25,← hprow]; exact hr
    have h1 := (hopen k hk).1 (params25 s).ps.val (params25 s).pc.val (params25 s).pt
      (by rw [he]; exact hppat) (by rw [he]; exact hr)
    exact side_value_eq25 platform trace hs hl lambda hlam z x hpow r0 _ hpp _ _ _ _ _ hppat hrv hr0
      hc1 h81 hst1 e.tag link.tag hmt.symm tagc h1 hprod
  · intro hr
    have hrv : (UScalar.cast .Usize s.consumer_row).val = r0 := by
      rw [cast_usize_val25,← hcrow]; exact hr
    have h1 := (hopen k hk).2 (params25 s).cs.val (params25 s).cc.val (params25 s).ct
      (by rw [he]; exact hcpat) (by rw [he]; exact hr)
    exact side_value_eq25 platform trace hs hl lambda hlam z x hpow r0 _ hcp _ _ _ _ _ hcpat hrv hr0
      hc2 h82 hst2 e.tag link.tag hmt.symm tagc h1 hcons
  · unfold copyLinkWeight
    rw [weight_corr25 e link append trace.variant variant hmw hvar]
    rfl
  · rw [hmpr]
  · rw [hmcr]


#print axioms link_values_literal49
end I3
