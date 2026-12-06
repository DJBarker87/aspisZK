import ComposeCheckZeroTagFold

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeCheckZero
open EarlyRows ComposeArithmetic23P
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] R0P.copyLinks
variable {F : Type} [Field F]

theorem balancedCopyPre_accumulated (index : Nat) (variant : R0P.Variant) (lambda : F) (b : Fin 1024) :
    TraceReadDecomposeP.accumulated
      (fun l : Fin 16 => (balancedCopyPre : Columns F 10) ⟨l.val,by omega⟩ (TraceModelP.physicalRow b))
      (R0P.copySelectors (R0P.rowSel b)) lambda index variant = tagRow (copyPub index variant) b := by
  change R0P.copyLinks.foldl
    (R0P.copyAccumulateRow (copyPub index variant)
      (R0P.copyPatternValuesLiteral
        (fun l : Fin 16 => (balancedCopyPre : Columns F 10) ⟨l.val,by omega⟩
          (TraceModelP.physicalRow b)) lambda)
      (R0P.copySelectors (R0P.rowSel b))) ⟨0,0,0,0⟩ = _
  apply tag_fold
  · intro link hl hr
    subst b
    exact (balancedCopyPre_endpoint_patterns lambda link hl).1
  · intro link hl hr
    subst b
    exact (balancedCopyPre_endpoint_patterns lambda link hl).2

theorem tagRow_inactive (pub : R0P.Public F) (chi : F) (b : Fin 1024)
    (hb : ¬ R0P.CopyActiveRow b) : TraceValidityP.helperRowR (tagRow pub b) chi = 0 := by
  have hp (k : Fin 2) : weightSlot pub R0P.CopyLink.producer b k = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨link,hl,rfl⟩ := List.mem_map.mp hz
    have hn : endpointKey R0P.CopyLink.producer link ≠ (b,k) := by
      intro he
      have hr : link.producer.row = b := congrArg Prod.fst he
      exact hb (hr ▸ (R0P.copyLinks_endpoints_active link hl).1)
    exact if_neg hn
  have hc (k : Fin 2) : weightSlot pub R0P.CopyLink.consumer b k = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨link,hl,rfl⟩ := List.mem_map.mp hz
    have hn : endpointKey R0P.CopyLink.consumer link ≠ (b,k) := by
      intro he
      have hr : link.consumer.row = b := congrArg Prod.fst he
      exact hb (hr ▸ (R0P.copyLinks_endpoints_active link hl).2)
    exact if_neg hn
  simp only [TraceValidityP.helperRowR,tagRow,hp,hc,helperTerm_zero_weight,add_zero,sub_zero]

/-- Explicit typed pre whose ACTUAL helperR has total zero for
all lambda and chi. Poles are not assumed away for this algebraic identity. -/
theorem balancedCopyPre_helper_total (index : Nat) (variant : R0P.Variant) (lambda chi : F) :
    (∑ r, TraceValidityP.helperR (balancedCopyPre : Columns F 10) index variant lambda chi r) = 0 := by
  have he (b : Fin 1024) :
      TraceValidityP.helperR (balancedCopyPre : Columns F 10) index variant lambda chi
        (TraceModelP.physicalRow b) = TraceValidityP.helperRowR (tagRow (copyPub index variant) b) chi := by
    simp only [TraceValidityP.helperR,TraceReadGeometryP.row_physical,balancedCopyPre_accumulated]
    split_ifs with hb
    · rfl
    · exact (tagRow_inactive (copyPub index variant) chi b hb).symm
  rw [← Equiv.sum_comp physicalChart23]
  change (∑ b : Fin 1024, TraceValidityP.helperR (balancedCopyPre : Columns F 10)
    index variant lambda chi (TraceModelP.physicalRow b)) = 0
  simp_rw [he]
  exact tagRow_total_zero _ chi

#print axioms balancedCopyPre_accumulated
#print axioms tagRow_inactive
#print axioms balancedCopyPre_helper_total
end PTOP.ComposeCheckZero
end
