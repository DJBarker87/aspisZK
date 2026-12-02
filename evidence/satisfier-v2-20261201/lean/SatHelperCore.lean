import SatCopySeparate

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.Satisfier.Copy
open PTOP.ComposeCheckZero PTOP.EarlyRows
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] R0P.copyLinks
variable {F : Type} [Field F]

/-- Inactive rows have no endpoint weights, independently of the tuples. -/
theorem separate_inactive (pub : R0P.Public F) (p c : R0P.CopyLink → F) (chi : F)
    (b : Fin 1024) (hb : ¬ R0P.CopyActiveRow b) :
    TraceValidityP.helperRowR (separateRow pub p c b) chi = 0 := by
  have weights (ep : R0P.CopyLink → R0P.CopyEndpoint)
      (he : ∀ l ∈ R0P.copyLinks, R0P.CopyActiveRow (ep l).row) (k : Fin 2) :
      weightSlot pub ep b k = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hz
    have hn : endpointKey ep l ≠ (b,k) := by
      intro h
      have hr : (ep l).row = b := congrArg Prod.fst h
      exact hb (hr ▸ he l hl)
    exact if_neg hn
  have hp := weights R0P.CopyLink.producer (fun l hl => (R0P.copyLinks_endpoints_active l hl).1)
  have hc := weights R0P.CopyLink.consumer (fun l hl => (R0P.copyLinks_endpoints_active l hl).2)
  simp only [TraceValidityP.helperRowR,separateRow,hp,hc,helperTerm_zero_weight,add_zero,sub_zero]

/-- The finite tuple certificate suffices for the ACTUAL model helper, for
all lambda and chi, including poles. No concrete row sum is evaluated. -/
theorem helper_total_of_tuples (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (agree : ∀ l ∈ R0P.copyLinks,
      R0P.copyLinkWeight (K := F) l index variant = 0 ∨
      R0P.copyProducerTuple (fun l r => pre l (PTOP.TraceModelP.physicalRow r)) l =
      R0P.copyConsumerTuple (fun l r => pre l (PTOP.TraceModelP.physicalRow r)) l)
    (lambda chi : F) : (∑ r, TraceValidityP.helperR pre index variant lambda chi r) = 0 := by
  let pub : R0P.Public F := copyPub index variant
  let p : R0P.CopyLink → F := fun l => R0P.copyTupleValue lambda
    (R0P.copyProducerTuple (fun l r => pre l (PTOP.TraceModelP.physicalRow r)) l)
  let c : R0P.CopyLink → F := fun l => R0P.copyTupleValue lambda
    (R0P.copyConsumerTuple (fun l r => pre l (PTOP.TraceModelP.physicalRow r)) l)
  have ha (b : Fin 1024) :
      PTOP.TraceReadDecomposeP.accumulated
        (fun l : Fin 16 => pre ⟨l.val,by omega⟩ (PTOP.TraceModelP.physicalRow b))
        (R0P.copySelectors (R0P.rowSel b)) lambda index variant = separateRow pub p c b := by
    change R0P.copyLinks.foldl
      (R0P.copyAccumulateRow pub (R0P.copyPatternValuesLiteral
        (fun l : Fin 16 => pre ⟨l.val,by omega⟩ (PTOP.TraceModelP.physicalRow b)) lambda)
        (R0P.copySelectors (R0P.rowSel b))) ⟨0,0,0,0⟩ = _
    apply separate_fold
    · intro l hl hr
      subst b
      rw [R0P.copy_pattern_values_eq]
      rfl
    · intro l hl hr
      subst b
      rw [R0P.copy_pattern_values_eq]
      rfl
  have he (b : Fin 1024) : TraceValidityP.helperR pre index variant lambda chi
      (PTOP.TraceModelP.physicalRow b) = TraceValidityP.helperRowR (separateRow pub p c b) chi := by
    simp only [TraceValidityP.helperR,PTOP.TraceReadGeometryP.row_physical,ha]
    split_ifs with hb
    · rfl
    · exact (separate_inactive pub p c chi b hb).symm
  rw [← Equiv.sum_comp PTOP.ComposeArithmetic23P.physicalChart23]
  change (∑ b : Fin 1024, TraceValidityP.helperR pre index variant lambda chi
    (PTOP.TraceModelP.physicalRow b)) = 0
  simp_rw [he]
  apply weighted_total_zero
  intro l hl
  rcases agree l hl with hz | ht
  · exact Or.inl hz
  · exact Or.inr (congrArg (R0P.copyTupleValue lambda) ht)

#print axioms helper_total_of_tuples
end PTOP.Satisfier.Copy
end
