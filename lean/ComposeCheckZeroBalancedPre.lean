import ComposeCheckZeroRowValue
import ComposeCheckZeroUnbalanced

/-! Explicit typed endpoint-balanced pre. Only the finite descriptor metadata
is evaluated; no helper recurrence or field sum over 1024 rows is reduced. -/
noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open EarlyRows TypedSpecPivot
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The physical rows carrying the sole nonzero pattern offset. -/
def offsetRow (r : Fin 1024) : Bool :=
  decide (r.val % 16 = 0 ∧ ((64 ≤ r.val ∧ r.val ≤ 384) ∨ (528 ≤ r.val ∧ r.val ≤ 896)))

/-- Small finite metadata certificate: no arithmetic recurrence is evaluated. -/
theorem endpoint_offset_rows : ∀ link ∈ R0P.copyLinks,
    (offsetRow link.producer.row = true ↔ link.producer.pattern = 10) ∧
    (offsetRow link.consumer.row = true ↔ link.consumer.pattern = 10) := by
  decide

theorem offsets_except10 (p : Fin 14) (hp : p ≠ 10) :
    ∀ i, (R0P.copyPatterns p).offsets i = 0 := by
  fin_cases p <;> first | exact False.elim (hp rfl) | decide

variable {F : Type} [Field F]

def balancedCopyPre : Columns F 10 := fun l r =>
  if offsetRow (R0P.rowOf r) = true ∧ l = 15 then -(1051521018 : F) else 0

theorem balancedCopyPre_typed (base : Subfield F) :
    (balancedCopyPre : Columns F 10) ∈ typedColumns base := by
  intro l hl r
  dsimp only [balancedCopyPre]
  split_ifs
  · apply base.neg_mem
    simpa using (1051521018 : base).property
  · exact base.zero_mem

theorem pattern10_cancelled :
    R0P.copyPatternTuple R0P.copyPattern10
      (fun l : Fin 16 => if l = 15 then -(1051521018 : F) else 0) = 0 := by
  funext i
  fin_cases i <;> norm_num [R0P.copyPatternTuple, R0P.copyPattern10]

theorem endpoint_tuple_zero (ep : R0P.CopyEndpoint)
    (metadata : offsetRow ep.row = true ↔ ep.pattern = 10) :
    R0P.copyPatternTuple (R0P.copyPatterns ep.pattern)
      (fun l : Fin 16 => (balancedCopyPre : Columns F 10) ⟨l.val,by omega⟩
        (TraceModelP.physicalRow ep.row)) = 0 := by
  by_cases hp : ep.pattern = 10
  · have hr := metadata.mpr hp
    have he : (fun l : Fin 16 => (balancedCopyPre : Columns F 10) ⟨l.val,by omega⟩
        (TraceModelP.physicalRow ep.row)) =
        (fun l : Fin 16 => if l = 15 then -(1051521018 : F) else 0) := by
      funext l
      norm_num [balancedCopyPre,TraceReadGeometryP.row_physical,hr,Fin.ext_iff]
    rw [he,hp]
    exact pattern10_cancelled
  · have hr : offsetRow ep.row ≠ true := fun h => hp (metadata.mp h)
    have he : (fun l : Fin 16 => (balancedCopyPre : Columns F 10) ⟨l.val,by omega⟩
        (TraceModelP.physicalRow ep.row)) = 0 := by
      funext l
      simp [balancedCopyPre,TraceReadGeometryP.row_physical,hr]
    rw [he]
    funext i
    simp [R0P.copyPatternTuple,offsets_except10 ep.pattern hp i]

theorem balancedCopyPre_endpoint_patterns (lambda : F) : ∀ link ∈ R0P.copyLinks,
    R0P.copyPatternValuesLiteral
      (fun l : Fin 16 => (balancedCopyPre : Columns F 10) ⟨l.val,by omega⟩
        (TraceModelP.physicalRow link.producer.row)) lambda link.producer.pattern = 0 ∧
    R0P.copyPatternValuesLiteral
      (fun l : Fin 16 => (balancedCopyPre : Columns F 10) ⟨l.val,by omega⟩
        (TraceModelP.physicalRow link.consumer.row)) lambda link.consumer.pattern = 0 := by
  intro link hl
  obtain ⟨hp,hc⟩ := endpoint_offset_rows link hl
  constructor
  · rw [R0P.copy_pattern_values_eq,endpoint_tuple_zero link.producer hp]
    simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero]
  · rw [R0P.copy_pattern_values_eq,endpoint_tuple_zero link.consumer hc]
    simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero]

#print axioms endpoint_offset_rows
#print axioms balancedCopyPre_typed
#print axioms balancedCopyPre_endpoint_patterns
end PTOP.ComposeCheckZero
end
