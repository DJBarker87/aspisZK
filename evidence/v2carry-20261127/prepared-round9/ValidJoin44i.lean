import ValidJoin44a
import ColumnEncoding42
import CompilerRowPartialAgree23S7

noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

 theorem last_row_index44 : rowIndex39 PTOP.TraceModelP.lastRow = 1023 := by
  norm_num [rowIndex39, PTOP.TraceModelP.lastRow, PTOP.TraceModelP.physicalRow, Fin.sum_univ_succ]
  decide

theorem adjusted_trace_used44 {F E Ch : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool) (pub : Public F E Ch 10 64 22)
    (shape : PTOP.TraceModelP.PublicShape pivot pub) (pre : Columns F 10)
    (l : Fin 16) (r : Fin 10 → Bool) (hr : rowIndex39 r < 1023) :
    PTOP.TraceValidityP.adjustedTrace pivot pub pre ⟨l.val, by omega⟩ r =
      pre ⟨l.val, by omega⟩ r := by
  have hn : r ≠ PTOP.TraceModelP.depR pivot pub l := by
    rw [PTOP.TraceModelP.depR_eq_last pivot pub shape l]
    intro he
    rw [he, last_row_index44] at hr
    omega
  rw [PTOP.TraceValidityP.adjusted_trace_column]
  exact if_neg hn

theorem base_word_nat44 (w : aspis_core.field.M31) :
    baseToQ (absM31 w) = (w.val : QM31Exact) := by
  change baseToQ (w.val : M31Exact) = _
  exact map_natCast baseToQ w.val

/-- The model dependent overwrite cannot affect any emitted relation-used
cell: PublicShape puts it at row1023; all such cells have row below1023. -/
theorem encoded_witness_used44 {E : Type} [Field E]
    (base : Subfield QM31Exact) (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (shape : PTOP.TraceModelP.PublicShape pivot pub)
    (platform : I1.PlatformWord64) (payment : Payment32) (compiled : I1.Compilation)
    (hcompile : CompileReturn32 payment compiled) (index : ℕ) (variant : R0P.Variant)
    (lambda chi : QM31Exact) (i r : Nat) (hi : i < 16) (hr : r < 1023) :
    colCell23 (encodeColumns42 (witnessAt23 pivot pub
      (preOf39 (canonicalEmbedding42 base) compiled) index variant lambda chi)) i r =
      baseToQ (absM31 (I2.bankWord9 compiled i r)) := by
  let row : Fin 10 → Bool := rowBits42 ⟨r, by omega⟩
  have hrindex : rowIndex39 row = r := rowIndex_bits42 ⟨r, by omega⟩
  have he := encodeColumns42_cells (witnessAt23 pivot pub
    (preOf39 (canonicalEmbedding42 base) compiled) index variant lambda chi)
    (⟨i, by omega⟩ : Fin 29) row
  rw [hrindex] at he
  rw [he]
  have hn : (⟨i, by omega⟩ : Fin 29) ≠ 26 := by
    intro h
    have hv := congrArg Fin.val h
    change i = 26 at hv
    omega
  simp only [witnessAt23, if_neg hn]
  rw [adjusted_trace_used44 pivot pub shape _ ⟨i, hi⟩ row (by rw [hrindex]; exact hr)]
  have hw := I2.semantic_cell_eq_bank25 platform compiled
    (callerbound_storage27 (publicOf32 payment compiled) compiled (callerbound32 payment compiled hcompile))
    i hi r (by omega)
  rw [base_word_nat44, ← hw]
  simp only [preOf39, if_pos hi, canonicalEmbedding42, hrindex]

 theorem model_trace_agreements44 {E : Type} [Field E]
    (base : Subfield QM31Exact) (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (shape : PTOP.TraceModelP.PublicShape pivot pub)
    (platform : I1.PlatformWord64) (payment : Payment32) (compiled : I1.Compilation)
    (hcompile : CompileReturn32 payment compiled) (index : ℕ) (variant : R0P.Variant)
    (lambda chi : QM31Exact) :
    let columns := encodeColumns42 (witnessAt23 pivot pub
      (preOf39 (canonicalEmbedding42 base) compiled) index variant lambda chi)
    ColumnsAgree23 columns compiled ∧ ColumnsAgreeCopy27 columns compiled := by
  constructor
  · intro i r hu
    have hb : i < 16 ∧ r < 1023 := by
      unfold UsedValueCell23 at hu
      omega
    exact encoded_witness_used44 base pivot pub shape platform payment compiled hcompile index variant lambda chi i r hb.1 hb.2
  · intro i r hu
    have hb : i < 16 ∧ r < 1023 := by
      unfold I2.CopyUsed27 at hu
      omega
    exact encoded_witness_used44 base pivot pub shape platform payment compiled hcompile index variant lambda chi i r hb.1 hb.2

#print axioms adjusted_trace_used44
#print axioms base_word_nat44
#print axioms encoded_witness_used44

/-- Column agreement at the 30 partial cells for the data-map witness: the encoded column equals the
bank word at EVERY row below 1023 and every lane below 16 (`encoded_witness_used44`), and the partial cells
lie in rows 1014 to 1018. -/
theorem model_trace_partial44 {E : Type} [Field E]
    (base : Subfield QM31Exact) (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (shape : PTOP.TraceModelP.PublicShape pivot pub)
    (platform : I1.PlatformWord64) (payment : Payment32) (compiled : I1.Compilation)
    (hcompile : CompileReturn32 payment compiled) (index : ℕ) (variant : R0P.Variant)
    (lambda chi : QM31Exact) :
    ColumnsAgreePartial23 (encodeColumns42 (witnessAt23 pivot pub
      (preOf39 (canonicalEmbedding42 base) compiled) index variant lambda chi)) compiled := by
  intro b hb
  have hcell : (I2.PartialWriterValueS7Core.cellOf b).1 < 1023 ∧ (I2.PartialWriterValueS7Core.cellOf b).2 < 16 := by
    unfold I2.PartialWriterValueS7Core.cellOf; split_ifs <;> omega
  exact encoded_witness_used44 base pivot pub shape platform payment compiled hcompile index variant lambda chi
    _ _ hcell.2 hcell.1

#print axioms model_trace_agreements44
end I3
