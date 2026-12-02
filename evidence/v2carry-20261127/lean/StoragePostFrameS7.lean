import StoragePostCompilerS5
import PartialWriterCellsS7Core

/-! Source storage binding after both emitted partial writers. These names are
separate from the old full-array NativeStorage. LEAD TO CONFIRM binding. -/
namespace I2.StoragePostFrameS7
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1 pair_forest_copy_builder pair_forest_trace
open PartialWriterFrameS7Core PartialWriterCellsS7Core
set_option autoImplicit false

/-- A successful literal compilation supplies both prewriter banks, exact
writer calls, and a frame at every cell outside the emitted protected set. -/
theorem compile_storage_framed input out rec chg pub anchor snapshot c
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c)) :
    ∃ records sb0 mb0 base,
      CopyRecords.new input out rec chg snapshot pub.asset = ok records ∧
      StorageRawS5Core.NativeStorage records.w records.p sb0 c.trace.late mb0 ∧
      pair_forest_hiding.POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1 = ok base ∧
      fee_conservation.write_partial_bits sb0 base = ok c.trace.stable.c1 ∧
      fee_conservation.write_partial_bits mb0 base = ok c.semantic_c1.c1 ∧
      Frame base sb0 c.trace.stable.c1 ∧ Frame base mb0 c.semantic_c1.c1 := by
  obtain ⟨records,hr,sb0,mb0,base,hraw,hbase,hs,hm⟩ :=
    StoragePostCompilerS5.compile_storage_postS5 input out rec chg pub anchor snapshot c h
  exact ⟨records,sb0,mb0,base,hr,hraw,hbase,hs,hm,
    write_partial_bits_frame _ _ _ hs,write_partial_bits_frame _ _ _ hm⟩

/-- Any raw read transports through a successful writer at a protected cell.
No writer identity or changed value at a touched cell is assumed. -/
theorem transport_read (platform : I1.PlatformWord64) (a b : Bank)
    (h : fee_conservation.write_partial_bits a 1008#usize = ok b)
    (column row : Nat) (hp : Protected column row) (x : aspis_core.field.M31)
    (hx : (a[column]!).val[row]! = x) : (b[column]!).val[row]! = x :=
  (protected_read platform a b h column row hp).trans hx

#print axioms compile_storage_framed
#print axioms transport_read
end I2.StoragePostFrameS7
