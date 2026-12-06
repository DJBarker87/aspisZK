import PartsRead
import PhysicalTransport
import ReturnShapeS5
namespace I2.StorageRawS5Core
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open pair_forest_copy_builder pair_forest_trace
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

/-- Actual storage-chain returns, with no selector or source-value law. -/
def NativeStorage (w : RW) (p : RP)
    (sb lb mb : Array (alloc.vec.Vec aspis_core.field.M31) 16#usize) : Prop :=
  ∃ pt stable late merged limit,
    parts w p = ok pt ∧ aspis_r0_writer_copies.TRACE_CELLS = ok limit ∧
    merged_banks_loop {start := 0#usize, «end» := limit} pt
      (Array.repeat 16384#usize 0#u32) (Array.repeat 16384#usize 0#u32) = ok (stable,late) ∧
    aspis_r0_writer_copies.merge_check stable late = ok true ∧
    aspis_r0_writer_copies.merge_copy stable late = ok merged ∧
    columns stable = ok sb ∧ columns late = ok lb ∧ columns merged = ok mb

theorem banks_storage records out (h : CopyRecords.banks records = ok out) :
    ∀ banks, out = some banks →
      NativeStorage records.w records.p banks.stable banks.late banks.merged := by
  unfold CopyRecords.banks at h
  obtain ⟨⟨valid,s,l,m⟩,hm,h⟩ := I1.bind_returns _ _ _ h
  simp only [Aeneas.Std.uncurry] at h
  split at h
  · rename_i hv
    obtain ⟨sb,hs,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨lb,hl,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨mb,hmb,h⟩ := I1.bind_returns _ _ _ h
    cases Result.ok_injective h
    intro banks he
    cases he
    unfold merged_banks at hm
    obtain ⟨pt,hp,hm⟩ := I1.bind_returns _ _ _ hm
    obtain ⟨limit,hi,hm⟩ := I1.bind_returns _ _ _ hm
    obtain ⟨⟨s',l'⟩,hloop,hm⟩ := I1.bind_returns _ _ _ hm
    obtain ⟨check,hcheck,hm⟩ := I1.bind_returns _ _ _ hm
    obtain ⟨m',hmerge,hm⟩ := I1.bind_returns _ _ _ hm
    cases Result.ok_injective hm
    exact ⟨pt,s,l,m,limit,hp,hi,hloop,by simpa only [hv] using hcheck,hmerge,hs,hl,hmb⟩
  · cases Result.ok_injective h
    intro banks he
    cases he

/-- DRAFT code-determined source binding: retain the raw storage chain and
record the two actual emitted writes. Not a replacement for NativeStorage. -/
def NativeStoragePostPartialS5 (w : RW) (p : RP)
    (sb lb mb : Array (alloc.vec.Vec aspis_core.field.M31) 16#usize) : Prop :=
  ∃ sb0 mb0 base,
    NativeStorage w p sb0 lb mb0 ∧
    pair_forest_hiding.POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1 = ok base ∧
    fee_conservation.write_partial_bits sb0 base = ok sb ∧
    fee_conservation.write_partial_bits mb0 base = ok mb

/-- Old-to-new transport needs the two writer equations; identity is not assumed. -/
theorem native_storage_post_partialS5 (w : RW) (p : RP)
    (sb0 lb mb0 sb mb : Array (alloc.vec.Vec aspis_core.field.M31) 16#usize)
    (base : Usize) (hraw : NativeStorage w p sb0 lb mb0)
    (hbase : pair_forest_hiding.POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1 = ok base)
    (hs : fee_conservation.write_partial_bits sb0 base = ok sb)
    (hm : fee_conservation.write_partial_bits mb0 base = ok mb) :
    NativeStoragePostPartialS5 w p sb lb mb := ⟨sb0,mb0,base,hraw,hbase,hs,hm⟩

#print axioms banks_storage
#print axioms native_storage_post_partialS5
end I2.StorageRawS5Core
