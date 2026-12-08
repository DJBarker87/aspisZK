import StorageAttachment
import PartsPathAttachment
import BankSources
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem trace_cells_value (platform : I1.PlatformWord64) limit
    (h : aspis_r0_writer_copies.TRACE_CELLS = ok limit) : limit = 16384#usize := by
  have hc : aspis_r0_writer_copies.TRACE_CELLS = ok 16384#usize := by
    unfold aspis_r0_writer_copies.TRACE_CELLS
    change UScalar.tryMk .Usize 16384 = ok 16384#usize
    rcases platform with hbits | hbits <;>
      simp [UScalar.tryMk,UScalar.tryMkOpt,UScalar.check_bounds,
        UScalar.max,UScalarTy.Usize_numBits_eq,hbits,Result.ofOption]
  rw [hc] at h
  exact (Result.ok_injective h).symm

/-- Full path-side native storage attachment, extracted from one bank-chain return. -/
theorem native_path_storage (platform : I1.PlatformWord64) w p sb lb mb
    (h : NativeStorage w p sb lb mb) :
    ∃ pt stable late merged,
      parts w p = ok pt ∧
      merged_banks_loop {start := 0#usize,«end» := 16384#usize} pt
        (Array.repeat 16384#usize 0#u32) (Array.repeat 16384#usize 0#u32) = ok (stable,late) ∧
      aspis_r0_writer_copies.merge_check stable late = ok true ∧
      ColumnsPostS7 stable sb ∧ columns late = ok lb ∧ ColumnsPostS7 merged mb ∧
      pt.blocks.val.length = 57 ∧
      (∀ h : Usize, h.val < 57 → rust_writer_chain w p h = ok pt.blocks.val[h.val]!) ∧
      ∃ cur left right,
        (∀ l, l < 24 → PathLevelReads w.bits cur left right pt.path l) ∧
        (∀ l : Usize, l.val < 24 → tree_cur_r w p l = ok cur[l.val]!) ∧
        (∀ l : Usize, l.val < 24 → children w p (pathNode l) = ok (left[l.val]!,right[l.val]!)) := by
  obtain ⟨sb0,mb0,base,hraw,hbase,hws,hwm⟩ := h
  obtain ⟨pt,st,lt,m,limit,hparts,hi,hloop,hcheck,_,hs,hl,hm⟩ := hraw
  have he := trace_cells_value platform limit hi
  subst limit
  obtain ⟨hlen,hblocks,cur,left,right,hpath,hcur,hchildren⟩ := parts_path_read platform w p pt hparts
  exact ⟨pt,st,lt,m,hparts,hloop,hcheck,⟨sb0,base,hs,hbase,hws⟩,hl,
    ⟨mb0,base,hm,hbase,hwm⟩,hlen,hblocks,cur,left,right,hpath,hcur,hchildren⟩

/-- Discharge the two consumed-call existence premises of physical transport from
this storage execution. Bank selection remains the actual returned Boolean. -/
theorem native_cell_read (platform : I1.PlatformWord64) w p sb lb mb
    (h : NativeStorage w p sb lb mb) (c r k : Usize)
    (hc : c.val < 16) (hr : r.val < 1024) (hk : k.val = c.val*1024+r.val)
    (hprotected : PartialWriterCellsS7Core.Protected c.val r.val) :
    ∃ pt b x,
      parts w p = ok pt ∧ late_row k = ok b ∧ physicalSource pt k b = ok x ∧
      (((if b then lb else sb)[c.val]!).val[r.val]!) = x := by
  obtain ⟨sb0,mb0,base,hraw,hbase,hws,hwm⟩ := h
  have eb := partial_base_valueS7 platform base hbase
  subst base
  obtain ⟨pt,st,lt,m,limit,hparts,hi,hloop,hcheck,hmerge,hs,hl,hm⟩ := hraw
  have he := trace_cells_value platform limit hi
  subst limit
  obtain ⟨b,x,hb,hx⟩ := bank_loop_sources pt _ _ st lt hloop k (by omega)
  have hcol : columns (if b then lt else st) = ok (if b then lb else sb0) := by
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> assumption
  have raw := physical_cell_transport platform pt st lt
    (if b then lb else sb0) c r k b x hc hr hk hloop hb hx hcol
  refine ⟨pt,b,x,hparts,hb,hx,?_⟩
  cases b with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at raw ⊢
    exact (PartialWriterCellsS7Core.protected_read platform sb0 sb hws c.val r.val hprotected).trans raw
  | true => simpa only [↓reduceIte] using raw

/-- Both accepted public entries supply the path-side attachment above, without
an additional all-state or cross-execution premise. -/
theorem accepted_path_storage (platform : I1.PlatformWord64) (c : I1.Compilation)
    (h : CompilationStorage c) :
    ∃ w p, NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1 ∧
      ∃ pt cur left right,
        parts w p = ok pt ∧
        (∀ l, l < 24 → PathLevelReads w.bits cur left right pt.path l) ∧
        (∀ l : Usize, l.val < 24 → tree_cur_r w p l = ok cur[l.val]!) ∧
        (∀ l : Usize, l.val < 24 → children w p (pathNode l) = ok (left[l.val]!,right[l.val]!)) := by
  obtain ⟨w,p,hs⟩ := h
  obtain ⟨pt,st,lt,m,hpt,_,_,_,_,_,_,_,cur,left,right,hpath,hcur,hchildren⟩ :=
    native_path_storage platform w p _ _ _ hs
  exact ⟨w,p,hs,pt,cur,left,right,hpt,hpath,hcur,hchildren⟩

#print axioms native_cell_read
#print axioms accepted_path_storage
end I2
