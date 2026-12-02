import RegistryBankRead6
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_statement.pool_v1.pair_trace
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

def registryBankKind (r : Nat) : PoolV1PairTraceBankV1 :=
  if intendedLate r then .Late else .Stable

def bankByKind (sb lb : Array (alloc.vec.Vec aspis_core.field.M31) 16#usize) :
    PoolV1PairTraceBankV1 → Array (alloc.vec.Vec aspis_core.field.M31) 16#usize
  | .Stable => sb
  | .Late => lb

theorem native_registry_read (platform : I1.PlatformWord64) w p sb lb mb
    (h : NativeStorage w p sb lb mb) (c r k : Usize)
    (hc : c.val < 16) (hr : r.val < 1024) (hk : k.val = c.val*1024+r.val)
    (hprotected : PartialWriterCellsS7Core.Protected c.val r.val) :
    ∃ pt b x, parts w p = ok pt ∧ late_row k = ok b ∧ physicalSource pt k b = ok x ∧
      (((bankByKind sb lb (registryBankKind r.val))[c.val]!).val[r.val]!) = x := by
  obtain ⟨sb0,mb0,base,hraw,hbase,hws,hwm⟩ := h
  have eb := partial_base_valueS7 platform base hbase
  subst base
  obtain ⟨pt,st,lt,m,limit,hparts,hi,hloop,hcheck,hmerge,hs,hl,hm⟩ := hraw
  have he := trace_cells_value platform limit hi
  subst limit
  obtain ⟨b,x,hb,hx⟩ := bank_loop_sources pt _ _ st lt hloop k (by omega)
  refine ⟨pt,b,x,hparts,hb,hx,?_⟩
  have read := registry_bank_read platform pt st lt sb0 lb c r k b x hc hr hk hloop hcheck hb hx hs hl
  unfold registryBankKind
  cases he : intendedLate r.val with
  | false =>
    simp only [he,Bool.false_eq_true,↓reduceIte,bankByKind] at read ⊢
    exact (PartialWriterCellsS7Core.protected_read platform sb0 sb hws c.val r.val hprotected).trans read
  | true => simpa only [he,↓reduceIte,bankByKind] using read

/-- The exact BankKind expression consumed by the emitted tuple constructor. -/
theorem tuple_cells_bank (row start count : Usize) tweak tuple
    (h : aspis_statement.pool_v1.pair_forest_trace.tuple_cells row start count tweak = ok tuple) :
    ∃ limbs,
      aspis_statement.pool_v1.pair_forest_trace.tuple_cells_loop
        {start := 0#usize,«end» := count} row start count tweak
        (registryBankKind row.val)
        (Array.repeat 16#usize PoolV1PairTupleLimbV1.Zero) = ok limbs ∧
      tuple = {row := UScalar.cast .U16 row, limbs := limbs} := by
  unfold aspis_statement.pool_v1.pair_forest_trace.tuple_cells at h
  have kind : (if 544#usize ≤ row then
      (if row < 864#usize then ok PoolV1PairTraceBankV1.Late else ok .Stable)
      else ok .Stable) = ok (registryBankKind row.val) := by
    unfold registryBankKind intendedLate
    by_cases hlo : 544 ≤ row.val <;> by_cases hhi : row.val < 864 <;>
      simp [show (544#usize ≤ row) ↔ 544 ≤ row.val from Iff.rfl,
        show (row < 864#usize) ↔ row.val < 864 from Iff.rfl,hlo,hhi]
  rw [kind] at h
  simp only [bind_ok] at h
  obtain ⟨limbs,hl,h⟩ := I1.bind_returns _ _ _ h
  simp only [lift,bind_ok] at h
  exact ⟨limbs,hl, (Result.ok_injective h).symm⟩

#print axioms native_registry_read
#print axioms tuple_cells_bank
end I2
