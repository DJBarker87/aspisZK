import TupleRead12
import EndpointRead9
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
local instance : Inhabited PoolV1PairTupleLimbV1 := ⟨.Zero⟩
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem tuple_small12 (platform : I1.PlatformWord64) row start count tuple
    (hr : row.val < 864) (hc : count.val ≤ 16)
    (h : aspis_statement.pool_v1.pair_trace.tuple_cells row start count false = ok tuple) :
    translate_aux_tuple tuple = ok tuple := by
  rw [legacy_tuple_cells_eq_forest10] at h
  obtain ⟨out,ho,he⟩ := tuple_cells_bank row start count false tuple h
  have rowval : (UScalar.cast .U16 row).val = row.val := by
    simp only [UScalar.cast_val_eq,UScalarTy.numBits]
    rw [Nat.mod_eq_of_lt (by omega)]
  apply translate_tuple_identity12 tuple
  · rw [he]
    simpa only using rowval ▸ hr
  · intro limb hl
    obtain ⟨i,hi,helem⟩ := List.mem_iff_getElem.mp hl
    have ib : i < 16 := by simpa [Array.length] using hi
    have iv := usizen9_val i (by omega)
    have read := tuple_cells_read12 platform row start count tuple hc h (usizen9 i) (by rw [iv]; exact ib)
    have eq : tuple.limbs[(usizen9 i).val]! = limb := by
      rw [iv,Array.getElem!_Nat_eq,List.getElem!_of_getElem? (List.getElem?_eq_getElem hi)]
      exact helem
    rw [eq] at read
    rw [read]
    split
    · simp only [pathTupleLimb,SmallLimb12,rowval]
      exact hr
    · trivial

#print axioms tuple_small12
end I2
