import RowIndex42
import FieldTransport42
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

def encodedLane42 (v : Column QM31Exact 10) : alloc.vec.Vec aspis_core.field.QM31 :=
  alloc.vec.Vec.from (List.ofFn (fun r : Fin 1024 => emittedRep42 (v (rowBits42 r)))) (by
    simp only [List.length_ofFn]
    scalar_tac)

def encodeColumns42 (columns : Columns QM31Exact 10) : QColumns :=
  Array.make 29#usize (List.ofFn (fun l : Fin 29 => encodedLane42 (columns l))) (by simp only [List.length_ofFn]; rfl)

theorem encodedLane42_cell (v : Column QM31Exact 10) (r : Fin 1024) :
    absQM31 ((encodedLane42 v).val[r.val]!) = v (rowBits42 r) := by
  simp only [encodedLane42, alloc.vec.Vec.from_val]
  rw [getElem!_pos _ _ (by simpa only [List.length_ofFn] using r.isLt)]
  simp only [List.getElem_ofFn, abs_emittedRep42]

theorem encodeColumns42_lane (columns : Columns QM31Exact 10) (l : Fin 29) :
    (encodeColumns42 columns)[l.val]! = encodedLane42 (columns l) := by
  simp only [encodeColumns42, Array.getElem!_Nat_eq, Array.make_val]
  rw [getElem!_pos _ _ (by simpa only [List.length_ofFn] using l.isLt)]
  simp only [List.getElem_ofFn]

theorem rowEquiv42_apply (r : Fin 1024) : rowEquiv42 r = rowBits42 r := rfl

theorem qm31_list_get_coherent42 (a : List aspis_core.field.QM31) (i : Nat) :
    @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 (fun a i => i < a.length)
      _ I3SumProducts.instInhabitedRustQM31_i3SumProductsFullCorrespondence a i =
    @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 (fun a i => i < a.length)
      _ qm31InhabitedI3 a i := by
  rw [qm31_inhabited_coherent]

attribute [local irreducible] encodedLane42 encodeColumns42 rowEquiv42 rowBits42

theorem encodeColumns42_cells (columns : Columns QM31Exact 10) (l : Fin 29) (r : Fin 10 → Bool) :
    colCell23 (encodeColumns42 columns) l.val (rowIndex39 r) = columns l r := by
  unfold colCell23
  rw [encodeColumns42_lane, rowIndex_inverse42]
  have he : rowBits42 (rowEquiv42.symm r) = r :=
    (rowEquiv42_apply (rowEquiv42.symm r)).symm.trans (rowEquiv42.apply_symm_apply r)
  rw [←qm31_list_get_coherent42]
  exact (encodedLane42_cell (columns l) (rowEquiv42.symm r)).trans (congrArg (columns l) he)

#print axioms encodeColumns42_cells
#print axioms encodeColumns42_lane
end I3
