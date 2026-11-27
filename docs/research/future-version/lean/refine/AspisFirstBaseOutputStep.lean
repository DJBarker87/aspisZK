import AspisFirstBaseFinish
import AspisGeometryNoWrap
import AspisM31InverseRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

def firstBaseOutputAt (out : alloc.vec.Vec (Array aspis_core.field.QM31 4#usize))
    (a : Fin 26) (b : Fin 4) : aspis_core.field.QM31 :=
  ((out.val.getD a.val (Array.repeat 4#usize aspis_core.field.QM31.ZERO)).val.getD b.val aspis_core.field.QM31.ZERO)

/-- One actual output conversion. No raw-limb bound is needed because k_of is
total on u64. All source address operations are proved nonwrapping. -/
theorem first_base_output_step (acc : Array U64 416#usize) (raw : alloc.vec.Vec U64)
    (out : alloc.vec.Vec (Array aspis_core.field.QM31 4#usize))
    (lane k e : Usize) (hr : raw.val = acc.val) (hl : lane.val < 26)
    (hk : k.val < e.val) (he : e.val ≤ 4) (hlen : out.val.length = 26) :
    ∃ next result, next.val = k.val+1 ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight_loop0_loop0.body
        raw lane ⟨k,e⟩ out = Result.ok (.cont (⟨next,e⟩,result)) ∧
      result.val.length = 26 ∧
      CanonQM31 (firstBaseOutputAt result ⟨lane.val,hl⟩ ⟨k.val,by omega⟩) ∧
      absQM31 (firstBaseOutputAt result ⟨lane.val,hl⟩ ⟨k.val,by omega⟩) =
        firstBaseValue acc ⟨lane.val,hl⟩ ⟨k.val,by omega⟩ ∧
      ∀ a : Fin 26, ∀ b : Fin 4, a.val ≠ lane.val ∨ b.val ≠ k.val →
        firstBaseOutputAt result a b = firstBaseOutputAt out a b := by
  have hk4 : k.val < 4 := by omega
  let a : Fin 26 := ⟨lane.val,hl⟩
  let b : Fin 4 := ⟨k.val,by omega⟩
  let x := Array.make 4#usize [firstBaseAt acc a b ⟨0,by decide⟩,firstBaseAt acc a b ⟨1,by decide⟩,
    firstBaseAt acc a b ⟨2,by decide⟩,firstBaseAt acc a b ⟨3,by decide⟩]
  obtain ⟨q,hq,cq,eq⟩ := first_k_of_refines x
  obtain ⟨next,en,ht⟩ := usize_range_next_lt k e hk
  let row := out.val[lane.val]'(by omega)
  let result := alloc.vec.Vec.set out lane (Aeneas.Std.Array.set row k q)
  have hb : (Usize.wrapping_mul 16#usize lane).val = 16*lane.val := by
    rw [geometry_small_mul,UScalar.ofNatCore_val_eq]
    change 16*lane.val < 4294967296
    omega
  have hm : (Usize.wrapping_mul 4#usize k).val = 4*k.val := by
    rw [geometry_small_mul,UScalar.ofNatCore_val_eq]
    change 4*k.val < 4294967296
    omega
  let addr0 := Usize.wrapping_add (Usize.wrapping_mul 16#usize lane) (Usize.wrapping_mul 4#usize k)
  have hat : addr0.val = 16*lane.val+4*k.val := by
    dsimp only [addr0]
    rw [geometry_small_add,hb,hm]
    rw [hb,hm]
    omega
  have addr (j : Usize) (hj : j.val < 4) :
      (Usize.wrapping_add addr0 j).val = 16*lane.val+4*k.val+j.val := by
    rw [geometry_small_add,hat]
    rw [hat]
    omega
  have lenraw : raw.val.length = 416 := by rw [hr]; simp
  have ar (j : Usize) (hj : j.val < 416) :
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) raw j =
        Result.ok (raw.val[j.val]'(by omega)) := by
    simp [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize,lenraw,hj]
  have r0 := ar addr0 (by rw [hat]; omega)
  have r1 := ar (Usize.wrapping_add addr0 1#usize) (by
    rw [addr _ (by decide)]; simp only [UScalar.ofNatCore_val_eq]; omega)
  have r2 := ar (Usize.wrapping_add addr0 2#usize) (by
    rw [addr _ (by decide)]; simp only [UScalar.ofNatCore_val_eq]; omega)
  have r3 := ar (Usize.wrapping_add addr0 3#usize) (by
    rw [addr _ (by decide)]; simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [hr,hat,addr 1#usize (by decide),addr 2#usize (by decide),addr 3#usize (by decide),
    UScalar.ofNatCore_val_eq] at r0 r1 r2 r3
  dsimp only [addr0] at r0 r1 r2 r3
  have outat : firstBaseOutputAt result a b = q := by
    simp (disch := omega) [firstBaseOutputAt,result,alloc.vec.Vec.set_val_eq,Aeneas.Std.Array.set_val_eq,
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,List.getElem?_set,a,b,row,hlen,hk4]
  refine ⟨next,result,en,?_,?_,?_,?_,?_⟩
  · unfold aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight_loop0_loop0.body
    simp! only [ht,bind_ok,bind_lift]
    simp! only [r0,r1,r2,r3,bind_ok]
    with_unfolding_all change (Aeneas.Std.bind
      (aspis_r1_cost_probe.verifier.candidate.one_tx.k_of x) _) = _
    rw [hq,bind_ok]
    simp! only [alloc.vec.Vec.index_mut_slice_index,alloc.vec.Vec.index_mut_usize]
    simp [alloc.vec.Vec.index_usize,hlen,hl,Array.update,Array.index_usize,
      result,row,show k.val < 4 by omega]
    rfl
  · simp [result,alloc.vec.Vec.set_val_eq,hlen]
  · rw [show firstBaseOutputAt result ⟨lane.val,hl⟩ ⟨k.val,by omega⟩ = q from outat]
    exact cq
  · rw [show firstBaseOutputAt result ⟨lane.val,hl⟩ ⟨k.val,by omega⟩ = q from outat,eq]
    rfl
  · intro aa bb hab
    have ha := aa.isLt
    have hbb := bb.isLt
    rcases hab with hab|hab
    · simp (disch := omega) [firstBaseOutputAt,result,alloc.vec.Vec.set_val_eq,
        Aeneas.Std.Array.set_val_eq,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,List.getElem?_set,hlen,row,hab,Ne.symm hab]
    · by_cases h : lane.val = aa.val
      · simp (disch := omega) [firstBaseOutputAt,result,alloc.vec.Vec.set_val_eq,
          Aeneas.Std.Array.set_val_eq,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,List.getElem?_set,hlen,row,h,hab,Ne.symm hab]
      · simp (disch := omega) [firstBaseOutputAt,result,alloc.vec.Vec.set_val_eq,
          Aeneas.Std.Array.set_val_eq,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,List.getElem?_set,hlen,row,h]

#print axioms first_base_output_step
end AspisRefine
