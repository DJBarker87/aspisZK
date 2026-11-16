import AspisFirstBaseProduct
import AspisM31InverseRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- One actual tight-kernel scalar update. The bounds are internal query,
lane and scalar-accumulator invariants, not a premise about the fold result. -/
theorem first_base_update (l : Array U64 16#usize) (signed : Array U64 4#usize)
    (acc : Array U64 416#usize) (lane k j e : Usize) (count : Nat)
    (hlane : lane.val < 26) (hk : k.val < 4) (hj : j.val < e.val) (he : e.val ≤ 4)
    (hn : count < 3)
    (hl : (l.val[4*k.val+j.val]'(by simp; omega)).val < P)
    (hs : (signed.val[k.val]'(by simp; omega)).val ≤ 2147483650)
    (ha : (acc.val[16*lane.val+4*k.val+j.val]'(by simp; omega)).val ≤
      10737418238+count*4611686018427387900) :
    let base := Usize.wrapping_mul 16#usize lane
    let addr := Usize.wrapping_add (Usize.wrapping_add base (Usize.wrapping_mul 4#usize k)) j
    let u := U64.wrapping_add (acc.val[16*lane.val+4*k.val+j.val]'(by simp; omega))
      (U64.wrapping_mul (l.val[4*k.val+j.val]'(by simp; omega)) (signed.val[k.val]'(by simp; omega)))
    ∃ t,
      t.val = j.val+1 ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop1_loop0_loop0.body
        l signed base k ⟨j,e⟩ acc = Result.ok (.cont (⟨t,e⟩,Aeneas.Std.Array.set acc addr u)) ∧
      addr.val = 16*lane.val+4*k.val+j.val ∧
      u.val = (acc.val[16*lane.val+4*k.val+j.val]'(by simp; omega)).val +
        (l.val[4*k.val+j.val]'(by simp; omega)).val * (signed.val[k.val]'(by simp; omega)).val ∧
      u.val ≤ 10737418238+(count+1)*4611686018427387900 := by
  dsimp only
  obtain ⟨hb,hm,hkj,hbk,hat,_,_⟩ := first_base_indices lane k j hlane hk (by omega)
  obtain ⟨t,et,ht⟩ := usize_range_next_lt j e hj
  obtain ⟨hprod,hadd,hbound,hres⟩ := first_base_product
    (l.val[4*k.val+j.val]'(by simp; omega)) (signed.val[k.val]'(by simp; omega))
    (acc.val[16*lane.val+4*k.val+j.val]'(by simp; omega)) count hl hs hn ha
  refine ⟨t,et,?_,hat,hadd,hbound⟩
  have ll : l.val.length = 16 := by simp
  have ls : signed.val.length = 4 := by simp
  have la : acc.val.length = 416 := by simp
  have hsize : 65535 < Usize.size := by
    have hh := UScalar.hSize 65535#usize
    simpa only [UScalar.size_UScalarTyUsize,UScalar.ofNatCore_val_eq] using hh
  unfold aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop1_loop0_loop0.body
  simp only [ht,bind_ok,bind_lift]
  simp only [Array.index_usize,Array.update,Aeneas.Std.Array.set,
    Array.getElem?_Usize_eq,hkj,hat]
  simp (disch := omega) [List.getElem?_eq_getElem,Nat.mod_eq_of_lt]

#print axioms first_base_update
end AspisRefine
