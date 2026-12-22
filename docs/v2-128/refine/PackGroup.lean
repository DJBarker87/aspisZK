import PackFour
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24

open V2.Sound.IOP.Payment

theorem packed_group (s : State24) (v : Vector24) (hs : Represents24 s v)
    (g : Usize) (hg : g.val < 6) :
    ∃ q, external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut
      s g = Result.ok (q,s) ∧ CanonF q ∧ absF q = pack v g.val := by
  let i := Usize.wrapping_mul 4#usize g
  let j := Usize.wrapping_add i 4#usize
  have lim : 24 < UScalar.size .Usize := UScalar.hSize 24#usize
  have ei : i.val = 4*g.val := by
    rw [show i = _ from rfl,Usize.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
  have ej : j.val = 4*g.val+4 := by
    rw [show j = _ from rfl,Usize.wrapping_add_val_eq,UScalar.ofNatCore_val_eq,ei,Nat.mod_eq_of_lt (by omega)]
  have cut : ∃ u, core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Quintic)) s { start := i, «end» := j } =
        Result.ok u ∧ u.val = (s.val.drop (4*g.val)).take 4 := by
    simp [core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeUsizeSlice.index,Array.to_slice,Slice.length,List.slice,
      ei,ej,show 4*g.val+4 ≤ 24 by omega]
  obtain ⟨u,eu,ru⟩ := cut
  have read (k : Usize) (hk : k.val < 4) :
      ∃ q, Slice.index_usize u k = Result.ok q ∧ CanonF q ∧ absF q = v (4*g.val+k.val) := by
    have lt : 4*g.val+k.val < 24 := by omega
    let t : Fin 24 := ⟨4*g.val+k.val,lt⟩
    refine ⟨laneAt s t,?_,hs.1 t,hs.2 t⟩
    have size : 4*g.val+k.val < s.val.length := by rw [s.property]; exact lt
    simp [Slice.index_usize,ru,hk,List.getElem?_drop,
      List.getElem?_eq_getElem size,laneAt,t]
  obtain ⟨a,ea,ca,va⟩ := read 0#usize (by decide)
  obtain ⟨b,eb,cb,vb⟩ := read 1#usize (by decide)
  obtain ⟨c,ec,cc,vc⟩ := read 2#usize (by decide)
  obtain ⟨d,ed,cd,vd⟩ := read 3#usize (by decide)
  obtain ⟨q,eq,cq,rq⟩ := pack_four u a b c d ea eb ec ed ca cb cc cd
  refine ⟨q,?_,cq,?_⟩
  · unfold j i at eu
    simp only [external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut,
      eu,eq,bind_ok,bind_lift]
  · simp only [rq,va,vb,vc,vd,IOP.Payment.pack,Fin.sum_univ_four,UScalar.ofNatCore_val_eq]
    simp

#print axioms packed_group
end
end V2.Refine
