import DecodeLoop
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_verify
open alloc.vec

def Decoded (b : Slice U8) (n : ℕ) (v : Vec Quintic) :=
  v.val.length = n ∧ ∀ j < n, ∃ d, v.val[j]? = some d ∧ CanonF d ∧ absF d = readF (bytes b.val) j

theorem decode_data (b : Slice U8) (n : ℕ) (len : b.val.length = 20*n)
    (out : Vec Quintic) (cnt : out.val.length = n) :
    ∃ ce v m, core.slice.Slice.chunks_exact b 20#usize = Result.ok ce ∧
      decode_f_slice_loop {iter := ce, count := 0#usize} out 0#u32 = Result.ok (v,m) ∧
      (clear31 m ↔ wordsOK (bytes b.val) (20*n)) ∧ (clear31 m → Decoded b n v) := by
  obtain ⟨xs,rem,chunked,card,part⟩ := chunk_list b 20#usize (by decide) n len
  have member (c : Slice U8) (hc : c ∈ xs) : c.val.length = 20 := by
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hc
    exact (part j c hj).1
  obtain ⟨v,m,ev,hv,hm⟩ := decode_loop xs rem 0#usize out 0#u32 (by simp [card,cnt]) member
  simp only [UScalar.ofNatCore_val_eq,List.take_zero,List.nil_append] at hv
  have equiv (j : ℕ) (c : Slice U8) (e : xs[j]? = some c) :
      CanonF (unpack c) ↔ groupOK b j := by
    rw [unpack_ok,(part j c e).2,UScalar.ofNatCore_val_eq]
    unfold groupOK
    apply forall_congr'
    intro r
    apply forall_congr'
    intro hr
    rw [slice_word _ _ _ _ (by omega)]
  refine ⟨_,v,m,chunked,ev,?_,?_⟩
  · rw [hm,groups_ok b n len]
    constructor
    · intro good j hj
      have e := List.getElem?_eq_getElem (show j < xs.length by omega)
      exact (equiv _ _ e).mp (good.2 _ (List.getElem_mem _))
    · intro good
      refine ⟨by rw [clear_bound]; decide,?_⟩
      intro c hc
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hc
      exact (equiv _ _ hj).mpr (good _ (card ▸ (List.getElem?_eq_some_iff.mp hj).choose))
  · intro good
    refine ⟨by simp [hv,card],fun j hj => ?_⟩
    have e := List.getElem?_eq_getElem (show j < xs.length by omega)
    refine ⟨_,by rw [hv,List.getElem?_map,e]; rfl,(hm.mp good).2 _ (List.getElem_mem _),?_⟩
    rw [unpack_value,(part j _ e).2,UScalar.ofNatCore_val_eq]
    unfold readF
    congr 1
    funext k
    rw [Nat.mul_zero,Nat.zero_add,slice_word _ _ _ _ (by omega)]

#print axioms decode_data
end
end V2.Refine
