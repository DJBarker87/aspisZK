import compose4.ReturnLength

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

namespace V2.Compose.Step3
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample

def snapshot (cb : PoolCellBytes24) (cl : PoolCellLamports24) (a : AI) :
    account_write.AccountCopyV1 :=
  ⟨a.owner,cl a.lamports,alloc.slice.Slice.into_vec (cb a.data)⟩

/-- Repeated keys are allowed, including the vault in both transfer
legs. Exactly the same snapshot must be visible at every occurrence. -/
theorem entry_iff (cb : PoolCellBytes24) (cl : PoolCellLamports24) (a : Slice AI) :
    (∃ s, AccountsMatchState24 cb cl s a) ↔
      ∀ i ∈ a.val, ∀ j ∈ a.val, i.key = j.key → snapshot cb cl i = snapshot cb cl j := by
  constructor
  · rintro ⟨s,h⟩
    have eq (i : AI) (hi : i ∈ a.val) : snapshot cb cl i = s i.key := by
      obtain ⟨n,hn,rfl⟩ := List.getElem_of_mem hi
      obtain ⟨o,l,b⟩ := h n hn
      unfold snapshot
      rw [o,l,show alloc.slice.Slice.into_vec (cb a.val[n].data) = (s a.val[n].key).copied_data
        from alloc.vec.Vec.ext _ _ b]
    intro i hi j hj ij
    rw [eq i hi,eq j hj,ij]
  · intro h
    let s : State := fun key =>
      if hx : ∃ i ∈ a.val, i.key = key then snapshot cb cl hx.choose
      else ⟨key,0#u64,alloc.vec.Vec.new U8⟩
    refine ⟨s,?_⟩
    intro n hn
    have hx : ∃ i ∈ a.val, i.key = a.val[n].key :=
      ⟨_,List.getElem_mem hn,rfl⟩
    have eq : s a.val[n].key = snapshot cb cl a.val[n] := by
      unfold s
      rw [dite_eq_left hx]
      exact h _ hx.choose_spec.1 _ (List.getElem_mem hn) hx.choose_spec.2
    unfold AccountMatchesState24
    rw [eq]
    exact ⟨rfl,rfl,rfl⟩

theorem external_return {p q} (ok : AcceptedW24 p q) :
    ∃ ix infos pid bytes,
      account_write.invoke_for_return_data_v1 ix infos = .ok (.Ok (some (pid,bytes))) ∧
      alloc.vec.Vec.deref bytes = q.ret := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,_,cpi,_⟩ := ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,call,bytes⟩ := cpi
  exact ⟨_,_,_,_,call,bytes⟩

theorem no_step_without_return {p v cb rb cl sys s t k}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (missing : ∀ ix infos pid bytes, alloc.vec.Vec.deref bytes = response.to_slice →
      account_write.invoke_for_return_data_v1 ix infos ≠ .ok (.Ok (some (pid,bytes)))) :
    ¬ processAtW24 p v cb cl s t (.spend (withdrawal k)) := by
  intro run
  obtain ⟨_,_,_,_,h,ret⟩ := external_return
    ((processAtW24_sound sdk run).2.2 _ (List.mem_singleton_self _)).1
  exact missing _ _ _ _ ret h

#print axioms entry_iff
#print axioms external_return
#print axioms no_step_without_return
end V2.Compose.Step3
