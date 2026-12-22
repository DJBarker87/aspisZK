import WriteRows
namespace V2.ClientProof.Matrix
open Aeneas Aeneas.Std AspisV2Client aspis_statement.poseidon24
open V2.Funds.BoundedCollision
open Perm (StateCanonical state24OfArray State24 internalRound24 intRc24 fullRound24 extRc24)
open Funds5P.InitState (array_index_usize_eq)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

def Each {n m : Usize} (t : Array (Array U32 n) m) := ∀ a ∈ t.val, Clean a.val

theorem stateClean (s : State) (h : StateCanonical s) : Clean s.val := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
  exact h ⟨j,by rw [s.property] at hj; exact hj⟩

theorem update {n : Usize} {α : Type} (p : α → Prop) (a : Array α n)
    (i : Usize) (v : α) (lt : i.val < n.val) (ha : ∀ x ∈ a.val, p x) (hv : p v) :
    ∃ b, Array.update a i v = .ok b ∧ ∀ x ∈ b.val, p x := by
  have e : i.val < a.val.length := by rw [a.property]; exact lt
  unfold Array.update
  have get : a[i]? = some a.val[i.val] := List.getElem?_eq_getElem e
  rw [get]
  refine ⟨_,rfl,?_⟩
  intro x h
  rw [Array.from_val] at h
  exact (List.mem_or_eq_of_mem_set h).elim (ha x) (fun eq => eq.symm ▸ hv)

theorem storeRow (rows : States) (i : Usize) (s : State)
    (lt : i.val < 12) (ok : Each rows) (cs : StateCanonical s) :
    ∃ rows', Array.update rows i s = .ok rows' ∧ Each rows' :=
  update (fun x : State => Clean x.val) rows i s lt ok (stateClean s cs)

theorem storeAux (aux : Aux) (q j : Usize) (st : State) (hq : q.val < 4)
    (hj : j.val < 3) (ha : Each aux) (cs : StateCanonical st) :
    ∃ x a b next, Array.index_usize st 0#usize = .ok x ∧
      Array.index_mut_usize aux q = .ok (a,aux.set q) ∧ Array.update a j x = .ok b ∧
      aux.set q b = next ∧ Each next := by
  obtain ⟨x,hx,mx⟩ := pick st 0#usize (by decide)
  obtain ⟨a,ea,ma⟩ := pick aux q hq
  obtain ⟨b,hb,cb⟩ := update (fun x : U32 => x.val < P24) a j x hj (ha a ma) (stateClean st cs x mx)
  refine ⟨x,a,b,aux.set q b,hx,by simp only [Array.index_mut_usize,ea,bind_tc_ok],hb,rfl,?_⟩
  intro v hv
  rw [Array.set_val_eq] at hv
  exact (List.mem_or_eq_of_mem_set hv).elim (ha v) (fun e => e.symm ▸ cb)

theorem internal (s : State) (i : Usize) (lt : i.val < 22) (cs : StateCanonical s) :
    ∃ rc t, Array.index_usize INTERNAL_24 i = .ok rc ∧ internal_round_24 s rc = .ok t ∧
      StateCanonical t ∧ state24OfArray t = internalRound24 (intRc24 i.val) (state24OfArray s) := by
  have e : internal_round_24 = AspisV2Pool.pair_forest_w24.internal_round_24_pool := by
    with_unfolding_all rfl
  have r : INTERNAL_24 = AspisV2Pool.aspis_statement.poseidon24.INTERNAL_24 := by
    with_unfolding_all rfl
  rw [e,r]
  obtain ⟨h,hr⟩ := Perm.internal_rc_match ⟨i.val,lt⟩
  dsimp only at h hr
  obtain ⟨t,ht,ct,et⟩ := Perm.internal_round_24_pool_spec s _ cs h
  refine ⟨_,t,?_,ht,ct,?_⟩
  · apply array_index_usize_eq
    exact List.getElem?_eq_getElem _
  rw [et,hr]

theorem external (s : State) (i : Usize) (last : Bool) (lt : i.val < 4) (cs : StateCanonical s) :
    ∃ rc t, Array.index_usize (if last then EXTERNAL_FINAL_24 else EXTERNAL_INITIAL_24) i = .ok rc ∧
      full_round_24 s rc = .ok t ∧ StateCanonical t ∧ state24OfArray t =
        fullRound24 (extRc24 (if last then 4+i.val else i.val)) (state24OfArray s) := by
  have a : EXTERNAL_INITIAL_24 = AspisV2Pool.aspis_statement.poseidon24.EXTERNAL_INITIAL_24 := by
    with_unfolding_all rfl
  have b : EXTERNAL_FINAL_24 = AspisV2Pool.aspis_statement.poseidon24.EXTERNAL_FINAL_24 := by
    with_unfolding_all rfl
  rw [full,a,b]
  cases last
  · obtain ⟨t,ht,ct,et⟩ := Perm.full_round_24_pool_spec s _ cs
      (fun j => (Perm.ext_initial_rc_match ⟨i.val,lt⟩ j).1)
    refine ⟨_,t,?_,ht,ct,?_⟩
    · apply array_index_usize_eq; exact List.getElem?_eq_getElem _
    rw [et]
    exact congrArg (fun rc => fullRound24 rc (state24OfArray s))
      (funext fun j => (Perm.ext_initial_rc_match ⟨i.val,lt⟩ j).2)
  obtain ⟨t,ht,ct,et⟩ := Perm.full_round_24_pool_spec s _ cs
    (fun j => (Perm.ext_final_rc_match ⟨i.val,lt⟩ j).1)
  refine ⟨_,t,?_,ht,ct,?_⟩
  · apply array_index_usize_eq; exact List.getElem?_eq_getElem _
  rw [et]
  exact congrArg (fun rc => fullRound24 rc (state24OfArray s))
    (funext fun j => (Perm.ext_final_rc_match ⟨i.val,lt⟩ j).2)

#print axioms external
#print axioms internal
end V2.ClientProof.Matrix
