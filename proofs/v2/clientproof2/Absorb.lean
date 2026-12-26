import ClientPermutation
namespace V2.ClientProof
open Aeneas Aeneas.Std AspisV2Client aspis_statement.poseidon24
open V2.Funds.BoundedCollision
open Perm (State24 StateCanonical state24OfArray)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

def bump (z : State24) (k : Nat) (x : M24) : State24 :=
  fun j => if j.val = k then z j + x else z j

theorem addLane (st : State) (i : Usize) (x : U32) (hi : i.val < 24)
    (can : StateCanonical st) (hx : x.val < P24) :
    ∃ a v t, Array.index_usize st i = .ok a ∧ aspis_core.field.M31.add a x = .ok v ∧
      Array.update st i v = .ok t ∧ StateCanonical t ∧
      state24OfArray t = bump (state24OfArray st) i.val x.val := by
  have lt : i.val < st.val.length := by rw [st.property]; exact hi
  let a := st.val[i.val]
  have ha : a.val < P24 := can ⟨_,hi⟩
  obtain ⟨v,hv,cv,eq⟩ := Perm.m31_add_spec ha hx
  have plus : aspis_core.field.M31.add a x = .ok v := by
    have h : aspis_core.field.M31.add = AspisV2Pool.aspis_core.field.M31.add := by
      with_unfolding_all rfl
    rw [h,hv]
  have upd : ∃ t : State, Array.update st i v = .ok t ∧ t.val = st.val.set i.val v := by
    simp [Array.update,List.getElem?_eq_getElem lt,Array.from_val]
  obtain ⟨t,ht,et⟩ := upd
  refine ⟨a,v,t,Funds5P.InitState.array_index_usize_eq _ _ _
    (List.getElem?_eq_getElem lt),plus,ht,?_,?_⟩
  · intro j
    simp only [et,List.getElem_set]
    split
    · exact cv
    · exact can j
  funext j
  simp only [state24OfArray,et,List.getElem_set,bump]
  by_cases e : j.val = i.val
  · simp only [e,ite_true]; exact eq
  · simp only [e,Ne.symm e,ite_false]

def wordAt (xs : List U32) (i : Nat) : M24 := ((xs[i]?.getD 0#u32).val : M24)
def absorb (z : State24) (xs : List U32) (off n : Nat) : State24 :=
  fun j => if j.val < n then z j + wordAt xs (off+j.val) else z j

theorem smallAdd {a b : Usize} (h : a.val + b.val ≤ 64) :
    (Usize.wrapping_add a b).val = a.val+b.val := by
  have sz : 64 < UScalar.size .Usize := UScalar.hSize 64#usize
  rw [Usize.wrapping_add_val_eq,Nat.mod_eq_of_lt (by omega)]

def Clean (xs : List U32) := ∀ x ∈ xs, x.val < P24

theorem absorbBlock (s : Slice U32) (st : State) (off stop : Usize)
    (can : StateCanonical st) (clean : Clean s.val)
    (a : off.val ≤ stop.val) (b : stop.val ≤ s.val.length)
    (c : stop.val ≤ 24) (d : stop.val ≤ off.val + 14) :
    ∃ t, hash_fields_state_24_loop0_loop0 s st off stop 0#usize = .ok t ∧
      StateCanonical t ∧ state24OfArray t =
        absorb (state24OfArray st) s.val off.val (stop.val-off.val) := by
  let inv := fun n (p : State × Usize) => off.val + p.2.val + n = stop.val ∧
    StateCanonical p.1 ∧ state24OfArray p.1 = absorb (state24OfArray st) s.val off.val p.2.val
  unfold hash_fields_state_24_loop0_loop0
  refine Perm.aeneas_loop_spec _ inv _ ?_ ?_ (stop.val-off.val) _ ?_
  · rintro n ⟨u,i⟩ ⟨e,cu,eu⟩
    change off.val+i.val+(n+1) = stop.val at e
    have hadd := smallAdd (a := off) (b := i) (by omega)
    have lt : Usize.wrapping_add off i < stop := by change _ < stop.val; omega
    have ii : off.val+i.val < s.val.length := by omega
    let x := s.val[off.val+i.val]
    have read : Slice.index_usize s (Usize.wrapping_add off i) = .ok x := by
      unfold Slice.index_usize
      simp [hadd,ii,x]
    obtain ⟨z,v,t,hz,hv,ht,ct,et⟩ := addLane u i x (by omega) cu (clean x (List.getElem_mem ii))
    refine ⟨(t,Usize.wrapping_add i 1#usize),?_,?_,ct,?_⟩
    · simp only [hash_fields_state_24_loop0_loop0.body,lift,bind_ok,lt,ite_true,hz,read,hv,ht]
    · dsimp only
      rw [smallAdd (by change i.val+1 ≤ 64; omega),UScalar.ofNatCore_val_eq]
      omega
    dsimp only at eu ⊢
    rw [et,eu,smallAdd (by change i.val+1 ≤ 64; omega),UScalar.ofNatCore_val_eq]
    funext j
    unfold bump absorb
    by_cases hj : j.val = i.val
    · simp only [hj,ite_true,lt_self_iff_false,ite_false,Nat.lt_succ_self,wordAt,
        List.getElem?_eq_getElem ii,Option.getD_some,x]
    simp only [hj,ite_false,show j.val < i.val+1 ↔ j.val < i.val by omega]
  · rintro ⟨u,i⟩ ⟨e,cu,eu⟩
    change off.val+i.val+0 = stop.val at e
    have hadd := smallAdd (a := off) (b := i) (by omega)
    have done : ¬ Usize.wrapping_add off i < stop := by change ¬ _ < stop.val; omega
    refine ⟨u,?_,cu,?_⟩
    · simp only [hash_fields_state_24_loop0_loop0.body,lift,bind_ok,done,ite_false]
    rw [show stop.val-off.val = i.val by omega]
    exact eu
  exact ⟨by change off.val+0+_ = _; omega,can,by funext j; simp [absorb]⟩

#print axioms addLane
#print axioms absorbBlock
end V2.ClientProof
