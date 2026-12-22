import Absorb
namespace V2.ClientProof
open Aeneas Aeneas.Std AspisV2Client aspis_statement.poseidon24
open V2.Funds.BoundedCollision
open Perm (State24 StateCanonical state24OfArray)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

private theorem core_cmp_min_usize (a b : Usize) :
    core.cmp.min core.cmp.OrdUsize a b = Result.ok (if a.val ≤ b.val then a else b) := by
  simp only [core.cmp.min, core.cmp.impls.OrdUsize.min, liftFun2]
  by_cases h : b < a
  · have hv : ¬ (a.val ≤ b.val) := by change b.val < a.val at h; omega
    simp [h, hv]
  · have hv : a.val ≤ b.val := by change ¬ (b.val < a.val) at h; omega
    simp [h, hv]

def initial (dom : M24) (len : Nat) : State24 :=
  fun i => if i.val = 15 then len else if i.val = 14 then dom else 0

def sponge (dom : M24) (xs : List U32) : State24 :=
  let first := Perm.permute24 (absorb (initial dom xs.length) xs 0 (min 14 xs.length))
  if xs.length ≤ 14 then first
  else Perm.permute24 (absorb first xs 14 (xs.length-14))

private theorem step (s : Slice U32) (st : State) (off stop : Usize)
    (can : StateCanonical st) (clean : Clean s.val) (len : s.val.length ≤ 24)
    (lt : off.val < s.val.length) (eq : stop.val = min (off.val+14) s.val.length) :
    ∃ t, hash_fields_state_24_loop0 s st off = hash_fields_state_24_loop0 s t stop ∧
      StateCanonical t ∧ state24OfArray t =
        Perm.permute24 (absorb (state24OfArray st) s.val off.val (stop.val-off.val)) := by
  obtain ⟨u,hu,_,eu⟩ := absorbBlock s st off stop can clean (by omega) (by omega) (by omega) (by omega)
  obtain ⟨t,ht,ct,et⟩ := permutation u
  have yes : off < s.len := lt
  have sz : s.len.val = s.val.length := rfl
  have plus : (Usize.wrapping_add off POSEIDON24_RATE).val = off.val+14 :=
    by unfold POSEIDON24_RATE; exact smallAdd (b := 14#usize) (by change off.val+14 ≤ 64; omega)
  have stopEq : core.cmp.min core.cmp.OrdUsize (Usize.wrapping_add off POSEIDON24_RATE)
      s.len = .ok stop := by
    rw [core_cmp_min_usize]
    apply congrArg Result.ok
    apply UScalar.eq_of_val_eq
    split <;> omega
  refine ⟨t,?_,ct,by rw [et,eu]⟩
  unfold hash_fields_state_24_loop0
  rw [loop.eq_1]
  simp only [hash_fields_state_24_loop0.body,yes,ite_true,lift,bind_ok,stopEq,hu,ht]

private theorem stopAt (s : Slice U32) (t : State) :
    hash_fields_state_24_loop0 s t s.len = .ok t := by
  unfold hash_fields_state_24_loop0
  rw [loop.eq_1]
  simp only [hash_fields_state_24_loop0.body,lt_self_iff_false,ite_false,bind_ok]

theorem start (s : Slice U32) (dom : U32) (hd : dom.val < P24)
    (lo : 0 < s.val.length) (hi : s.val.length ≤ 24) :
    ∃ t, hash_fields_state_24 dom s = hash_fields_state_24_loop0 s t 0#usize ∧
      StateCanonical t ∧ state24OfArray t = initial dom.val s.val.length := by
  have n : (UScalar.cast .U32 s.len).val = s.val.length := by
    have e : s.len.val = s.val.length := rfl
    rw [← e]; apply UScalar.cast_val_mod_pow_of_inBounds_eq; scalar_tac
  have z : aspis_core.field.M31.ZERO = 0#u32 := by with_unfolding_all rfl
  have plus : Usize.wrapping_add POSEIDON24_RATE 1#usize = 15#usize := by
    apply UScalar.eq_of_val_eq
    rw [smallAdd (by unfold POSEIDON24_RATE; decide)]
    unfold POSEIDON24_RATE; rfl
  have nz : core.slice.Slice.is_empty s = .ok false := by
    simp [core.slice.Slice.is_empty,List.ne_nil_of_length_pos lo]
  let base := Array.repeat 24#usize aspis_core.field.M31.ZERO
  have wr : ∃ t : State, Array.update base POSEIDON24_RATE dom = .ok t ∧
      t.val = base.val.set 14 dom := by
    simp [Array.update,base.property,POSEIDON24_RATE,Array.from_val]
  obtain ⟨t,ht,et⟩ := wr
  have htlen : (15#usize).val < t.val.length := by rw [t.property]; decide
  have read : Array.index_usize t 15#usize = .ok (getElem t.val (15#usize).val htlen) :=
    Funds5P.InitState.array_index_usize_eq _ _ _ (List.getElem?_eq_getElem (by rw [t.property]; decide))
  refine ⟨t.set 15#usize (UScalar.cast .U32 s.len),?_,?_,?_⟩
  · unfold base at ht
    simp only [hash_fields_state_24,ht,bind_ok,plus,lift,Array.index_mut_usize,read,bind_tc_ok,
      uncurry,nz,Bool.false_eq_true,ite_false]
  · intro i
    simp only [Array.set_val_eq,UScalar.ofNatCore_val_eq,et,List.getElem_set,base,
      Array.repeat,Array.from_val,List.getElem_replicate,z]
    split
    · rw [n]; unfold P24; omega
    split
    · exact hd
    decide
  funext i
  simp only [state24OfArray,Array.set_val_eq,UScalar.ofNatCore_val_eq,et,List.getElem_set,base,
    Array.repeat,Array.from_val,List.getElem_replicate,z,initial,eq_comm (a := 15),eq_comm (a := 14)]
  split
  · rw [n]
  split
  · rfl
  rfl

theorem hashState (s : Slice U32) (dom : U32) (hd : dom.val < P24)
    (clean : Clean s.val) (lo : 0 < s.val.length) (hi : s.val.length ≤ 24) :
    ∃ t, hash_fields_state_24 dom s = .ok t ∧ StateCanonical t ∧
      state24OfArray t = sponge dom.val s.val := by
  obtain ⟨t,ht,ct,et⟩ := start s dom hd lo hi
  have n : s.len.val = s.val.length := rfl
  have z : (0#usize).val = 0 := rfl
  have k : (14#usize).val = 14 := rfl
  by_cases h : s.val.length ≤ 14
  · obtain ⟨u,hu,cu,eu⟩ := step s t 0#usize s.len ct clean hi lo (by omega)
    exact ⟨u,ht.trans (hu.trans (stopAt s u)),cu,by
      rw [eu,et,n,z,Nat.sub_zero,sponge,ite_eq_left h,min_eq_right h]⟩
  obtain ⟨u,hu,cu,eu⟩ := step s t 0#usize 14#usize ct clean hi lo (by omega)
  obtain ⟨v,hv,cv,ev⟩ := step s u 14#usize s.len cu clean hi (by omega) (by omega)
  exact ⟨v,ht.trans (hu.trans (hv.trans (stopAt s v))),cv,by
    rw [ev,eu,et,n,k,z,Nat.sub_zero,sponge,ite_eq_right h,min_eq_left (by omega)]⟩

#print axioms hashState
end V2.ClientProof
