import WriteRate
namespace V2.ClientProof.Matrix
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_trace
open aspis_statement.poseidon24
open V2.Funds.BoundedCollision
open Perm (StateCanonical state24OfArray digest24OfArray DigestCanonical digestOfState24)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
private theorem core_cmp_min_usize (a b : Usize) :
    core.cmp.min core.cmp.OrdUsize a b = Result.ok (if a.val ≤ b.val then a else b) := by
  simp only [core.cmp.min, core.cmp.impls.OrdUsize.min, liftFun2]
  by_cases h : b < a
  · have hv : ¬ (a.val ≤ b.val) := by change b.val < a.val at h; omega
    simp [h, hv]
  · have hv : a.val ≤ b.val := by change ¬ (b.val < a.val) at h; omega
    simp [h, hv]

theorem feed (s : Slice U32) (t : CTrace) (k count : Usize) (st : State) (off stop : Usize)
    (ht : Good t) (room : k.val + count.val < 57)
    (can : StateCanonical st) (clean : Clean s.val) (len : s.val.length ≤ 24)
    (lt : off.val < s.val.length) (eq : stop.val = min (off.val+14) s.val.length) :
    ∃ u v, write_sponge_state_24_loop0 t k s st count off =
      write_sponge_state_24_loop0 u k s v (Usize.wrapping_add count 1#usize) stop ∧
      Good u ∧ StateCanonical v ∧ state24OfArray v =
        Perm.permute24 (absorb (state24OfArray st) s.val off.val (stop.val-off.val)) := by
  obtain ⟨a,ha,ca,ea⟩ := fill s off stop clean (by omega) (by omega) (by omega) (by omega)
  obtain ⟨v,u,hv,gu,cv,ev⟩ := block t (Usize.wrapping_add k count) st a ht
    (by rw [smallAdd (by omega)]; exact room) can ca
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
  refine ⟨u,v,?_,gu,cv,?_⟩
  · unfold write_sponge_state_24_loop0
    rw [loop.eq_1]
    simp only [write_sponge_state_24_loop0.body,yes,ite_true,lift,bind_ok,stopEq,ha,hv,uncurry]
  rw [ev]
  congr 1
  funext i
  unfold absorb
  by_cases h : i.val < 14
  · simp only [h,ite_true,Nat.zero_add,ea i.val h]
    split <;> simp
  rw [ite_eq_right h,ite_eq_right (by omega)]

theorem stopAt (s : Slice U32) (t : CTrace) (k count : Usize) (st : State) :
    write_sponge_state_24_loop0 t k s st count s.len = .ok (st,t) := by
  unfold write_sponge_state_24_loop0
  rw [loop.eq_1]
  simp only [write_sponge_state_24_loop0.body,lt_self_iff_false,ite_false,bind_ok]

theorem beginWrite (s : Slice U32) (dom : U32) (hd : dom.val < P24)
    (t : CTrace) (k : Usize) (hi : s.val.length ≤ 24) :
    ∃ u, write_sponge_state_24 t k dom s = write_sponge_state_24_loop0 t k s u 0#usize 0#usize ∧
      StateCanonical u ∧ state24OfArray u = initial dom.val s.val.length := by
  have n : (UScalar.cast .U32 s.len).val = s.val.length := by
    have e : s.len.val = s.val.length := rfl
    rw [← e]; apply UScalar.cast_val_mod_pow_of_inBounds_eq; scalar_tac
  have z : aspis_core.field.M31.ZERO = 0#u32 := by with_unfolding_all rfl
  have plus : Usize.wrapping_add POSEIDON24_RATE 1#usize = 15#usize := by
    apply UScalar.eq_of_val_eq
    rw [smallAdd (by unfold POSEIDON24_RATE; decide)]
    unfold POSEIDON24_RATE; rfl
  let base := Array.repeat 24#usize aspis_core.field.M31.ZERO
  have wr : ∃ t : State, Array.update base POSEIDON24_RATE dom = .ok t ∧
      t.val = base.val.set 14 dom := by
    simp [Array.update,base.property,POSEIDON24_RATE,Array.from_val]
  obtain ⟨t,ht,et⟩ := wr
  have wr2 : ∃ u : State, Array.update t 15#usize (UScalar.cast .U32 s.len) = .ok u ∧
      u.val = t.val.set 15 (UScalar.cast .U32 s.len) := by
    simp [Array.update,Array.from_val]
  obtain ⟨u,hu,eu⟩ := wr2
  refine ⟨u,?_,?_,?_⟩
  · unfold base at ht
    simp only [write_sponge_state_24,ht,bind_ok,plus,lift,hu]
  · intro i
    simp only [ eu,et,List.getElem_set,base,
      Array.repeat,Array.from_val,List.getElem_replicate,z]
    split
    · rw [n]; unfold P24; omega
    split
    · exact hd
    decide
  funext i
  simp only [state24OfArray, eu,et,List.getElem_set,base,
    Array.repeat,Array.from_val,List.getElem_replicate,z,initial,eq_comm (a := 15),eq_comm (a := 14)]
  split
  · rw [n]
  split
  · rfl
  rfl

theorem spongeState (t : CTrace) (k : Usize) (dom : U32) (s : Slice U32)
    (ht : Good t) (room : k.val < 57) (extra : 14 < s.val.length → k.val+1 < 57)
    (hd : dom.val < P24) (clean : Clean s.val) (lo : 0 < s.val.length) (hi : s.val.length ≤ 24) :
    ∃ v u, write_sponge_state_24 t k dom s = .ok (v,u) ∧ Good u ∧ StateCanonical v ∧
      state24OfArray v = sponge dom.val s.val := by
  obtain ⟨z,hz,cz,ez⟩ := beginWrite s dom hd t k hi
  have n : s.len.val = s.val.length := rfl
  have zero : (0#usize).val = 0 := rfl
  have mid : (14#usize).val = 14 := rfl
  by_cases h : s.val.length ≤ 14
  · obtain ⟨u,v,e,g,c,f⟩ := feed s t k 0#usize z 0#usize s.len ht room cz clean hi lo (by omega)
    exact ⟨v,u,hz.trans (e.trans (stopAt _ _ _ _ _)),g,c,by
      rw [f,ez,n,zero,Nat.sub_zero,sponge,ite_eq_left h,min_eq_right h]⟩
  obtain ⟨a,b,e,g,c,f⟩ := feed s t k 0#usize z 0#usize 14#usize ht room cz clean hi lo (by omega)
  have more : k.val + (Usize.wrapping_add 0#usize 1#usize).val < 57 := by
    rw [smallAdd (by decide)]; exact extra (by omega)
  obtain ⟨u,v,e',g',c',f'⟩ := feed s a k _ b 14#usize s.len g more c clean hi (by omega) (by omega)
  exact ⟨v,u,hz.trans (e.trans (e'.trans (stopAt _ _ _ _ _))),g',c',by
    rw [f',f,ez,n,mid,zero,Nat.sub_zero,sponge,ite_eq_right h,min_eq_left (by omega)]⟩

theorem spongeWrite (t : CTrace) (k : Usize) (dom : U32) (s : Slice U32)
    (ht : Good t) (room : k.val < 57) (extra : 14 < s.val.length → k.val+1 < 57)
    (hd : dom.val < P24) (clean : Clean s.val) (lo : 0 < s.val.length) (hi : s.val.length ≤ 24) :
    ∃ d u, write_sponge_24 t k dom s = .ok (d,u) ∧ Good u ∧ DigestCanonical d ∧
      digest24OfArray d = digestOfState24 (sponge dom.val s.val) := by
  obtain ⟨v,u,h,g,c,e⟩ := spongeState t k dom s ht room extra hd clean lo hi
  obtain ⟨d,hd,ed,cd⟩ := firstTen_spec v
  refine ⟨d,u,?_,g,cd c,by rw [ed,e]⟩
  have eq : write_sponge_24 t k dom s = (do
      let (state,trace) ← write_sponge_state_24 t k dom s
      let x ← firstTen state
      Result.ok (x,trace)) := by
    simp only [write_sponge_24,firstTen,Aeneas.Std.bind_assoc,bind_ok]
  rw [eq,h,bind_ok]
  simp only [uncurry,hd,bind_ok]

#print axioms spongeState
#print axioms spongeWrite
end V2.ClientProof.Matrix
