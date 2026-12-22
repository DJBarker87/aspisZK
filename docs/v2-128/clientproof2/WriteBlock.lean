import QuadLoops
namespace V2.ClientProof.Matrix
open Aeneas Aeneas.Std AspisV2Client aspis_statement.poseidon24 aspis_statement.pool_v1.f5w24_trace
open V2.Funds.BoundedCollision
open Perm (StateCanonical state24OfArray)
open V2.ClientProof.Interval (inc number)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

theorem quad (s : State) (r : States) (a : Aux) (hr : Each r) (ha : Each a) :
    ∃ u v w, permute24_with_quad_trace s r a = .ok (u,v,w) ∧ StateCanonical u ∧
      Each v ∧ Each w ∧ state24OfArray u = Perm.permute24 (state24OfArray s) := by
  obtain ⟨t0,ht0,c0,e0⟩ := Perm.external_linear_24_pool_spec s
  obtain ⟨_,t1,h1,t1',c1,e1⟩ := external t0 0#usize false (by decide) c0
  obtain ⟨_,t2,h2,t2',c2,e2⟩ := external t1 1#usize false (by decide) c1
  obtain ⟨r1,w1,f1⟩ := storeRow r 1#usize t2 (by decide) hr c2
  obtain ⟨_,t3,h3,t3',c3,e3⟩ := external t2 2#usize false (by decide) c2
  obtain ⟨_,t4,h4,t4',c4,e4⟩ := external t3 3#usize false (by decide) c3
  obtain ⟨r2,w2,f2⟩ := storeRow r1 2#usize t4 (by decide) f1 c4
  obtain ⟨⟨u,v,w⟩,hu,cu,cv,cw,eu⟩ := quads t4 r2 a c4 f2 ha
  obtain ⟨⟨t5,r3⟩,ht5,c5,f3,e5⟩ := doubles u v cu cv
  obtain ⟨_,t6,h6,t6',c6,e6⟩ := external t5 0#usize true (by decide) c5
  obtain ⟨_,t7,h7,t7',c7,e7⟩ := external t6 1#usize true (by decide) c6
  obtain ⟨r4,w4,f4⟩ := storeRow r3 10#usize t7 (by decide) f3 c7
  obtain ⟨_,t8,h8,t8',c8,e8⟩ := external t7 2#usize true (by decide) c7
  obtain ⟨_,t9,h9,t9',c9,e9⟩ := external t8 3#usize true (by decide) c8
  obtain ⟨r5,w5,f5⟩ := storeRow r4 11#usize t9 (by decide) f4 c9
  refine ⟨t9,r5,w,?_,c9,f5,cw,?_⟩
  · simp only [Bool.false_eq_true,ite_false,ite_true] at h1 h2 h3 h4 h6 h7 h8 h9
    simp only [permute24_with_quad_trace,linear,ht0,h1,h2,h3,h4,h6,h7,h8,h9,
      t1',t2',t3',t4',t6',t7',t8',t9',w1,w2,w4,w5,hu,ht5,bind_ok,uncurry]
  dsimp only at e5 eu
  rw [e9,e8,e7,e6,e5,eu,finish,e4,e3,e2,e1,e0]
  rfl

theorem addRate (t : CTrace) (base : Usize) (s : State) (rate : Rate)
    (ht : Good t) (room : base.val + 13 ≤ 1024) (cs : StateCanonical s) (cr : Clean rate.val) :
    ∃ z, write_permutation_24_loop0 t rate base s 0#usize = .ok z ∧ Good z.1 ∧
      StateCanonical z.2 ∧ state24OfArray z.2 = absorb (state24OfArray s) rate.val 0 14 := by
  let inv := fun n (p : CTrace × State × Usize) => p.2.2.val+n = 14 ∧ Good p.1 ∧
    StateCanonical p.2.1 ∧ state24OfArray p.2.1 = absorb (state24OfArray s) rate.val 0 p.2.2.val
  unfold write_permutation_24_loop0
  refine Perm.aeneas_loop_spec _ inv _ ?_ ?_ 14 _ ⟨rfl,ht,cs,by funext j; simp [absorb]⟩
  · rintro n ⟨u,v,i⟩ ⟨e,g,c,eq⟩
    dsimp only at e g c eq
    have lt : i.val < 14 := by omega
    have li : i.val < rate.val.length := by rw [rate.property]; exact lt
    let x := rate.val[i.val]
    have read : Array.index_usize rate i = .ok x :=
      Funds5P.InitState.array_index_usize_eq _ _ _ (List.getElem?_eq_getElem li)
    have cx : x.val < P24 := cr _ (List.getElem_mem li)
    obtain ⟨_,_,v',h1,h2,h3,cv,ev⟩ := addLane v i x (by omega) c cx
    obtain ⟨w,_,hw,mw,fw,_⟩ := put u.state i (Usize.wrapping_add base 12#usize) x g.1
      (by change i.val < 24; omega)
      (by rw [plus (by change base.val+12 ≤ 1024; omega),UScalar.ofNatCore_val_eq]; omega) cx
    have next := number i 14#usize lt
    refine ⟨({u with state := u.state.set i (w.set (Usize.wrapping_add base 12#usize) x)},v',inc i),
      ?_,by dsimp only; omega,⟨fw,g.2⟩,cv,?_⟩
    · simp only [write_permutation_24_loop0.body,POSEIDON24_RATE,show i < 14#usize from lt,
        ite_true,h1,read,h2,h3,hw,mw,bind_ok,lift,uncurry,inc]
    dsimp only
    rw [ev,eq,next]
    funext j
    unfold bump absorb
    by_cases hj : j.val = i.val
    · simp only [hj,ite_true,lt_self_iff_false,ite_false,Nat.lt_succ_self,wordAt,Nat.zero_add,
        List.getElem?_eq_getElem li,Option.getD_some,x]
    simp only [hj,ite_false,show j.val < i.val+1 ↔ j.val < i.val by omega]
  rintro ⟨u,v,i⟩ ⟨e,g,c,eq⟩
  dsimp only at e eq
  have done : ¬i < 14#usize := Nat.not_lt.mpr (by change 14 ≤ i.val; omega)
  rw [show i.val = 14 by omega] at eq
  exact ⟨(u,v),by simp only [write_permutation_24_loop0.body,POSEIDON24_RATE,done,ite_false],g,c,eq⟩

theorem block (t : CTrace) (k : Usize) (s : State) (rate : Rate)
    (ht : Good t) (room : k.val < 57) (cs : StateCanonical s) (cr : Clean rate.val) :
    ∃ v u, write_permutation_24 t k s rate = .ok (v,u) ∧ Good u ∧ StateCanonical v ∧
      state24OfArray v = Perm.permute24 (absorb (state24OfArray s) rate.val 0 14) := by
  let base := Usize.wrapping_mul k 16#usize
  have fits : base.val + 13 ≤ 1024 := by
    have sz : 1024 < UScalar.size .Usize := UScalar.hSize 1024#usize
    unfold base
    rw [Usize.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
    omega
  let r : States := Array.repeat 12#usize (Array.repeat 24#usize aspis_core.field.M31.ZERO)
  let a : Aux := Array.repeat 4#usize (Array.repeat 3#usize aspis_core.field.M31.ZERO)
  have hr : Each r := by
    simp [Each,Clean,r,Array.repeat,Array.from_val,aspis_core.field.M31.ZERO,P24]
  have ha : Each a := by
    simp [Each,Clean,a,Array.repeat,Array.from_val,aspis_core.field.M31.ZERO,P24]
  obtain ⟨r',h0,g0⟩ := storeRow r 0#usize s (by decide) hr cs
  obtain ⟨⟨u,v⟩,h1,g1,c1,e1⟩ := addRate t base s rate ht fits cs cr
  obtain ⟨z,rows,aux,h2,c2,gr,ga,e2⟩ := quad v r' a g0 ha
  obtain ⟨u',h3,g3⟩ := allRows base rows u fits gr g1
  obtain ⟨u'',h4,g4⟩ := auxRows base aux u' fits ga g3
  refine ⟨z,u'',?_,g4,c2,by dsimp only at e1; rw [e2,e1]⟩
  unfold base at h1 h3 h4
  unfold r at h0
  unfold a at h2
  simp only [write_permutation_24,lift,bind_ok,uncurry,h0,h1,h2,h3,h4]

#print axioms quad
#print axioms block
end V2.ClientProof.Matrix
