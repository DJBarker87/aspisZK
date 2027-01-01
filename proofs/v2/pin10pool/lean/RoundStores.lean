import InnerStores
noncomputable section
namespace V2.ClientProof.Round
open Aeneas Aeneas.Std V2.Funds.BoundedCollision
open Sound Sound.IOP
open scoped Classical V2.Sound.Concrete
open Perm (State24 state24OfArray StateCanonical fullRound24 internalRound24 intRc24 extRc24)
open V2.ClientProof.Matrix (Rate Aux States)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option pp.maxSteps 140
open AspisV2Client aspis_statement.poseidon24
open V2.ClientProof.Matrix
open V2.ClientProof.Interval (inc number)


theorem storedRounds (s : State) (r : States) (a : Aux) (hr : Each r) (ha : Each a)
    (rate : Rate) (es : state24OfArray s = absorb (value r 0) rate.val 0 14) :
    ∃ u v w, permute24_with_quad_trace s r a = .ok (u,v,w) ∧ StateCanonical u ∧
      Each v ∧ Each w ∧ History (value r 0) rate 11 v w (state24OfArray u) := by
  obtain ⟨t0,ht0,c0,e0⟩ := Perm.external_linear_24_client_spec s
  obtain ⟨_,t1,h1,t1',c1,e1⟩ := external t0 0#usize false (by decide) c0
  obtain ⟨_,t2,h2,t2',c2,e2⟩ := external t1 1#usize false (by decide) c1
  obtain ⟨r1,w1,f1⟩ := storeRow r 1#usize t2 (by decide) hr c2
  obtain ⟨_,t3,h3,t3',c3,e3⟩ := external t2 2#usize false (by decide) c2
  obtain ⟨_,t4,h4,t4',c4,e4⟩ := external t3 3#usize false (by decide) c3
  obtain ⟨r2,w2,f2⟩ := storeRow r1 2#usize t4 (by decide) f1 c4
  have zero : History (value r 0) rate 0 r a (value r 0) := ⟨rfl,rfl,by intro _ h; omega⟩
  have first := advance zero w1 rfl (by decide) (fun _ _ => rfl)
    (initial (by rw [e2,e1,e0,es]; rfl))
  have start := advance first w2 rfl (by decide) (fun _ _ => rfl)
    (second (by rw [e4,e3]; rfl))
  obtain ⟨⟨u,v,w⟩,hu,cu,cv,cw,eu⟩ := quadLoop t4 r2 a c4 f2 ha start
  obtain ⟨⟨t5,r3⟩,ht5,c5,f3,e5⟩ := pairLoop u v w cu cv eu
  obtain ⟨_,t6,h6,t6',c6,e6⟩ := external t5 0#usize true (by decide) c5
  obtain ⟨_,t7,h7,t7',c7,e7⟩ := external t6 1#usize true (by decide) c6
  obtain ⟨r4,w4,f4⟩ := storeRow r3 10#usize t7 (by decide) f3 c7
  obtain ⟨_,t8,h8,t8',c8,e8⟩ := external t7 2#usize true (by decide) c7
  obtain ⟨_,t9,h9,t9',c9,e9⟩ := external t8 3#usize true (by decide) c8
  obtain ⟨r5,w5,f5⟩ := storeRow r4 11#usize t9 (by decide) f4 c9
  refine ⟨t9,r5,w,?_,c9,f5,cw,?_⟩
  · simp only [Bool.false_eq_true,ite_false,ite_true] at h1 h2 h3 h4 h6 h7 h8 h9
    simp only [permute24_with_quad_trace,ht0,h1,h2,h3,h4,h6,h7,h8,h9,
      t1',t2',t3',t4',t6',t7',t8',t9',w1,w2,w4,w5,hu,ht5,bind_ok,uncurry]
  have pen := advance e5 w4 rfl (by decide) (fun _ _ => rfl)
    (finalPair _ (by decide) (by rw [e7,e6]; rfl))
  exact advance pen w5 rfl (by decide) (fun _ _ => rfl)
    (finalPair _ (by decide) (by rw [e9,e8]; rfl))

#print axioms storedRounds
end V2.ClientProof.Round
