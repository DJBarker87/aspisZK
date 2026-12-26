import ScheduleGap

noncomputable section
namespace V2.Coupling.Universal
open ZK3.Hybrid.Lazy.PrivateDraws
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

open Sound.RO ZK3.Hybrid.Lazy ZK3.Campaign.Seeded.Online

local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
set_option maxHeartbeats 180000
theorem keep (x : Observer.Expansion) :
    (Forest.tapes (MultiRho3.traceOrder x)).1 = (Forest.tapes x).1 := by
  simp only [MultiRho3.traceOrder,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.prodCongr_apply,
    Prod.map,Equiv.refl_apply]

attribute [local irreducible] MultiRho3.traceOrder Forest.tapes scatter pairs
theorem usableGap (e : Fin orderF ≃ Sound.F) :
    ∃ (x : Observer.Expansion) (u : ℕ → Fin (2^31)),
      (Forest.tapes x).1 = pairs u ∧ usable e (sequential.perm x) ∧
      usable e (coefficient.perm x) ∧ (ZK3.draw baseEquiv (u 0)).isSome ∧ read16 u 1 = none := by
  let y : Pair := fun _ => 0
  have hy : (pairRead e y).isSome := by
    have pos : (0 : Digest).val < radix - radix % orderF := by
      change 0 < radix - radix % orderF
      apply Nat.sub_pos_of_lt
      exact lt_of_lt_of_le (Nat.mod_lt _ Fintype.card_pos) (by rw [Cost2.orderF_eq_p5]; decide)
    change (samplePair e ((0 : Digest),(0 : Digest))).isSome
    simp only [samplePair,ZK3.draw,ite_eq_left pos,Option.isSome_some,ite_true]
  obtain ⟨u,allOk,firstOk,fail⟩ := shift
  obtain ⟨t,ht⟩ := Forest.tapes.surjective (pairs u,fun _ => pairs u 0,fun _ => y)
  obtain ⟨x,hx⟩ := MultiRho3.traceOrder.surjective t
  have ok : usable e t := by
    unfold usable
    rw [ht]
    exact ⟨allOk,fun _ => allOk 0,fun _ => hy⟩
  refine ⟨x,u,?_,?_,?_,firstOk,fail⟩
  · rw [← keep,hx,ht]
  · change usable e (MultiRho3.traceOrder x)
    rwa [hx]
  · change usable e (scatter ProverRefine3.rustToModelOrder (MultiRho3.traceOrder x))
    rwa [scatterOk,hx]

#print axioms usableGap
end V2.Coupling.Universal
