import Priv.P14.Clock
import Priv.P13.Origin
noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Sound Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Honest Deferred
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512
set_option maxHeartbeats 600000
namespace Joint
open TrialHash
open Sound.RO.Exchange.Strict.Sequential
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

def marked (x : AllWords) (k : Bytes) (i : Fin 8) (m : Fin 245) :=
  ∃ (o : Op) (p : Event), attemptOf p = i ∧ extent o k.length ∧
    (k.length = 66 → k.head? ≠ some 0x52) ∧
    digest k (offset o) = x (Online.slot p) ∧
    (match o with
    | .start => m.val = 0
    | .reseedAt => m.val = 132
    | .absorb r => m.val = locateRow r ∧ r ≤ 55 ∧ k[33]? = some (160+r).toUInt8
    | .readAt z => ∃ j, p = readAt i j ∧ m.val = locateRead j.val z ∧ k.drop 32 = z
    | .skip => False)

def origin (x : AllWords) (k : Bytes) : Event → Prop
  | .inl (t,v) => match vertex.symm v with
    | .inl j => (k.length = 194 ∨ k.length = 546) ∧
        digest k (k.length-32) = x (treeSlot (t,.inl j))
    | .inr j => k.length = 66 ∧ k.head? = some 0x52 ∧
        digest k 2 = x (Online.slot (.inl (t,left j)))
  | .inr (i,m) => marked x k i m

theorem identified (x : AllWords) (inj : Function.Injective x) (k : Bytes)
    (u v : Fin 8) (i j : Fin 245) (a : marked x k u i) (b : marked x k v j) : u = v ∧ i = j := by
  obtain ⟨o,p,hp,ho,_,ho',a⟩ := a
  obtain ⟨q,r,hr,hq,_,hq',b⟩ := b
  obtain ⟨cat,off⟩ := classes _ _ _ ho hq
  have pu := Online.distinct (inj (ho'.symm.trans ((congrArg (digest k) off).trans hq')))
  subst r
  have uv := hp.symm.trans hr
  rw [← uv] at b ⊢
  refine ⟨rfl,?_⟩
  apply Fin.ext
  cases o <;> cases q <;> simp only [category] at cat <;> try contradiction
  · exact a.trans b.symm
  · exact a.trans b.symm
  · rename_i r s
    have hr := a.2.1
    have hs := b.2.1
    have eq := congrArg UInt8.toNat (Option.some.inj (a.2.2.symm.trans b.2.2))
    rw [UInt8.toNat_ofNat_of_lt' (show 160+r < 256 by omega),
      UInt8.toNat_ofNat_of_lt' (show 160+s < 256 by omega)] at eq
    rw [show r = s by omega] at a
    exact a.1.trans b.1.symm
  · obtain ⟨v,rfl,hv,rfl⟩ := a
    obtain ⟨w,hw,hw',rfl⟩ := b
    rw [show v = w from (Prod.mk.inj (Sum.inr.inj hw)).2] at hv
    exact hv.trans hw'.symm

theorem originInj (x : AllWords) (inj : Function.Injective x) (k : Bytes)
    (i j : Event)
    (a : origin x k i) (b : origin x k j) : i = j := by
  rcases i with ⟨t,v⟩|⟨i,m⟩ <;> rcases j with ⟨s,u⟩|⟨j,n⟩
  · obtain ⟨v,rfl⟩ := vertex.surjective v
    obtain ⟨u,rfl⟩ := vertex.surjective u
    cases v <;> cases u <;> simp only [origin,Equiv.symm_apply_apply] at a b
    · have eq := inj (a.2.symm.trans b.2)
      simp only [treeSlot,Schedule.prior,out,Equiv.apply_eq_iff_eq,Sum.inr.injEq,
        Prod.mk.injEq,Sum.inl.injEq] at eq
      rw [eq.1,eq.2]
    · have := a.1; have := b.1; omega
    · have := a.1; have := b.1; omega
    · have eq := Sum.inl.inj (Online.distinct (inj (a.2.2.symm.trans b.2.2)))
      have h := congrArg Fin.val (Prod.mk.inj eq).2
      simp only [left] at h
      rw [(Prod.mk.inj eq).1,Fin.ext (show _ = _ from Nat.eq_of_mul_eq_mul_left
        (by decide : 0 < 2) (Nat.add_right_cancel h))]
  · obtain ⟨o,_,_,ho,ne,_⟩ := b
    have sz := markSize _ _ ho
    simp only [origin] at a
    split at a
    · have := a.1; omega
    · exact False.elim (ne a.1 a.2.1)
  · obtain ⟨o,_,_,ho,ne,_⟩ := a
    have sz := markSize _ _ ho
    simp only [origin] at b
    split at b
    · have := b.1; omega
    · exact False.elim (ne b.1 b.2.1)
  · obtain ⟨rfl,rfl⟩ := identified x inj k i j m n a b
    rfl
theorem pinned (x : AllWords) (k : Bytes) (i : Event) (o : origin x k i) :
    capKey k ∧ ∃ j u, x j = fieldAt k u := by
  unfold capKey
  rcases i with ⟨t,v⟩|⟨i,m⟩
  · simp only [origin] at o
    split at o
    · obtain ⟨a|a,b⟩ := o
      · rw [a] at b; exact ⟨by omega,_,4,b.symm⟩
      · rw [a] at b; exact ⟨by omega,_,5,b.symm⟩
    · exact ⟨o.1.le.trans (by decide),_,0,o.2.2.symm⟩
  · obtain ⟨op,p,_,h,_,eq,_⟩ := o
    refine ⟨(markSize _ _ h).2.2.1,Online.slot p,?_⟩
    cases op
    · exact ⟨3,eq.symm⟩
    · exact ⟨2,eq.symm⟩
    · exact ⟨1,eq.symm⟩
    · exact ⟨1,eq.symm⟩
    · exact ⟨1,eq.symm⟩

end Joint
end V2.ZK.Campaign.Seeded.Online.Wire
