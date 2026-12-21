import joint.Campaign
import d1replay.LinkedReplay

noncomputable section
namespace V2Model.B3.Together
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2 V2.Cost2.Security
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open V2.ZK5.Campaign.Seeded.Online.Wire.Joint V2.ZK5.Campaign.Seeded.Online.Wire.Attempted
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open D1Replay

/-- Reuse the PIN-4 fixture at the public offer boundary only. -/
theorem linked :
    tr.length = 2535 ∧ (∀ i, V2.Campaign.Pin3.accepts 2535 tr (offers i)) ∧
    ([(offers 0).pay.nullifier,(offers 1).pay.nullifier]).Nodup ∧
    (offers 1).pay.amount = 250 :=
  ⟨tr_len,acceptedPair.replay,List.nodup_cons.mpr
    ⟨fun h => acceptedPair.serials (List.mem_singleton.mp h),List.nodup_singleton _⟩,
    acceptedPair.amount⟩

/-- On any matching public view, the two marker and acceptance obligations
follow from the recorded offers. The B3 admission rule remains explicit. -/
theorem linkedSlots {V : Type} (g : Game d1 (Fin 2) V 1 2 2535 2) (x : Keys 1)
    (v : View (Fin 2)) (log : v.1 = tr) (submitted : (plan g x).submit v = offers)
    (admitted : ∀ i, V2.Campaign.Pin3.accepts 2535 tr (offers i) → g.accept tr (offers i)) :
    (∀ i, g.accept v.1 ((plan g x).submit v i)) ∧
    ([Sum.inr 0,Sum.inr 1].map (serialOf g x v)).Nodup := by
  constructor
  · intro i
    rw [submitted,log]
    exact admitted i (linked.2.1 i)
  · change [((plan g x).submit v 0).pay.nullifier,((plan g x).submit v 1).pay.nullifier].Nodup
    rw [submitted]
    exact linked.2.2.1

#print axioms linked
#print axioms linkedSlots
end V2Model.B3.Together
