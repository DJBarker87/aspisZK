import d1inst.Frozen
noncomputable section
namespace V2Model.D1Inst
open V2.Redirect2 V2.Campaign V2.ZK3 V2.Sound V2.Sound.IOP
open V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Hybrid.Lazy Redirect3 Redirect3.Pin FG
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- Under Option B3 (V2-PIN-5), `cm[9] = 0` is accepted unconditionally, so
there is no `NonEmptySentinel` requirement and no sentinel-abort refusal branch. -/
theorem guarded {A U : Type} [Fintype A] {d : ℝ} (law : PMF A) (ok : A → Prop)
    (real sim : ∀ a, ok a → PMF U) (abort : A → PMF U)
    (hd : 0 ≤ d) (h : ∀ a ha, Close (real a ha) (sim a ha) d) :
    Close (law.bind fun a => if ha : ok a then real a ha else abort a)
      (law.bind fun a => if ha : ok a then sim a ha else abort a) d := by
  apply PrivateDraws.constant
  intro a
  by_cases good : ok a
  · rw [dif_pos good,dif_pos good]
    exact h a good
  · rw [dif_neg good,dif_neg good]
    exact (Close.same _).mono hd

#print axioms guarded
end V2Model.D1Inst
