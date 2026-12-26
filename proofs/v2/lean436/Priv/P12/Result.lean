import Priv.P12.Owner
import Priv.P12.Layout
import P8.Total

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open Sound Sound.RO Sound.RO.Exchange Sound.RO.Exchange.Strict.Sequential
open PMF Hybrid Hybrid.Lazy Honest
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

def Format : Result → Prop
  | .proof _ b => format b
  | _ => True

variable (e : Fin orderF ≃ F)
theorem rendered (a : Input) (u rs z b y) :
    Format (serialise (renderPayment e a u rs z b y)) := by
  simp only [renderPayment,assemble,conclude]
  split
  · trivial
  · exact wellFormed _ _ _ _ _ _ (by assumption)

theorem simulatorFormat (a : Input) (z : Outcome)
    (h : z ∈ (simulate e (renderPayment e a)).support) : Format (serialise z) := by
  rw [simulate,mem_support_bind_iff] at h
  obtain ⟨u,_,hu⟩ := h
  unfold generate at hu
  generalize 8 = k at hu
  generalize ([] : List Reason) = rs at hu
  induction k generalizing rs with
  | zero =>
    simp only [retry,simulated,terminal,mem_support_pure_iff] at hu
    subst z; trivial
  | succ k ih =>
    rw [retry,mem_support_bind_iff] at hu
    obtain ⟨i,_,hi⟩ := hu
    split at hi
    · exact ih _ hi
    next t _ =>
      cases t with
      | none =>
        simp only [simulated,terminal,mem_support_pure_iff] at hi
        subst z; trivial
      | some t =>
        simp only [simulated,terminal,simTape,dummy,mem_support_bind_iff,mem_support_pure_iff] at hi
        obtain ⟨b,_,y,_,rfl⟩ := hi
        exact rendered e a u rs t b y

open Sound.IOP Sound.IOP.Payment

theorem paymentTotal (s : Statement) (D : Geometry M F G) (w : IOP.Coins D Record.excluded)
    (v : Tuple F) (p : Concrete.Points) :
    let f := summand s (IOP.data D v) (w .copy) (w .theta) (w .equality) (w .mu) (w .eta)
    backward p (Payment.coefficients p.x f) (f p.x) 10 =
      trueTotal D (completeAir s D) Record.excluded w booleanRows v := by
  exact (recoverRounds p (individual s (IOP.data D v) (w .copy) (w .theta)
    (w .equality) (w .mu) (w .eta)) 0).1.trans (booleanTotal s D w v)

#print axioms rendered
#print axioms simulatorFormat
#print axioms paymentTotal
end V2.ZK.Campaign.Seeded.Online.Wire
