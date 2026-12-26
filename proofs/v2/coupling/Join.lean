import TraceOrder5
import Frames
import Distance

noncomputable section
namespace V2.Coupling
open ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Sound.RO Sound.RO.Exchange
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000

variable {I V : Type} {n r : ℕ} (o : Order) (e : Fin orderF ≃ Sound.F)
  (family : I → Wire.PublicPayment) (w : ∀ j, Online.Witness (Wire.statement (family j)))
  (input : I → InputPair) (lib : Prover11.Pinned11)

def tables := setup lib.rev32_eq

def Reached :=
  ∀ (H : MultiRho3.Hash) (s : Digest) (j : I) (i : Fin 8),
    let c := Online.request (w j)
    let b := bundle o.perm e H c s
    let l := MultiRho3.logOf e H c b
    let a := tables lib
    live e b l i →
      Nonempty (Execution H c.publicInput s i (input j) a e
        (Wire.Attempted.coeffWitness (w j).2.1.1)) ∧
      Agreement H c.publicInput s i e l
        (trial H (input j).pub (input j).trace s a.lo a.hi i)

theorem fromAttempts (pay : ∀ j, Payment (family j) (input j))
    (reached : Reached o e family w input lib) :
    Local o.perm e family w input (tables lib).lo (tables lib).hi := by
  intro H s j c b
  apply liveOf H c.publicInput s
  intro i h
  obtain ⟨⟨run⟩,g⟩ := reached H s j i h
  exact ⟨classify H s i (input j) (tables lib) lib e (family j) (pay j) _
    (good o e c.publicInput _ H s i h.1) run,g⟩

theorem untilFailureFor (pay : ∀ j, Payment (family j) (input j))
    (reached : Reached o e family w input lib)
    (other : Retry5.Output → Wire.Result) (t : Wire.Client I V n r) :
    MultiRho3.RefinesUntilFailureFor o.perm e family t w (Coupling.actual o.perm e family w input other t) :=
  refines o.perm e family w input other _ _ (tables lib).readyLo (tables lib).readyHi
    (fromAttempts o e family w input lib pay reached) t

theorem untilFailure (pay : ∀ j, Payment (family j) (input j))
    (reached : Reached sequential e family w input lib)
    (other : Retry5.Output → Wire.Result) (t : Wire.Client I V n r) :
    MultiRho3.RefinesUntilFailure e family t w (Coupling.actual sequential.perm e family w input other t) :=
  untilFailureFor sequential e family w input lib pay reached other t

#print axioms untilFailureFor
#print axioms fromAttempts
#print axioms untilFailure
end V2.Coupling
