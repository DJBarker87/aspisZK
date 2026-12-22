import UniversalStop

noncomputable section
namespace V2.Coupling.Universal
open AspisV2Prover aspis_statement.pool_v1.f5w24_types
open ZK3.Campaign.Seeded.Online.Wire ZK3.Campaign.Seeded.Online.Wire.Joint ZK3.Hybrid.Lazy Sound.RO Sound.RO.Exchange ZK3 ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

variable {I V : Type} {n r : ℕ}
  (o : Order) (e : Fin orderF ≃ Sound.F) (family : I → Wire.PublicPayment)
  (w : ∀ j, Online.Witness (Wire.statement (family j)))
  (pub : I → PairForestTerminalStatement24) (a : I → Prover7.Rows)
  (lib : Prover11.Pinned11)

def inputs (j : I) := pair (pub j) (a j)
def witnesses (j : I) := canonical e (w j)

def Remaining :=
  ∀ (H : MultiRho3.Hash) (s : Digest) (j : I) (i : Fin 8),
    let c := Online.request (witnesses e family w j)
    let b := bundle o.perm e H c s
    let l := MultiRho3.logOf e H c b
    let t := tables lib
    let result := trial H (pub j) (Prover7.trace (a j)) s t.lo t.hi i
    live e b l i →
      Residual H s i (family j) (pub j) (a j) t ∧
      Decisions i e l result ∧ Published H c.publicInput s i l result

variable (fields : ∀ j, PublicFields (family j) (pub j))
  (valid : ∀ j, (w j).2.1.1 = logical (a j))
  (rest : Remaining o e family w pub a lib)

include fields valid rest in
theorem localSteps :
    Local o.perm e family (witnesses e family w) (inputs pub a) (tables lib).lo (tables lib).hi := by
  intro H s j c b
  apply stopAtLive H c.publicInput s
  intro i hi
  obtain ⟨replayData,decisions,bytes⟩ := rest H s j i hi
  have ok := good o e c.publicInput _ H s i hi.1
  obtain ⟨run⟩ := execution H s i e (family j) (pub j) (a j) (tables lib) lib (fields j)
    (w j) (valid j) ok replayData
  exact ⟨classify H s i (inputs pub a j) (tables lib) lib e (family j)
    (payment (fields j) (a j)) _ ok run,decisions,bytes⟩

variable (other : Retry5.Output → Wire.Result) (t : Wire.Client I V n r)
include fields valid rest in
theorem universalFor :
    MultiRho3.RefinesUntilFailureFor o.perm e family t (witnesses e family w)
      (Coupling.actual o.perm e family (witnesses e family w) (inputs pub a) other t) :=
  refines _ _ _ _ _ other _ _ (tables lib).readyLo (tables lib).readyHi
    (localSteps o e family w pub a lib fields valid rest) t

include fields valid in
theorem universal (steps : Remaining sequential e family w pub a lib) :
    MultiRho3.RefinesUntilFailure e family t (witnesses e family w)
      (Coupling.actual sequential.perm e family (witnesses e family w) (inputs pub a) other t) :=
  universalFor sequential e family w pub a lib fields valid steps other t

include fields valid rest in
theorem privacy (q k p : ℕ) (budget : r ≤ q + 1369*k + 2^28*p) :
    Close (published o.perm e family (witnesses e family w) (inputs pub a) other t)
      (Wire.interact e family t start) (campaignBound n q k p) :=
  (distance _ _ _ _ _ other t _ _ (tables lib).readyLo (tables lib).readyHi
    (localSteps o e family w pub a lib fields valid rest) q k p budget
    (fun j => arithmetic e (a j) (w j) (valid j))).2

#print axioms localSteps
#print axioms universalFor
#print axioms universal
#print axioms privacy
end V2.Coupling.Universal
