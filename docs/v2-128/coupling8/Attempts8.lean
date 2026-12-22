import Assembled8
import Source7

noncomputable section
namespace V2.ComposeCoupled.R3.Lift
open Coupling Coupling.R3 Cost2 Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Hybrid.Lazy ZK3.Honest
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online Wire
open AspisV2Prover f5w24_prover ProverRefine4
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 300000

variable {K I V : Type}
  (D : Sound.IOP.Geometry Sound.M Sound.F Sound.G)
  (family : K → I → PublicPayment)
  (v : ∀ x j, Builder.Valid (family x j) D)
  (lo hi : SharedLoPoints) (other : Retry5.Output → Wire.Result)
  (user : K → Client I V Npriv Qpriv) (U : K → Finset Bytes)

local notation "π₀" => FieldOrder.layout
local notation "e₀" => v2EquivF_comp
def inputs (x : K) (j : I) := Builder.input (family x j) D (v x j)
theorem valid (x : K) (j : I) :
    Coupling.R3.Witness.admissible D (canonical family x j) (inputs D family v x j) :=
  Builder.admissible _ D (v x j)

local notation "P" => (inputs D family v)
local notation "hP" => (valid D family v)
local notation "A" => (canonical family)
local notation "w" => (witnesses D A P hP)
def badVisit (x : K) (H : MultiRho3.Hash) (u : I × Digest) :=
  let c := Online.request (w x u.1)
  let b := bundle π₀ e₀ H c u.2
  let a := P x u.1
  ∃ i, Cert.differs H D (A x u.1) a (hP x u.1) b i (trial H a.pub a.trace u.2 lo hi)

variable (hie : ResultIsErrSpec)
include hie in
theorem badIff (x : K) (H : MultiRho3.Hash) (u : I × Digest) :
    discrepancy e₀ H π₀ (A x) (w x) (P x) lo hi u ↔ badVisit D family v lo hi x H u := by
  unfold discrepancy badVisit
  apply exists_congr
  intro i
  exact Cert.comparison H D _ _ (hP x u.1) _ i _ hie

def marked (x : K) :=
  failure π₀ e₀ (A x) (w x) (P x) lo hi other (clientAt user x) [] (U x)

def errorAt (x : K) (r : MultiRho3.Randomness (U x) Npriv) :=
  let H := Deferred.oracle (U x) start r.1
  ¬marked D family v lo hi other user U x r ∧
    ∃ u ∈ visits e₀ H π₀ (A x) (w x) (clientAt user x) r.2,
      badVisit D family v lo hi x H u

def errorMass (x : K) := chance (coins (U x) Npriv) (errorAt D family v lo hi other user U x)

include hie in
theorem exactGap :
    gap D A P hP lo hi other user U = errorMass D family v lo hi other user U := by
  funext x
  unfold gap errorMass
  apply congrArg (chance (coins (U x) Npriv))
  funext r
  apply propext
  simp only [Coupling.R3.residual,errorAt,marked,Coupling.R3.failure,passingIff,badIff D family v lo hi hie,
    not_or,not_forall,not_not,exists_prop,and_assoc]

#print axioms valid
#print axioms badIff
#print axioms exactGap
end V2.ComposeCoupled.R3.Lift
