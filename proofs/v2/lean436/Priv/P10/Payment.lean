import Priv.P10.Split
import Priv.P10.Numerics

noncomputable section
namespace V2.ZK.Campaign.Seeded
open PMF Hybrid Hybrid.Lazy Honest Sound.IOP Sound.RO Sound.RO.Exchange
open Forest.Derivation.Extended
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

variable {Z View : Type} {n q : ℕ} (p : Forest.Derivation.Public)
  (b : Forest.Payload) (frames : Fin 8 → Schedule.Frames)
  (e : Fin orderF ≃ F)
  (s : Payment.Statement) (D : Geometry M F G) (f : Trial.Family s D)
  (v : ValidTrace (Payment.relation s D))
  (encode : List Reason → Trial.Pool → Base M → V F 600 × V F 270 → Z)
  (error : List Reason → Bool → Z) (failure : List Reason → Z)
  (view : ForestTape → Z → Z)

local notation "node" => Trial.Domain.node
local notation "d" => Trial.model e node
local notation "c" => Trial.payment s e node D f
local notation "air" => Payment.relation s D
local notation "μ" => uniformOfFintype Trial.Pool
local notation "enc" => (fun rs i k z => PMF.pure (encode rs i k z))
local notation "err" => (fun rs a => PMF.pure (error rs a))
local notation "bad" => (fun rs => PMF.pure (failure rs))
local notation "obs" => observe e s D f v encode error failure
local notation "gate" => (fun t => Observer.unchanged e node air c v encode error failure 8 t [])

def simulatedCall :=
  (retry μ (Honest.guard d) (simulated (publicData d) enc err) 8 []).bind
    (fun z => (uniformOfFintype ForestTape).bind (fun t => PMF.pure (view t z)))

attribute [local irreducible] Trial.model Trial.helpers

theorem law (digest : Sound.RO.Digest) :
    Close ((uniformOfFintype Schedule.AllWords).map
      (Schedule.batch p digest b frames obs view gate).emit)
      (simulatedCall e encode error view) loss := by
  obtain ⟨L,dirs⟩ := Trial.paymentDirections s e node D f v
  have basis : chance μ (Helpers.singular μ (Trial.helpers e)) ≤ 2 * atom radix orderF := by
    rw [← castAtom]
    exact determinant _ _
  let out := fun t z => PMF.pure (view t z)
  change Close (experiment (Schedule.seen obs out)) _ _
  rw [Schedule.joint]
  apply post
  unfold observe
  rw [Observer.law]
  exact stopped d (trialProjection e node) air c μ Trial.remaining
    (fun i : Trial.Pool => value e 21 i.2) (Helpers.singular μ (Trial.helpers e))
    enc err e bad v basis (Trial.eta e) L dirs

abbrev Play (Z View : Type) :=
  Secret.Play Bytes Z View Schedule.Group radix internal loss

/-- The caller can branch on any response and use the same byte oracle
before, between and after payments. Each payment reads its public digest. -/
def payment (next : Z → Play Z View n q) : Play Z View (n+1) (q+1) :=
  .ask (List.ofFn p.bytes) fun digest =>
    .pay (Schedule.batch p digest b frames obs view gate) (simulatedCall e encode error view)
      (law p b frames e s D f v encode error failure view digest) next

theorem campaign (k p r : ℕ) (t : Play Z View n r)
    (h : Hybrid.Lazy.History Bytes radix 0)
    (budget : r ≤ q + 1369*k + 2^28*p + (2^28-internal)*n) :
    Close (Secret.real [] t h) (Secret.simulation t h.base) (total n q k p) := by
  have size : 0+r+(n-1)*internal ≤ limit n q k p := by
    unfold limit
    unfold internal at *
    omega
  have z := Secret.many [] t h _ size
  rw [Schedule.countGroups] at z
  exact z

#print axioms law
#print axioms payment
#print axioms campaign
end V2.ZK.Campaign.Seeded
