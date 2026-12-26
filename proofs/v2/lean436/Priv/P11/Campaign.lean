import Priv.P10.Calls
import Priv.P11.Numerics
import Priv.P11.Observation
import Priv.P11.Stopped

noncomputable section
namespace V2.ZK.Campaign.Seeded.Strict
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

section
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
local notation "obs" => (fun t => Checked.observe e node air c v encode error failure 8 t [])
local notation "gate" => (fun t => Checked.unchanged e node air c v encode error failure 8 t [])

def simulatedCall :=
  (retry μ (StrictRank.check e node) (simulated (publicData d) enc err) 8 []).bind
    (fun z => (uniformOfFintype ForestTape).bind (fun t => PMF.pure (view t z)))

attribute [local irreducible] Trial.model Trial.helpers

theorem law (digest : Sound.RO.Digest) :
    Close ((uniformOfFintype Schedule.AllWords).map
      (Schedule.batch p digest b frames obs view gate).emit)
      (simulatedCall e encode error view) loss := by
  let out := fun t z => PMF.pure (view t z)
  change Close (experiment (Schedule.seen obs out)) _ _
  rw [Schedule.joint]
  apply post
  change Close ((uniformOfFintype Observer.Bundle).bind (fun t => PMF.pure (obs t))) _ _
  rw [Checked.observation]
  exact StrictRank.stopped s e node D f v enc err bad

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
end
variable {Z View : Type} {n r : ℕ}
def issue (c : Request Z) (t : Z → Play Z View n r) : Play Z View (n+1) (r+1) := by
  unfold Request at c
  obtain ⟨p,b,f,e,⟨s,D,h,v⟩,enc,err,fail,pub⟩ := c
  exact payment p b f e s D h v enc err fail pub t

def compile : {n r : ℕ} → Calls Z View n r → Play Z View n r
  | _,_,.done v => .done v
  | _,_,.ask k t => .ask k fun z => compile (t z)
  | _,_,.pay c t => issue c fun z => compile (t z)

/-- The randomness outside the calls may choose both the initial
oracle and the adaptive strategy. The payment tapes are fresh. -/
theorem many {A : Type} [Fintype A] (μ : PMF A) (t : A → Calls Z View n r)
    (base : A → Bytes → Digest) (q k p : ℕ)
    (budget : r ≤ q + 1369*k + 2^28*p + (2^28-internal)*n) :
    Close (μ.bind fun x => Secret.real [] (compile (t x)) (emptyHistory (base x)))
      (μ.bind fun x => Secret.simulation (compile (t x)) (base x)) (total n q k p) :=
  Secret.mix μ (fun x => campaign k p r (compile (t x)) (emptyHistory (base x)) budget)

#print axioms compile
#print axioms many
end V2.ZK.Campaign.Seeded.Strict
