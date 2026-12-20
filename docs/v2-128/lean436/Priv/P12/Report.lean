import Priv.P12.Join

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online
open PMF Hybrid Hybrid.Lazy Honest Sound.IOP Sound.RO Sound.RO.Exchange Deferred
open Forest.Derivation.Extended
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local notation "node" => Trial.Domain.node
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

/-- The decoder gets only the successful observation, the retry history
and the complementary random coordinates. -/
abbrev Renderer := Schedule.Rest → List Reason → Trial.Pool → Base M →
  V F 600 × V F 270 → Outcome

structure Input where
  statement : Payment.Statement
  bytes : Forest.Derivation.Public

abbrev Witness (a : Input) :=
  Σ D : Geometry M F G, ValidTrace (Payment.relation a.statement D) ×
    (Schedule.Rest → Trial.Family a.statement D) × Arithmetic

def failed (_ : List Reason) (scan : Bool) : Outcome :=
  if scan then .failedScan else .exhausted

variable (e : Fin orderF ≃ F) (render : Renderer) {a : Input} (w : Witness a)
local notation "d" => Trial.model e node
local notation "μ" => uniformOfFintype Trial.Pool

def projected (u : Schedule.Rest) (t : Observer.Bundle) :=
  Checked.observe e node (Payment.relation a.statement w.1)
    (Trial.payment a.statement e node w.1 (w.2.2.1 u)) w.2.1
    (render u) failed (fun _ => .failedSeed) 8 t []

def report (x : Schedule.AllWords) :=
  let t := Schedule.byQuery x
  projected e render w t.2 t.1

def generate (u : Schedule.Rest) :=
  retry μ (StrictRank.check e node) (simulated (publicData d)
    (fun rs i b v => PMF.pure (render u rs i b v)) (fun rs z => PMF.pure (failed rs z))) 8 []

def simulate := (uniformOfFintype Schedule.Rest).bind (generate e render)

attribute [local irreducible] Trial.model Trial.helpers

theorem conditional (u : Schedule.Rest) :
    Close ((uniformOfFintype Observer.Bundle).map (projected e render w u))
      (generate e render u) Strict.loss := by
  change Close ((uniformOfFintype Observer.Bundle).bind (fun t => PMF.pure
    (projected e render w u t))) _ _
  unfold projected
  rw [Checked.observation]
  exact StrictRank.stopped a.statement e node w.1 (w.2.2.1 u) w.2.1
    (fun rs i b v => PMF.pure (render u rs i b v)) (fun rs z => PMF.pure (failed rs z))
    (fun _ => PMF.pure .failedSeed)

theorem masked :
    Close ((uniformOfFintype Schedule.AllWords).map (report e render w))
      (simulate e render) Strict.loss := by
  change Close ((uniformOfFintype Schedule.AllWords).bind (fun x => PMF.pure
    (report e render w x))) _ _
  rw [split Schedule.byQuery,bind_comm]
  simp only [report,Equiv.apply_symm_apply]
  exact Secret.mix _ (f := fun u => (uniformOfFintype Observer.Bundle).map
    (projected e render w u)) (conditional e render w)

def released : Outcome → Log
  | .published _ _ l => l
  | _ => fun _ => none

/-- Prior values take precedence. Only disclosed keys enter the simulated cache. -/
def publish (h : Store) (o : Outcome) : Store := fun k =>
  if (h k).isSome then h k else
    if hit : ∃ z, ∃ j, released o j = some (k,z) then some hit.choose else none

#print axioms projected
#print axioms report
#print axioms generate
#print axioms simulate
#print axioms conditional
#print axioms masked
#print axioms publish
end V2.ZK.Campaign.Seeded.Online
