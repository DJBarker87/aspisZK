import model4.SoundWork

noncomputable section
namespace V2Model.Work
open V2.Redirect2 V2.Campaign V2.Cost2 V2.Cost2.Security V2.SimSound3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- The three lists record the simulated caller, auxiliary work (including
game setup and output checks), and the batch extractor's primitive calls. -/
structure Receipt (k : ℕ) where
  caller : List (Call k)
  extra : List (Call k)
  batch : List (Call k)

variable {h m n r k Q u : ℕ}

def Receipt.total (a : Receipt k) := charge a.caller + charge a.extra + charge a.batch

/-- An execution relation is supplied independently of any probability bound.
It identifies implementations of the public algorithm and the two pair finders,
with complete logs, including rejected and off-support paths. -/
structure Executions (h m n r k : ℕ) where
  owner : Schedule h m → PMF (Live.Tape n r) →
    (Public h m → Live.Tape n r → Answers k) →
    (Public h m → Live.Tape n r → Receipt k) → Prop
  pair : {α : Type} → PMF (Keys h × Live.Tape n r) →
    (Keys h × Live.Tape n r → Option α) → (Keys h × Live.Tape n r → Receipt k) → Prop

variable (E : Executions h m n r k)

def ownerMeter : Meter h m k (Live.Tape n r) :=
  fun d μ a cost => ∃ log, E.owner d μ a log ∧ ∀ p sw, (log p sw).total ≤ cost p sw

def pairMeter {α : Type} : WorkMeter (Keys h × Live.Tape n r) α :=
  fun μ a cost => ∃ log, E.pair μ a log ∧ ∀ z, (log z).total ≤ cost z

variable {I V : Type} {d : Schedule h m} {build : Public h m → Live.Plan I V n r k}
    (S : Live.Setting d build)

def fits (Q u steps : ℕ) (a : Receipt k) :=
  charge a.caller ≤ Q ∧ charge a.extra ≤ u ∧ charge a.batch ≤ steps

/-- Separate from the real campaign. Simulated replies need not occur in a
real run, so the real-path budget alone cannot justify a simulated cost. -/
structure RecordedReductions (Q u : ℕ) : Prop where
  owner : ∃ log, E.owner d (simWorldLaw v2EquivF_comp n r) (Live.algorithm build) log ∧
    ∀ p sw, fits Q u (Live.batchSteps build p sw) (log p sw)
  nf : ∀ law, ∃ log, E.pair (Live.simTapeJoint law n r)
    (Live.nfReduction d build S.dupClaim) log ∧
    ∀ z, fits Q u (Live.batchSteps build (publish d z.1) z.2) (log z)
  salt : ∀ law, ∃ log, E.pair (Live.simTapeJoint law n r)
    (Live.saltReduction d build (Live.derivedLedgerOfTape S) S.dupClaim) log ∧
    ∀ z, fits Q u (Live.batchSteps build (publish d z.1) z.2) (log z)

/-- Use the same upper envelope for every number of reads up to Q. -/
def allowance (Q r u : ℕ) := Q + u + 5912 * (Q - r)

theorem envelope (hr : r ≤ Q) :
    work n r k (allowance Q r u) = work n Q k (Q+u) := by
  unfold work allowance
  omega

private theorem priced {a : Receipt k} {steps : ℕ} (ha : fits Q u steps a) :
    a.total ≤ allowance Q r u + steps := by
  unfold Receipt.total allowance
  obtain ⟨h₁,h₂,h₃⟩ := ha
  omega

theorem accounted (R : RecordedReductions E S Q u) :
    Live.WorkAccounting d build (Live.derivedLedgerOfTape S) S.dupClaim
      (ownerMeter E) (pairMeter E) (pairMeter E) (allowance Q r u) := by
  have bound {a : Receipt k} {p sw} (fit : fits Q u (Live.batchSteps build p sw) a) :
      a.total ≤ work n r k (allowance Q r u) := by
    refine (priced (r := r) fit).trans ?_
    unfold work
    rw [add_assoc]
    exact Nat.add_le_add_left (Live.allSlots build p sw) _
  constructor
  · obtain ⟨log,ok,fit⟩ := R.owner
    exact ⟨log,ok,fun p sw => priced (fit p sw)⟩
  · intro law
    obtain ⟨log,ok,fit⟩ := R.nf law
    exact ⟨fun z => (log z).total, ⟨log,ok,fun _ => le_rfl⟩, fun z => bound (fit z)⟩
  · intro law
    obtain ⟨log,ok,fit⟩ := R.salt law
    exact ⟨fun z => (log z).total, ⟨log,ok,fun _ => le_rfl⟩, fun z => bound (fit z)⟩

def loss (z : Keys h × Live.CampaignOut I V) :=
  Live.badSoundEvent d build S.honestData z ∨
  Live.badRedirectEvent d build S.redirectTarget z ∨ Live.badDupNoteEvent S z

def capacity (n Q k u h m : ℕ) :=
  let t := work n Q k (Q+u)
  error n Q + (ownerBound t h m : ℝ) + (crBound t : ℝ) + (saltCRBound t : ℝ)

variable (law : PMF (Keys h)) (M : Live.RunningModellingPremises d build S.honestData law)
    {runs : PMF ((Keys h × Live.CampaignOut I V) × List (Call k))}
    (A : WorkAccounting S law M Q runs) (R : RecordedReductions E S Q u)

include A R in
/-- The original three capacity estimates, conditional on the original
cryptographic hypotheses for the primitive-call meters. -/
theorem secureCapacity
    (C : Live.CryptoAssumptions v2FaerieSaltSpec (ownerMeter E) (pairMeter E) (pairMeter E)) :
    mass (run S law M) (loss S) ≤ min 1 (capacity n Q k u h m) := by
  have hr := A.reads S law M
  refine (V2Model.secure S (accounted E S R) law M C).2.2.2.2.trans ?_
  unfold Live.modelBound capacity
  rw [envelope hr, exactError]
  exact min_le_min le_rfl (add_le_add (add_le_add (add_le_add (increase n hr) le_rfl)
    le_rfl) le_rfl)

#print axioms envelope
#print axioms accounted
#print axioms secureCapacity
end V2Model.Work
