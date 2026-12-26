import Gap9

noncomputable section
namespace V2.ComposeCoupled.R3.Nine
open Coupling Coupling.R3 Cost2 Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Hybrid.Lazy ZK3.Honest
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online Wire
open AspisV2Prover f5w24_prover
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000

private theorem partition {A : Type} [Fintype A] (μ : PMF A) (a b c : A → Prop) :
    chance μ (fun x => a x ∨ b x ∨ c x) =
      chance μ a + chance μ (fun x => ¬a x ∧ b x) + chance μ (fun x => ¬a x ∧ ¬b x ∧ c x) := by
  unfold chance avg
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : a x
  · simp [h]
  by_cases g : b x <;> simp [h,g]

variable {K I V : Type} [Fintype K] (keys : PMF K)
  (D : Sound.IOP.Geometry Sound.M Sound.F Sound.G)
  (family : K → I → PublicPayment)
  (v : ∀ x j, Builder.Valid (family x j) D)
  (lo hi : SharedLoPoints) (other : Retry5.Output → Wire.Result)
  (user : K → Client I V Npriv Qpriv) (U : K → Finset Bytes)

local notation "π₀" => FieldOrder.layout
local notation "e₀" => v2EquivF_comp
def inputs (x : K) (j : I) := Builder.input (family x j) D (v x j)
omit [Fintype K] in
theorem valid (x : K) (j : I) :
    Coupling.R3.Witness.admissible D (canonical family x j) (inputs D family v x j) :=
  Builder.admissible _ D (v x j)

local notation "P" => (inputs D family v)
local notation "hP" => (valid D family v)
local notation "A" => (canonical family)
local notation "w" => (witnesses D A P hP)
abbrev Event := Coins → Log → Fin 8 → (Fin 8 → Retry5.Trial) → Prop

def marked (x : K) :=
  failure π₀ e₀ (A x) (w x) (P x) lo hi other (clientAt user x) [] (U x)

def occurs (event : Event) (x : K) (r : MultiRho3.Randomness (U x) Npriv) :=
  let H := Deferred.oracle (U x) start r.1
  ¬marked D family v lo hi other user U x r ∧
    ∃ u ∈ visits e₀ H π₀ (A x) (w x) (clientAt user x) r.2,
      let c := Online.request (w x u.1)
      let b := bundle π₀ e₀ H c u.2
      let a := P x u.1
      ∃ i, event b (MultiRho3.logOf e₀ H c b) i (trial H a.pub a.trace u.2 lo hi)

local notation "low" => (occurs D family v lo hi other user U (Risk.lower e₀))
local notation "stop" => (occurs D family v lo hi other user U (Risk.stop e₀))
local notation "wire" => (occurs D family v lo hi other user U (Risk.content e₀))
def lowerMass := avg keys fun x => chance (coins (U x) Npriv) (low x)
def stoppingMass := avg keys fun x => chance (coins (U x) Npriv) fun r => ¬low x r ∧ stop x r
def byteMass := avg keys fun x => chance (coins (U x) Npriv) fun r => ¬low x r ∧ ¬stop x r ∧ wire x r

def epsilon := lowerMass keys D family v lo hi other user U +
    stoppingMass keys D family v lo hi other user U + byteMass keys D family v lo hi other user U

omit [Fintype K] in
theorem split (x : K) (r : MultiRho3.Randomness (U x) Npriv) :
    residual π₀ e₀ (A x) (w x) (P x) lo hi other (clientAt user x) [] (U x) r ↔
    low x r ∨ stop x r ∨ wire x r := by
  simp only [Coupling.R3.residual,occurs,marked,Coupling.R3.failure,passingIff,not_or,
    not_forall,not_not,exists_prop,and_assoc]
  simp only [discrepancy,Risk.splitFault,and_or_left,exists_or]

theorem exactMass :
    avg keys (gap D A P hP lo hi other user U) = epsilon keys D family v lo hi other user U := by
  have point (x) := partition (coins (U x) Npriv) (low x) (stop x) (wire x)
  unfold epsilon lowerMass stoppingMass byteMass avg
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_add,← mul_add,← point x]
  unfold gap
  exact congrArg (fun f => (keys x).toReal * chance (coins (U x) Npriv) f)
    (funext (fun r => propext (split D family v lo hi other user U x r)))

-- Apply the single-attempt bridge only along unmarked visits. No hypotheses
-- are required on unvisited requests or past the first stopping decision.
theorem zero (a : Tables) (lib : Prover11.Pinned11)
    (facts : ∀ x (r : MultiRho3.Randomness (U x) Npriv),
      ¬marked D family v a.lo a.hi other user U x r →
      let H := Deferred.oracle (U x) start r.1
      ∀ u ∈ visits e₀ H π₀ (A x) (w x) (clientAt user x) r.2,
      let c := Online.request (w x u.1)
      let b := bundle π₀ e₀ H c u.2
      let l := MultiRho3.logOf e₀ H c b
      let inp := P x u.1
      let p := Online.Input.bytes (Wire.statement (A x u.1))
      ∀ i, live e₀ b l i →
        Nonempty (Execution H p u.2 i inp a e₀ (Wire.Attempted.coeffWitness (w x u.1).2.1.1)) ∧
        Agreement H p u.2 i e₀ l (trial H inp.pub inp.trace u.2 a.lo a.hi i)) :
    epsilon keys D family v a.lo a.hi other user U = 0 := by
  rw [← exactMass]
  have no (x) (r : MultiRho3.Randomness (U x) Npriv) :
      ¬Coupling.R3.residual π₀ e₀ (A x) (w x) (P x) a.lo a.hi other (clientAt user x) [] (U x) r := by
    rintro ⟨fresh,checkedOK,bad⟩
    apply bad
    rw [passingIff]
    intro u hu
    let H := Deferred.oracle (U x) start r.1
    have data := facts x r (not_or.mpr ⟨fresh,checkedOK⟩) u hu
    have hit := Bridge.bridge (family x u.1) D (v x u.1) H u.2 a lib
      (fun i h => (data i h).1) (fun i h => (data i h).2)
    exact (liveIff _ _ _ _ _).mp hit
  have each (x) : gap D A P hP a.lo a.hi other user U x = 0 := by
    simp only [gap,chance,no,ite_false,constantMean]
  rw [funext each,constantMean]

#print axioms zero
#print axioms partition
#print axioms valid
#print axioms split
#print axioms exactMass
end V2.ComposeCoupled.R3.Nine
