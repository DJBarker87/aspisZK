import compose.Experiment

noncomputable section
namespace V2.ClientProof.Coupling8
open PMF Sound Sound.Geom Sound.IOP Sound.RO Sound.RO.Exchange
open ZK3 ZK3.Honest ZK3.Hybrid.Lazy ZK3.Campaign ZK3.Campaign.Deferred
open ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open ZK3.Campaign.Seeded.Online.Wire ZK3.Campaign.Seeded.Online.Wire.Joint
open ZK3.Campaign.Seeded.Online.Wire.Attempted
open MultiRho3 Helper3 V2Model Redirect2 Campaign SimSound3 Cost2 Compose
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 400000

/-! ## Constructing `E.Coupling` Components Against `compose/Experiment.lean`

In `compose/Experiment.lean`, `E.Coupling` has four fields:
1. `honest : ∀ x, Live.HonestData (E.plan x).family`
2. `model : Live.RunningModellingPremises E.schedule E.build honest (uniformOfFintype (Keys h))`
3. `marginal : (E.law.map fun s => (s.2.1, E.out s)) = Live.runningCampaign ...`
4. `asks : ∀ s, (E.out s).1.Sublist (E.trace s)`

This module operates directly in the `compose.Experiment` (`Priv3`) environment
(note that `coupling12`/`coupling15` defines balanced `B12P11*` clones with the
same Lean declaration names as `Priv3.Priv.P11.*`, so `Bound15`/`clientEight`
and `compose.Experiment` cannot be imported into a single Lean file until
`compose/Live.lean` is ported onto the balanced hierarchy).

Below we construct:
- `honestOfWitness`: Field 1 (`E.Coupling.honest`) from normalized valid B3 payment traces;
- `modelOfWitness`: Field 2 (`E.Coupling.model`: all four fields `keysUniform`,
  `seedLaw`, `seedEntropy`, `rustMasked`) unconditionally from `valid` and `hnorm`;
- `asksOfSublist`: Field 4 (`E.Coupling.asks`) for any recorded-wallet experiment whose
  observation extracts a sublist of `E.trace`;
- `couplingOfMarginalAsks`: complete `E.Coupling` from `valid`, `hnorm`, `marginal`, `asks`;
- `privacyOfMarginalAsks`: transfers directly to `E.privacy` (`Close E.observed E.simulated privacyLimit`). -/

section Fields
variable {R I V : Type} {h m Q k : ℕ}
  (E : Experiment R I V h m Q k)
  (valid : ∀ x j, ValidTrace (Payment.Pin3.relation
    (Wire.statement ((E.plan x).family j)).statement Sound.Geom.v2Geometry))
  (hnorm : ∀ x j, Wire.Joint.normal (Wire.Attempted.coeffWitness (valid x j).1))

/-- Field 1 (`E.Coupling.honest`): constructed from valid B3 payment witnesses using the
real masked arithmetic `realArith` and `Helper3.rustActOf` (zero external axioms). -/
def honestOfWitness : ∀ x, Live.HonestData (E.plan x).family :=
  fun x j =>
    let u := statement ((E.plan x).family j)
    let t := coeffWitness (valid x j).1
    ⟨v2Geometry, valid x j,
      fun _ _ _ _ => ⟨0, 0, 0, ((0, 0), (0, 0)), 0, 0, 0⟩,
      realArith v2EquivF_comp u t (rustActOf u.statement t)⟩

/-- Field 2 (`E.Coupling.model`): all four fields of `Live.RunningModellingPremises`
(`keysUniform`, `seedLaw`, `seedEntropy`, `rustMasked`) constructed unconditionally
(zero external axioms). -/
def modelOfWitness :
    Live.RunningModellingPremises E.schedule E.build
      (honestOfWitness E valid) (ZK.uniformOfFintype (Keys h)) where
  keysUniform := rfl
  seedLaw := fun x =>
    (ZK3.uniformOfFintype
      (Table
        (universeFor traceOrder v2EquivF_comp
          (E.plan x).family (honestOfWitness E valid x)
          (SimSound3.record (E.plan x).client [] [])))).bind fun u =>
      (ZK3.uniformOfFintype (Fin Npriv → Digest)).bind fun s => PMF.pure (u, s)
  seedEntropy := fun _ => rfl
  rustMasked := fun x j =>
    realArith_isRealMasked v2EquivF_comp
      (statement ((E.plan x).family j))
      (coeffWitness (valid x j).1)
      (hnorm x j)
      (rustActOf (statement ((E.plan x).family j)).statement
        (coeffWitness (valid x j).1))

/-- Field 4 (`E.Coupling.asks`) for any recorded-wallet experiment whose observation
extracts a sublist of `E.trace s` (for example, the client's recorded `.ask` queries
interleaved with internal prover, reservation, and Pool reads). -/
theorem asksOfSublist
    (hsub : ∀ r x tr, (E.observe r x tr).1.Sublist tr) :
    ∀ s, (E.out s).1.Sublist (E.trace s) :=
  fun s => hsub s.1 s.2.1 (E.trace s)

/-- Assemble the exact `E.Coupling` structure from valid normalized witnesses together
with the remaining `marginal` and `asks` obligations. -/
def couplingOfMarginalAsks
    (hmarg :
      (E.law.map fun s => (s.2.1, E.out s)) =
        Live.runningCampaign (ZK.uniformOfFintype (Keys h)) E.schedule E.build
          (honestOfWitness E valid) (modelOfWitness E valid hnorm).seedLaw)
    (hasks : ∀ s, (E.out s).1.Sublist (E.trace s)) :
    E.Coupling where
  honest := honestOfWitness E valid
  model := modelOfWitness E valid hnorm
  marginal := hmarg
  asks := hasks

/-- Privacy consequence of `couplingOfMarginalAsks` via `Experiment.privacy`. -/
theorem privacyOfMarginalAsks
    (hmarg :
      (E.law.map fun s => (s.2.1, E.out s)) =
        Live.runningCampaign (ZK.uniformOfFintype (Keys h)) E.schedule E.build
          (honestOfWitness E valid) (modelOfWitness E valid hnorm).seedLaw)
    (hasks : ∀ s, (E.out s).1.Sublist (E.trace s)) :
    Close E.observed E.simulated privacyLimit ∧
    620900 / 10 ^ 45 < privacyLimit ∧ privacyLimit < 620901 / 10 ^ 45 ∧ privacyLimit < dy 130 :=
  E.privacy (couplingOfMarginalAsks E valid hnorm hmarg hasks)

end Fields

#print axioms honestOfWitness
#print axioms modelOfWitness
#print axioms asksOfSublist
#print axioms couplingOfMarginalAsks
#print axioms privacyOfMarginalAsks
end V2.ClientProof.Coupling8
