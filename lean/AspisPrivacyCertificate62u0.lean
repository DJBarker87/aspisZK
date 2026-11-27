import AspisPrivacyCertificate62q1
import AspisPrivacyCertificate62r1

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeFactor38P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PTOP.ComposeTerminal31P
open PVSim PVSim.Causal PVSim.Prelude
open PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
attribute [local irreducible] guarded33

def jointCoins62 (u : J57 → State) : PC50 := fun cn => u (Sum.inr cn)

def sharedHash62 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) : Hash := fun b => x (enc57 s0 store b)

/-- Concrete real-call code on the joint coin/tape coordinates. -/
def hitCode62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (pc : PC50) : AspisRR.Round146.Code Bytes State (Observation31 (Pi × List (Bytes × State))) :=
  toCode58 (erase33 (extendedCode62 (withCoins50 s0 pc) store publish0))

/-- The actual call's guard-pattern class at the coins and position tape of u. -/
def classMap62 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) : GuardedClass21 s0 := by
  let s := withCoins50 s0 (jointCoins62 u)
  let sigma : ↥(sourceShared35 s store) → State := fun _ => x (anchor57 s0 store)
  change GuardedClass21 s
  exact guardedPattern21 (sourceHash35 s store (cut38 store) (fun t => u (Sum.inl t)) sigma) s store

/-- The guard-class count is discharged for this concrete class map. -/
theorem classMap_count62 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) :
    (AspisRR.Round150.classes (classMap62 s0 store x)).card ≤ 156044361 :=
  classes_guarded39 s0 (classMap62 s0 store x)

/-- Exact definition-level identification with the extended simulator. -/
theorem hitCode_run62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) :
    AspisRR.Round147.run (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 store x) (tapeOf58 u)
      (hitCode62 s0 store publish0 (jointCoins62 u)) = sim62 s0 store publish0 (sharedHash62 s0 store x) u := rfl

/-- The exact remaining AddressOnly proposition, with concrete program,
carrier, shared oracle, coin draw and tape draw. It is not adopted here. -/
def AddressOnlyRemaining62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (coins : (↥(AD57 s0 store) → State) → (J57 → State) → Set CoinCoord50)
    (slots : (↥(AD57 s0 store) → State) → (J57 → State) → Set Nat) : Prop :=
  AspisRR.Round151.AddressOnly coins slots (fun _ u => jointCoins62 u) (fun _ u => tapeOf58 u)
    (classMap62 s0 store) (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 store) (hitCode62 s0 store publish0)

/-- Exact remaining stability and SameRest obligations. They remain open,
separately from the constructed class map and unconditional whole-call cover. -/
def StableRemaining62 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57)
    (ext : (↥(AD57 s0 store) → State) → GuardedClass21 s0 → (J57 → State) → Finset J57) : Prop :=
  (∀ x l, AspisRR.Round150.StableSelection.Stable (ext x l)) ∧
    ∀ x u, ext x (classMap62 s0 store x u) u = actual x u

def SameRestRemaining62 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57)
    (coins : (↥(AD57 s0 store) → State) → (J57 → State) → Set CoinCoord50)
    (slots : (↥(AD57 s0 store) → State) → (J57 → State) → Set Nat) : Prop :=
  ∀ x u v, (∀ j, j ∉ actual x u → v j = u j) →
    AspisRR.Round141.SameRest (coins x u) (slots x u) (jointCoins62 u) (jointCoins62 v) (tapeOf58 u) (tapeOf58 v)

#print axioms classMap_count62
#print axioms hitCode_run62
end PTOP.AspisPrivacyCertificate62
