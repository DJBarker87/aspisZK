import AspisPrivacyCertificate62t4
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate51P PTOP.Weighted55P
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.OracleResampling
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- Coordinate classification induced by the wallet's named key predicate. -/
def keyCoord62 (isKey : CoinCoord50 → Prop) : J57 → Prop
  | .inl _ => False
  | .inr cn => isKey cn

/-- The remaining selected cover. The already proved univ cover is weaker;
this definition never substitutes univ for a stable hidden inventory. -/
def SelectedCoverRemaining62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57) : Prop :=
  WholeCallCover39 (fun b => b = s0.publicInput.pubBytes) outputReads62
    (fun x u => sim62 s0 store publish0 (sharedHash62 s0 store x) u) actual
    (fun j a => windows57 s0.publicInput.pubBytes.length j a)

def InventoryRemaining62 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57)
    (isKey : CoinCoord50 → Prop) (k : Nat) : Prop :=
  (∀ x u, ((actual x u).filter (fun j => ¬keyCoord62 isKey j)).card ≤ 28423472) ∧
    ∀ x u, ((actual x u).filter (keyCoord62 isKey)).card ≤ k

/-- Exact product reindexing still needed under KeysProduct55. Its source
law and its joint-table/tape/coin law are both explicit. -/
def ProductWeightRemaining62 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ) : Prop :=
  ∀ e : Space ↥(AD57 s0 store) State PC50 28423216 → Prop,
    mass (weightK51 (A := ↥(AD57 s0 store)) (B := State) (N := 28423216) mu) e =
      mean (fun x : ↥(AD57 s0 store) → State => ∑ u : J57 → State,
        if e (x,jointCoins62 u,fun i => u (.inl i)) then pw (jointNu62 nu) u else 0)

/-- The remaining concrete numerical Round147 bound after all selected-cover,
stability, SameRest, AddressOnly, inventory and product-law joins. No premise
or row is adopted by naming this proposition. -/
def RoundBoundRemaining62 {C D Pi R : Type} {Q1 Q2 : Nat} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi)
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (nu : CoinCoord50 → State → ℚ) (h k : Nat) : Prop :=
  roundHitMass62 s0 store publish0 (rawObserver62 s0 store publish0 d) nu ≤
    (156044361 : ℚ) * ((Q2 : ℚ)+1256) * ((28423472 : ℚ)/(2 : ℚ)^256+(k : ℚ)/(2 : ℚ)^h)

#print axioms SelectedCoverRemaining62
#print axioms InventoryRemaining62
#print axioms ProductWeightRemaining62
#print axioms RoundBoundRemaining62
end PTOP.AspisPrivacyCertificate62
