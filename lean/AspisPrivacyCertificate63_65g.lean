import AspisPrivacyCertificate63_65e
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate55dP
open PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate55gP PTOP.Weighted55P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56bP
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PrivacyGame PrivacyGame.Chain CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section Final
variable {A Pi R C Cn : Type} [Fintype A] [Fintype Pi] [Fintype C]
  [Fintype Cn]

theorem privacy_final_good65 {Y : Type} [Fintype Y] [Nonempty C] {n Q1 Q2 : Nat}
    (S : Finset A) (p : C → Tree A State Pi n)
    (mark : Pi → A → Prop) (det : Pi → A → Option State)
    (cf : C → (↥S → State) → (Fin n → State) → Prop) (b1 : ∀ c, B1cf56 S (p c) mark det (cf c))
    (d : TwoPhase A State Pi R Q1 Q2)
    (ec : _root_.Equiv C (Cn → State)) (isKey : Cn → Prop) (mu : C → ℚ) (h : Nat)
    (ke : KeysEntropy51 ec isKey mu h)
    (NK NR : Finset Cn) (hNK : ∀ cn ∈ NK, ¬ isKey cn) (hNR : ∀ cn ∈ NR, isKey cn)
    (byteOf : A → Bytes) (Pub : Nat)
    (preCover : ∀ x : Space A State C n, ∀ a ∈ (freshRun S p x).reads,
      ∃ w ∈ windows56 Pub (byteOf a),
        (∃ i : Fin n, x.2.2 i = w) ∨ (∃ cn ∈ NK, ec x.2.1 cn = w) ∨ (∃ cn ∈ NR, ec x.2.1 cn = w))
    (v : ((A → State) × C) → Y → ℚ) (hv : ∀ pc y, 0 ≤ v pc y)
    (gm : ((A → State) × C) → Y → Pi) (badI : ((A → State) × C) → Y → Prop)
    (collision : ((A → State) × C) → (Fin n → State) → Prop)
    (hcf : ∀ (pc : (A → State) × C) (u : Fin n → State), ¬ collision pc u → cf pc.2 (sharedContext S pc.1) u)
    (law : ∀ pc : (A → State) × C, SameLaw (uniform : (Fin n → State) → ℚ)
      (kill30 (fun u => Alias S p (pc.1, pc.2, u) ∨ collision pc u)
        (fun u => (fresh S (p pc.2) (fun _ => none) u (sharedContext S pc.1)).output))
      (v pc) (fun y => if badI pc y then none else some (gm pc y)))
    (P M : Nat) (eps : ℚ) (baseline : ((A → State) × C) → ℚ) (hitE : ℚ)
    (aliasBound : ∀ pc : (A → State) × C, mass (uniform : (Fin n → State) → ℚ)
      (fun u => Alias S p (pc.1, pc.2, u)) ≤ (P:ℚ)/M)
    (collisionBound : ∀ pc : (A → State) × C, mass (uniform : (Fin n → State) → ℚ) (collision pc) ≤ Coll30)
    (hitBound : mass (weightK51 (A := A) (B := State) (N := n) mu) (fun x => Hit S p det d x ∧ ¬collision (x.1,x.2.1) x.2.2) ≤ hitE)
    (approxUp : ∀ pc : (A → State) × C, mass (v pc) (fun y => G4 det d (pc.1, gm pc y) = true ∧ ¬badI pc y) ≤
      baseline pc + K*eps)
    (approxLo : ∀ pc : (A → State) × C, baseline pc ≤ mass (v pc) (fun y => G4 det d (pc.1, gm pc y) = true ∧
      ¬badI pc y) + mass (v pc) (badI pc) + K*eps) :
    |mass (weightK51 (A := A) (B := State) (N := n) mu) (fun x => G0 p d x = true) -
        ∑ pc : (A → State) × C, ((uniform : (A → State) → ℚ) pc.1 * mu pc.2) * baseline pc| ≤
      (P:ℚ)/M +
      ((Q1 : ℚ) * ((n : ℚ) + NK.card) / Fintype.card State + (Q1 : ℚ) * NR.card / (2 ^ h : ℚ)) +
      hitE + K*eps + Coll30 :=
  game_final_good65 S p mark det cf b1 d mu ke.nonneg ke.total v hv gm badI collision hcf law P M eps baseline
    _ hitE aliasBound collisionBound
    (preany_reads51 S p d ec isKey mu h ke NK NR hNK hNR (fun a => windows56 Pub (byteOf a))
      (fun a => windows_length56 Pub (byteOf a)) preCover)
    hitBound approxUp approxLo


end Final
#print axioms privacy_final_good65
end PTOP.AspisPrivacyCertificate62
