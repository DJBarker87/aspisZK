import AspisPrivacyCertificate63_65j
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

/-- Pure support restriction; ADDED zero_added records the weight support. -/
theorem mass_support65 {X : Type} [Fintype X] (w : X → ℚ) (D E : X → Prop)
    (zero_added : ∀ x, ¬D x → w x = 0) :
    mass w E = mass w (fun x => D x ∧ E x) := by
  unfold mass
  apply Finset.sum_congr rfl
  intro x _
  by_cases hd : D x
  · simp only [hd,true_and]
  · simp only [hd,false_and,ite_false,zero_added x hd,ite_self]

/-- Conditioning pays only 1/delta on the supported good Hit mass. -/
theorem conditioned_hit_good65 {A B C : Type} [Fintype A] [Fintype B] [Nonempty B]
    [Fintype C] [Nonempty C] {N : Nat}
    (mu : C → ℚ) (nonneg_added : ∀ c, 0 ≤ mu c) (Dc : C → Prop)
    (delta : ℚ) (hdelta : 0 < delta) (hD : delta ≤ ∑ c, if Dc c then mu c else 0)
    (E : Space A B C N → Prop) :
    mass (weightK51 (condLaw55 mu Dc)) E ≤
      mass (weightK51 mu) (fun x => Dc x.2.1 ∧ E x) / delta := by
  rw [mass_support65 (weightK51 (condLaw55 mu Dc)) (fun x => Dc x.2.1) E (by
    intro x outside_added
    simp only [weightK51,productWeight,condLaw55,if_neg outside_added,mul_zero,zero_mul])]
  exact cond_space55 mu nonneg_added Dc delta hdelta hD _

theorem privacy_final_good_distinct65 {Y : Type} [Fintype Y] [Nonempty C] {n Q1 Q2 : Nat}
    (S : Finset A) (p : C → Tree A State Pi n)
    (mark : Pi → A → Prop) (det : Pi → A → Option State)
    (cf : C → (↥S → State) → (Fin n → State) → Prop) (b1 : ∀ c, B1cf56 S (p c) mark det (cf c))
    (d : TwoPhase A State Pi R Q1 Q2)
    (ec : _root_.Equiv C (Cn → State)) (isKey : Cn → Prop) (mu : C → ℚ) (h : Nat)
    (ke : KeysEntropy51 ec isKey mu h) (Dc : C → Prop) (delta : ℚ) (hdelta : 0 < delta)
    (hD : delta ≤ ∑ c, (if Dc c then mu c else 0))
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
    (hitBound : mass (weightK51 (A := A) (B := State) (N := n) mu) (fun x => Dc x.2.1 ∧ Hit S p det d x ∧ ¬collision (x.1,x.2.1) x.2.2) ≤ hitE)
    (approxUp : ∀ pc : (A → State) × C, mass (v pc) (fun y => G4 det d (pc.1, gm pc y) = true ∧ ¬badI pc y) ≤
      baseline pc + K*eps)
    (approxLo : ∀ pc : (A → State) × C, baseline pc ≤ mass (v pc) (fun y => G4 det d (pc.1, gm pc y) = true ∧
      ¬badI pc y) + mass (v pc) (badI pc) + K*eps) :
    |mass (weightK51 (A := A) (B := State) (N := n) (condLaw55 mu Dc)) (fun x => G0 p d x = true) -
        ∑ pc : (A → State) × C, ((uniform : (A → State) → ℚ) pc.1 * condLaw55 mu Dc pc.2) * baseline pc| ≤
      (P:ℚ)/M +
      ((Q1 : ℚ) * ((n : ℚ) + NK.card) / Fintype.card State + (Q1 : ℚ) * NR.card / (2 ^ h : ℚ)) / delta +
      hitE / delta + K*eps + Coll30 := by
  have hpos : 0 < ∑ c', if Dc c' then mu c' else 0 := lt_of_lt_of_le hdelta hD
  have pre0 := preany_reads51 S p d ec isKey mu h ke NK NR hNK hNR (fun a => windows56 Pub (byteOf a))
    (fun a => windows_length56 Pub (byteOf a)) preCover
  refine game_final_good65 S p mark det cf b1 d (condLaw55 mu Dc) (condLaw_nonneg55 mu ke.nonneg Dc)
    (condLaw_total55 mu Dc hpos) v hv gm badI collision hcf law P M eps baseline _ _ aliasBound collisionBound
    ((cond_space55 mu ke.nonneg Dc delta hdelta hD (PreAny S p d)).trans
      (div_le_div_of_nonneg_right pre0 hdelta.le))
    ((conditioned_hit_good65 mu ke.nonneg Dc delta hdelta hD
      (fun x => Hit S p det d x ∧ ¬collision (x.1,x.2.1) x.2.2)).trans
      (div_le_div_of_nonneg_right hitBound hdelta.le))
    approxUp approxLo

end Final
#print axioms conditioned_hit_good65
#print axioms privacy_final_good_distinct65
end PTOP.AspisPrivacyCertificate62
