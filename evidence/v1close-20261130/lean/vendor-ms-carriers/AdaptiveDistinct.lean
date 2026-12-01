import AdaptivePreAny
import AspisPrivacyCertificate63_65m
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62.AdaptiveWeighted
open PrivacyGame PrivacyGame.Chain PrivacyGame.Chain.Adaptive PTOP.CallLawPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate55gP
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56bP
open PTOP.ComposeCollision30P AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] Finset.sum Finset.univ Fintype.card mass weightK51
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
variable {A Pi R C Cn Stmt : Type} [Fintype A] [Fintype Pi] [Fintype C] [Fintype Cn]
theorem privacy_final_good_distinct65A {Y : ((A → State) × C) → Type} [∀ pc, Fintype (Y pc)] [Nonempty C] {n Q1 Q2 : Nat}
    (S : Stmt → Finset A) (p : Stmt → C → Tree A State Pi n)
    (mark : Stmt → Pi → A → Prop) (det : Stmt → Pi → A → Option State)
    (cf : (s : Stmt) → C → (↥(S s) → State) → (Fin n → State) → Prop)
    (b1 : ∀ s c, B1cf56 (S s) (p s c) (mark s) (det s) (cf s c))
    (sel : R → Stmt) (d : TwoPhase A State Pi R Q1 Q2)
    (ec : _root_.Equiv C (Cn → State)) (isKey : Cn → Prop) (mu : C → ℚ) (h : Nat)
    (ke : KeysEntropy51 ec isKey mu h) (Dc : C → Prop) (delta : ℚ) (hdelta : 0 < delta)
    (hD : delta ≤ ∑ c, (if Dc c then mu c else 0))
    (NK NR : Finset Cn) (hNK : ∀ cn ∈ NK, ¬ isKey cn) (hNR : ∀ cn ∈ NR, isKey cn)
    (byteOf : A → Bytes) (Pub : Stmt → Nat)
    (preCover : ∀ x : Space A State C n, ∀ a ∈ (freshRun (S (stmtOf sel d x.1)) (p (stmtOf sel d x.1)) x).reads,
      ∃ w ∈ windows56 (Pub (stmtOf sel d x.1)) (byteOf a),
        (∃ i : Fin n, x.2.2 i = w) ∨ (∃ cn ∈ NK, ec x.2.1 cn = w) ∨ (∃ cn ∈ NR, ec x.2.1 cn = w))
    (v : (pc : (A → State) × C) → Y pc → ℚ) (hv : ∀ pc y, 0 ≤ v pc y)
    (gm : (pc : (A → State) × C) → Y pc → Pi) (badI : (pc : (A → State) × C) → Y pc → Prop)
    (collision : ((A → State) × C) → (Fin n → State) → Prop)
    (hcf : ∀ (pc : (A → State) × C) (u : Fin n → State), ¬ collision pc u → cf (stmtOf sel d pc.1) pc.2 (sharedContext (S (stmtOf sel d pc.1)) pc.1) u)
    (law : ∀ pc : (A → State) × C, SameLaw (uniform : (Fin n → State) → ℚ)
      (kill30 (fun u => AliasA S sel p d (pc.1, pc.2, u) ∨ collision pc u)
        (fun u => (fresh (S (stmtOf sel d pc.1)) (p (stmtOf sel d pc.1) pc.2) (fun _ => none) u (sharedContext (S (stmtOf sel d pc.1)) pc.1)).output))
      (v pc) (fun y => if badI pc y then none else some (gm pc y)))
    (P M : Nat) (eps : ℚ) (baseline : ((A → State) × C) → ℚ) (hitE : ℚ)
    (aliasBound : ∀ pc : (A → State) × C, mass (uniform : (Fin n → State) → ℚ)
      (fun u => AliasA S sel p d (pc.1, pc.2, u)) ≤ (P:ℚ)/M)
    (collisionBound : ∀ pc : (A → State) × C, mass (uniform : (Fin n → State) → ℚ) (collision pc) ≤ Coll30)
    (hitBound : mass (weightK51 (A := A) (B := State) (N := n) mu) (fun x => Dc x.2.1 ∧ HitA S sel p det d x ∧ ¬collision (x.1,x.2.1) x.2.2) ≤ hitE)
    (approxUp : ∀ pc : (A → State) × C, mass (v pc) (fun y => G4A det sel d (pc.1, gm pc y) = true ∧ ¬badI pc y) ≤
      baseline pc + K*eps)
    (approxLo : ∀ pc : (A → State) × C, baseline pc ≤ mass (v pc) (fun y => G4A det sel d (pc.1, gm pc y) = true ∧
      ¬badI pc y) + mass (v pc) (badI pc) + K*eps) :
    |mass (weightK51 (A := A) (B := State) (N := n) (condLaw55 mu Dc)) (fun x => G0A sel p d x = true) -
        ∑ pc : (A → State) × C, ((uniform : (A → State) → ℚ) pc.1 * condLaw55 mu Dc pc.2) * baseline pc| ≤
      (P:ℚ)/M +
      ((Q1 : ℚ) * ((n : ℚ) + NK.card) / Fintype.card State + (Q1 : ℚ) * NR.card / (2 ^ h : ℚ)) / delta +
      hitE / delta + K*eps + Coll30 := by
  have hpos : 0 < ∑ c', if Dc c' then mu c' else 0 := lt_of_lt_of_le hdelta hD
  have pre0 := preany_readsA S p sel d ec isKey mu h ke NK NR hNK hNR (fun s a => windows56 (Pub s) (byteOf a))
    (fun s a => windows_length56 (Pub s) (byteOf a)) preCover
  refine game_final_good65A S p mark det cf b1 sel d (condLaw55 mu Dc) (condLaw_nonneg55 mu ke.nonneg Dc)
    (condLaw_total55 mu Dc hpos) v hv gm badI collision hcf law P M eps baseline _ _ aliasBound collisionBound
    ((cond_space55 mu ke.nonneg Dc delta hdelta hD (PreAnyA S sel p d)).trans
      (div_le_div_of_nonneg_right pre0 hdelta.le))
    ((conditioned_hit_good65 mu ke.nonneg Dc delta hdelta hD
      (fun x => HitA S sel p det d x ∧ ¬collision (x.1,x.2.1) x.2.2)).trans
      (div_le_div_of_nonneg_right hitBound hdelta.le))
    approxUp approxLo

#print axioms privacy_final_good_distinct65A
end PTOP.AspisPrivacyCertificate62.AdaptiveWeighted
