import AspisPrivacyCertificate63_65b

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

section Game
variable {A B Pi R C : Type} [Fintype A] [Fintype B] [Nonempty B] [Fintype Pi] [Fintype C]

/- The sole collision charge is retained while Hit is restricted to its complement. -/
theorem game_final_good65 {Y : Type} [Fintype Y] [Nonempty C] {n Q1 Q2 : Nat}
    (S : Finset A) (p : C → Tree A B Pi n)
    (mark : Pi → A → Prop) (det : Pi → A → Option B)
    (cf : C → (↥S → B) → (Fin n → B) → Prop) (b1 : ∀ c, B1cf56 S (p c) mark det (cf c))
    (d : TwoPhase A B Pi R Q1 Q2)
    (mu : C → ℚ) (hmu0 : ∀ c, 0 ≤ mu c) (hmu : ∑ c, mu c = 1)
    (v : ((A → B) × C) → Y → ℚ) (hv : ∀ pc y, 0 ≤ v pc y)
    (gm : ((A → B) × C) → Y → Pi) (badI : ((A → B) × C) → Y → Prop)
    (collision : ((A → B) × C) → (Fin n → B) → Prop)
    (hcf : ∀ (pc : (A → B) × C) (u : Fin n → B), ¬ collision pc u → cf pc.2 (sharedContext S pc.1) u)
    (law : ∀ pc : (A → B) × C, SameLaw (uniform : (Fin n → B) → ℚ)
      (kill30 (fun u => Alias S p (pc.1, pc.2, u) ∨ collision pc u)
        (fun u => (fresh S (p pc.2) (fun _ => none) u (sharedContext S pc.1)).output))
      (v pc) (fun y => if badI pc y then none else some (gm pc y)))
    (P M : Nat) (eps : ℚ) (baseline : ((A → B) × C) → ℚ) (preE hitE : ℚ)
    (aliasBound : ∀ pc : (A → B) × C, mass (uniform : (Fin n → B) → ℚ)
      (fun u => Alias S p (pc.1, pc.2, u)) ≤ (P:ℚ)/M)
    (collisionBound : ∀ pc : (A → B) × C, mass (uniform : (Fin n → B) → ℚ) (collision pc) ≤ Coll30)
    (preAnyBound : mass (weightK51 (A := A) (B := B) (N := n) mu) (PreAny S p d) ≤ preE)
    (hitBound : mass (weightK51 (A := A) (B := B) (N := n) mu) (fun x => Hit S p det d x ∧ ¬collision (x.1,x.2.1) x.2.2) ≤ hitE)
    (approxUp : ∀ pc : (A → B) × C, mass (v pc) (fun y => G4 det d (pc.1, gm pc y) = true ∧ ¬badI pc y) ≤
      baseline pc + K*eps)
    (approxLo : ∀ pc : (A → B) × C, baseline pc ≤ mass (v pc) (fun y => G4 det d (pc.1, gm pc y) = true ∧
      ¬badI pc y) + mass (v pc) (badI pc) + K*eps) :
    |mass (weightK51 (A := A) (B := B) (N := n) mu) (fun x => G0 p d x = true) -
        ∑ pc : (A → B) × C, ((uniform : (A → B) → ℚ) pc.1 * mu pc.2) * baseline pc| ≤
      (P:ℚ)/M + preE + hitE + K*eps + Coll30 := by
  have hw : ∀ x : Fin n → B, 0 ≤ (uniform : (Fin n → B) → ℚ) x := fun _ => by unfold uniform; positivity
  have hom : ∀ pc : (A → B) × C, 0 ≤ (uniform : (A → B) → ℚ) pc.1 * mu pc.2 :=
    fun pc => mul_nonneg (uniform_nonneg51 _) (hmu0 _)
  have each : ∀ pc : (A → B) × C,
      |mass (uniform : (Fin n → B) → ℚ) (fun u => G1 S p d (pc.1, pc.2, u) = true) - baseline pc| ≤
        ((P:ℚ)/M + K*eps + Coll30) +
        (mass (uniform : (Fin n → B) → ℚ) (fun u => PreAny S p d (pc.1, pc.2, u)) +
         mass (uniform : (Fin n → B) → ℚ) (fun u => Hit S p det d (pc.1, pc.2, u) ∧ ¬collision pc u)) := by
    intro pc
    have := compose_bound48 (uniform : (Fin n → B) → ℚ) (v pc) hw (hv pc)
      (fun u => (fresh S (p pc.2) (fun _ => none) u (sharedContext S pc.1)).output) (gm pc)
      (fun u => Alias S p (pc.1, pc.2, u)) (collision pc) (badI pc)
      (fun u => PreAny S p d (pc.1, pc.2, u)) (fun u => Hit S p det d (pc.1, pc.2, u) ∧ ¬collision pc u)
      (fun u => G1 S p d (pc.1, pc.2, u) = true) (fun o => G4 det d (pc.1, o) = true)
      (law pc)
      (fun u hoff => by
        have hd : ¬(Alias S p (pc.1, pc.2, u) ∨ PreAny S p d (pc.1, pc.2, u) ∨ Hit S p det d (pc.1, pc.2, u) ∨
            ¬ cf pc.2 (sharedContext S pc.1) u) := by
          intro h
          apply hoff
          rcases h with h | h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨h,fun hc => hoff (Or.inl (Or.inr hc))⟩)
          · exact Or.inl (Or.inr (by by_contra hn; exact h (hcf pc u hn)))
        have := game_off56 S p mark det cf b1 d (pc.1, pc.2, u) hd
        exact Iff.of_eq (congrArg (fun b => b = true) this))
      eps (baseline pc) ((P:ℚ)/M) Coll30
      (mass (uniform : (Fin n → B) → ℚ) (fun u => PreAny S p d (pc.1, pc.2, u)))
      (mass (uniform : (Fin n → B) → ℚ) (fun u => Hit S p det d (pc.1, pc.2, u) ∧ ¬collision pc u))
      (aliasBound pc) (collisionBound pc) le_rfl le_rfl (approxUp pc) (approxLo pc)
    linarith
  rw [hop01K55 mu S p d, mass_spaceK55 mu (fun x => G1 S p d x = true)]
  set om : (A → B) × C → ℚ := fun pc => (uniform : (A → B) → ℚ) pc.1 * mu pc.2 with hom_def
  have h1 : |∑ pc, om pc * mass (uniform : (Fin n → B) → ℚ) (fun u => G1 S p d (pc.1, pc.2, u) = true) -
      ∑ pc, om pc * baseline pc| ≤
      ∑ pc, om pc * (((P:ℚ)/M + K*eps + Coll30) +
        (mass (uniform : (Fin n → B) → ℚ) (fun u => PreAny S p d (pc.1, pc.2, u)) +
         mass (uniform : (Fin n → B) → ℚ) (fun u => Hit S p det d (pc.1, pc.2, u) ∧ ¬collision pc u))) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun pc _ => ?_))
    rw [← mul_sub, abs_mul, abs_of_nonneg (hom pc)]
    exact mul_le_mul_of_nonneg_left (each pc) (hom pc)
  have h2 : ∑ pc, om pc * (((P:ℚ)/M + K*eps + Coll30) +
        (mass (uniform : (Fin n → B) → ℚ) (fun u => PreAny S p d (pc.1, pc.2, u)) +
         mass (uniform : (Fin n → B) → ℚ) (fun u => Hit S p det d (pc.1, pc.2, u) ∧ ¬collision pc u))) =
      ((P:ℚ)/M + K*eps + Coll30) +
      (mass (weightK51 (A := A) (B := B) (N := n) mu) (PreAny S p d) +
       mass (weightK51 (A := A) (B := B) (N := n) mu) (fun x => Hit S p det d x ∧ ¬collision (x.1,x.2.1) x.2.2)) := by
    rw [mass_spaceK55 mu (PreAny S p d), mass_spaceK55 mu (fun x => Hit S p det d x ∧ ¬collision (x.1,x.2.1) x.2.2)]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [omega_sum55 mu hmu]
    ring
  rw [h2] at h1
  linarith

end Game
#print axioms game_final_good65
end PTOP.AspisPrivacyCertificate62
