import AspisPrivacyCertificate63_65e
import PrivacyChainAdaptive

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

namespace AdaptiveWeighted
open PrivacyGame.Chain.Adaptive
section Game
variable {A B Pi R C Stmt : Type} [Fintype A] [Fintype B] [Nonempty B] [Fintype Pi] [Fintype C]


theorem hop01KA {N Q1 Q2 : Nat} [Nonempty C] (mu : C → ℚ)
    (S : Stmt → Finset A) (sel : R → Stmt) (p : Stmt → C → Tree A B Pi N)
    (d : TwoPhase A B Pi R Q1 Q2) :
    mass (weightK51 (A := A) (B := B) (N := N) mu) (fun x => G0A sel p d x = true) =
      mass (weightK51 (A := A) (B := B) (N := N) mu) (fun x => G1A S sel p d x = true) := by
  rw [common_outputK55, common_outputK55]
  apply Finset.sum_congr rfl; intro c _
  congr 1
  have he := prefix_expectationA d.before
    (fun r => sharedTree (S (sel r)) (p (sel r) c)) (fun _ => none)
    (fun z => bit (real (d.after z.2.1 z.1) z.2.2))
  simpa only [G0A, G1A, stmtOf, complete_none, real_sharedTree, average_const] using he

theorem game_final_good65A {Y : ((A → B) × C) → Type} [∀ pc, Fintype (Y pc)] [Nonempty C] {n Q1 Q2 : Nat}
    (S : Stmt → Finset A) (p : Stmt → C → Tree A B Pi n)
    (mark : Stmt → Pi → A → Prop) (det : Stmt → Pi → A → Option B)
    (cf : (s : Stmt) → C → (↥(S s) → B) → (Fin n → B) → Prop)
    (b1 : ∀ s c, B1cf56 (S s) (p s c) (mark s) (det s) (cf s c))
    (sel : R → Stmt) (d : TwoPhase A B Pi R Q1 Q2)
    (mu : C → ℚ) (hmu0 : ∀ c, 0 ≤ mu c) (hmu : ∑ c, mu c = 1)
    (v : (pc : (A → B) × C) → Y pc → ℚ) (hv : ∀ pc y, 0 ≤ v pc y)
    (gm : (pc : (A → B) × C) → Y pc → Pi) (badI : (pc : (A → B) × C) → Y pc → Prop)
    (collision : ((A → B) × C) → (Fin n → B) → Prop)
    (hcf : ∀ (pc : (A → B) × C) (u : Fin n → B), ¬ collision pc u → cf (stmtOf sel d pc.1) pc.2 (sharedContext (S (stmtOf sel d pc.1)) pc.1) u)
    (law : ∀ pc : (A → B) × C, SameLaw (uniform : (Fin n → B) → ℚ)
      (kill30 (fun u => AliasA S sel p d (pc.1, pc.2, u) ∨ collision pc u)
        (fun u => (fresh (S (stmtOf sel d pc.1)) (p (stmtOf sel d pc.1) pc.2) (fun _ => none) u (sharedContext (S (stmtOf sel d pc.1)) pc.1)).output))
      (v pc) (fun y => if badI pc y then none else some (gm pc y)))
    (P M : Nat) (eps : ℚ) (baseline : ((A → B) × C) → ℚ) (preE hitE : ℚ)
    (aliasBound : ∀ pc : (A → B) × C, mass (uniform : (Fin n → B) → ℚ)
      (fun u => AliasA S sel p d (pc.1, pc.2, u)) ≤ (P:ℚ)/M)
    (collisionBound : ∀ pc : (A → B) × C, mass (uniform : (Fin n → B) → ℚ) (collision pc) ≤ Coll30)
    (preAnyBound : mass (weightK51 (A := A) (B := B) (N := n) mu) (PreAnyA S sel p d) ≤ preE)
    (hitBound : mass (weightK51 (A := A) (B := B) (N := n) mu) (fun x => HitA S sel p det d x ∧ ¬collision (x.1,x.2.1) x.2.2) ≤ hitE)
    (approxUp : ∀ pc : (A → B) × C, mass (v pc) (fun y => G4A det sel d (pc.1, gm pc y) = true ∧ ¬badI pc y) ≤
      baseline pc + K*eps)
    (approxLo : ∀ pc : (A → B) × C, baseline pc ≤ mass (v pc) (fun y => G4A det sel d (pc.1, gm pc y) = true ∧
      ¬badI pc y) + mass (v pc) (badI pc) + K*eps) :
    |mass (weightK51 (A := A) (B := B) (N := n) mu) (fun x => G0A sel p d x = true) -
        ∑ pc : (A → B) × C, ((uniform : (A → B) → ℚ) pc.1 * mu pc.2) * baseline pc| ≤
      (P:ℚ)/M + preE + hitE + K*eps + Coll30 := by
  have hw : ∀ x : Fin n → B, 0 ≤ (uniform : (Fin n → B) → ℚ) x := fun _ => by unfold uniform; positivity
  have hom : ∀ pc : (A → B) × C, 0 ≤ (uniform : (A → B) → ℚ) pc.1 * mu pc.2 :=
    fun pc => mul_nonneg (uniform_nonneg51 _) (hmu0 _)
  have each : ∀ pc : (A → B) × C,
      |mass (uniform : (Fin n → B) → ℚ) (fun u => G1A S sel p d (pc.1, pc.2, u) = true) - baseline pc| ≤
        ((P:ℚ)/M + K*eps + Coll30) +
        (mass (uniform : (Fin n → B) → ℚ) (fun u => PreAnyA S sel p d (pc.1, pc.2, u)) +
         mass (uniform : (Fin n → B) → ℚ) (fun u => HitA S sel p det d (pc.1, pc.2, u) ∧ ¬collision pc u)) := by
    intro pc
    simp only [G1A_eq]
    change |mass _ (fun u => G1 (S (stmtOf sel d pc.1)) (p (stmtOf sel d pc.1)) d (pc.1,pc.2,u) = true) - _| ≤ _
    have := compose_bound48 (uniform : (Fin n → B) → ℚ) (v pc) hw (hv pc)
      (fun u => (fresh (S (stmtOf sel d pc.1)) (p (stmtOf sel d pc.1) pc.2) (fun _ => none) u (sharedContext (S (stmtOf sel d pc.1)) pc.1)).output) (gm pc)
      (fun u => AliasA S sel p d (pc.1, pc.2, u)) (collision pc) (badI pc)
      (fun u => PreAnyA S sel p d (pc.1, pc.2, u)) (fun u => HitA S sel p det d (pc.1, pc.2, u) ∧ ¬collision pc u)
      (fun u => G1 (S (stmtOf sel d pc.1)) (p (stmtOf sel d pc.1)) d (pc.1, pc.2, u) = true) (fun o => G4A det sel d (pc.1, o) = true)
      (law pc)
      (fun u hoff => by
        have hd : ¬(AliasA S sel p d (pc.1, pc.2, u) ∨ PreAnyA S sel p d (pc.1, pc.2, u) ∨ HitA S sel p det d (pc.1, pc.2, u) ∨
            ¬ cf (stmtOf sel d pc.1) pc.2 (sharedContext (S (stmtOf sel d pc.1)) pc.1) u) := by
          intro h
          apply hoff
          rcases h with h | h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨h,fun hc => hoff (Or.inl (Or.inr hc))⟩)
          · exact Or.inl (Or.inr (by by_contra hn; exact h (hcf pc u hn)))
        have := game_off56 (S (stmtOf sel d pc.1)) (p (stmtOf sel d pc.1)) (mark (stmtOf sel d pc.1)) (det (stmtOf sel d pc.1)) (cf (stmtOf sel d pc.1)) (b1 (stmtOf sel d pc.1)) d (pc.1, pc.2, u) hd
        exact Iff.of_eq (congrArg (fun b => b = true) this))
      eps (baseline pc) ((P:ℚ)/M) Coll30
      (mass (uniform : (Fin n → B) → ℚ) (fun u => PreAnyA S sel p d (pc.1, pc.2, u)))
      (mass (uniform : (Fin n → B) → ℚ) (fun u => HitA S sel p det d (pc.1, pc.2, u) ∧ ¬collision pc u))
      (aliasBound pc) (collisionBound pc) le_rfl le_rfl (approxUp pc) (approxLo pc)
    linarith
  rw [hop01KA mu S sel p d, mass_spaceK55 mu (fun x => G1A S sel p d x = true)]
  set om : (A → B) × C → ℚ := fun pc => (uniform : (A → B) → ℚ) pc.1 * mu pc.2 with hom_def
  have h1 : |∑ pc, om pc * mass (uniform : (Fin n → B) → ℚ) (fun u => G1A S sel p d (pc.1, pc.2, u) = true) -
      ∑ pc, om pc * baseline pc| ≤
      ∑ pc, om pc * (((P:ℚ)/M + K*eps + Coll30) +
        (mass (uniform : (Fin n → B) → ℚ) (fun u => PreAnyA S sel p d (pc.1, pc.2, u)) +
         mass (uniform : (Fin n → B) → ℚ) (fun u => HitA S sel p det d (pc.1, pc.2, u) ∧ ¬collision pc u))) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun pc _ => ?_))
    rw [← mul_sub, abs_mul, abs_of_nonneg (hom pc)]
    exact mul_le_mul_of_nonneg_left (each pc) (hom pc)
  have h2 : ∑ pc, om pc * (((P:ℚ)/M + K*eps + Coll30) +
        (mass (uniform : (Fin n → B) → ℚ) (fun u => PreAnyA S sel p d (pc.1, pc.2, u)) +
         mass (uniform : (Fin n → B) → ℚ) (fun u => HitA S sel p det d (pc.1, pc.2, u) ∧ ¬collision pc u))) =
      ((P:ℚ)/M + K*eps + Coll30) +
      (mass (weightK51 (A := A) (B := B) (N := n) mu) (PreAnyA S sel p d) +
       mass (weightK51 (A := A) (B := B) (N := n) mu) (fun x => HitA S sel p det d x ∧ ¬collision (x.1,x.2.1) x.2.2)) := by
    rw [mass_spaceK55 mu (PreAnyA S sel p d), mass_spaceK55 mu (fun x => HitA S sel p det d x ∧ ¬collision (x.1,x.2.1) x.2.2)]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [omega_sum55 mu hmu]
    ring
  rw [h2] at h1
  linarith

end Game
#print axioms hop01KA
#print axioms game_final_good65A
end AdaptiveWeighted
end PTOP.AspisPrivacyCertificate62
