import AspisPrivacyCertificate55gP
import AspisPrivacyCertificate56aP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate56b.lean (sha256 8d591a8c5609f4ea): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 9, part b (suffix 56): the B1 decision (LEAD RULING), `game_final56`, `privacy_final56`.

LEAD RULING (binding): B1 is restricted to COLLISION-FREE tapes and the collision event is added to the `off` set
of game_off / game_final.  The bound expression does not change, because Coll30 already charges that event:
compose_mixture48 / compose_bound48 take `off` as `not ((alias or collision) or (preAny or hit))` and
`collisionBound`; here the game's own `off` gains the clause `not cf`, and `hcf` says `not collision -> cf`, so
the added clause is contained in the already-charged `collision` event (game_final56, the `hd` step).

OLD `off` (game_off49 / game_final55):   Alias or PreAny or Hit; B1 quantified over EVERY tape u and every shared
                                          context sigma (fields coverage, marked_read, shared_disjoint).
NEW `off` (game_off56 / game_final56):   Alias or PreAny or Hit or (not cf c sigma u); B1cf56 is only the
                                          forward coverage field, and only at the points where `cf` holds.
`cf` is instantiated by `not CollEv38` / `not AnswerCollision30` (the form Glob38.safe and the composition lane's
readback prove).  B1cf56 is WEAKER than B1 (B1 implies B1cf56 with cf = True: B1cf_of_B1); it is exactly the
part of B1 that `removed_programmed` uses (the `.mp` direction of `coverage`); marked_read and shared_disjoint are
not used by the game identification and are dropped here. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate56bP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate55dP
open PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate55gP PTOP.Weighted55P
open PTOP.AspisPrivacyCertificate56aP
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

/-- B1, restricted: at every collision-free point `cf sigma u`, a programmed address is marked and cached with the
programmed value.  (Only the forward coverage field of B1.) -/
def B1cf56 {n : Nat} (S : Finset A) (p : Tree A B Pi n) (mark : Pi → A → Prop) (det : Pi → A → Option B)
    (cf : (↥S → B) → (Fin n → B) → Prop) : Prop :=
  ∀ sigma u, cf sigma u → ∀ a b, det (fresh S p (fun _ => none) u sigma).output a = some b →
    mark (fresh S p (fun _ => none) u sigma).output a ∧ (fresh S p (fun _ => none) u sigma).cache a = some b

theorem B1cf_of_B1 {n : Nat} (S : Finset A) (p : Tree A B Pi n) (mark : Pi → A → Prop)
    (det : Pi → A → Option B) (b1 : B1 S p mark det) :
    B1cf56 S p mark det (fun _ _ => True) :=
  fun sigma u _ a b hd => (b1.coverage sigma u a b).mp hd

theorem removed_programmed56 {N : Nat} (S : Finset A) (p : C → Tree A B Pi N)
    (mark : Pi → A → Prop) (det : Pi → A → Option B)
    (cf : C → (↥S → B) → (Fin N → B) → Prop)
    (b1 : ∀ c, B1cf56 S (p c) mark det (cf c)) (x : Space A B C N)
    (hx : cf x.2.1 (sharedContext S x.1) x.2.2) :
    removed det (freshRun S p x).output (freshRun S p x).cache x.1 =
      programmed det (freshRun S p x).output x.1 := by
  funext a
  cases hd : det (freshRun S p x).output a with
  | none => simp [removed, programmed, hd]
  | some b =>
    have hc := (b1 x.2.1 (sharedContext S x.1) x.2.2 hx a b hd).2
    change (freshRun S p x).cache a = some b at hc
    simp [removed, programmed, hd, complete, hc]

/-- The pointwise identification of pass 5, with B1 only on collision-free points and that event in `off`. -/
theorem game_off56 {N Q1 Q2 : Nat} (S : Finset A) (p : C → Tree A B Pi N)
    (mark : Pi → A → Prop) (det : Pi → A → Option B)
    (cf : C → (↥S → B) → (Fin N → B) → Prop)
    (b1 : ∀ c, B1cf56 S (p c) mark det (cf c))
    (d : TwoPhase A B Pi R Q1 Q2) (x : Space A B C N)
    (off : ¬(Alias S p x ∨ PreAny S p d x ∨ Hit S p det d x ∨ ¬ cf x.2.1 (sharedContext S x.1) x.2.2)) :
    G1 S p d x = G4 det d (x.1, (freshRun S p x).output) := by
  have h12 := hop12_point S p d x (fun h => off (by tauto))
  have h23 := hop23_point S p det d x (fun h => off (Or.inr (Or.inr (Or.inl h))))
  have hh := removed_programmed56 S p mark det cf b1 x (by by_contra hn; exact off (Or.inr (Or.inr (Or.inr hn))))
  have ho : G3 S p det d x = G4 det d (x.1, (freshRun S p x).output) := by
    exact congrArg (fun oracle => real (d.after (freshRun S p x).output (real d.before x.1)) oracle) hh
  rw [h12, h23, ho]

/-- The added `off` clause is contained in the event Coll30 already charges. -/
theorem off_clause_contained56 {N : Nat} (S : Finset A) (cf : C → (↥S → B) → (Fin N → B) → Prop)
    (collision : ((A → B) × C) → (Fin N → B) → Prop)
    (hcf : ∀ (pc : (A → B) × C) (u : Fin N → B), ¬ collision pc u → cf pc.2 (sharedContext S pc.1) u)
    (pc : (A → B) × C) (u : Fin N → B) (h : ¬ cf pc.2 (sharedContext S pc.1) u) : collision pc u := by
  by_contra hn
  exact h (hcf pc u hn)

theorem game_final56 {Y : Type} [Fintype Y] [Nonempty C] {n Q1 Q2 : Nat}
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
    (hitBound : mass (weightK51 (A := A) (B := B) (N := n) mu) (Hit S p det d) ≤ hitE)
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
         mass (uniform : (Fin n → B) → ℚ) (fun u => Hit S p det d (pc.1, pc.2, u))) := by
    intro pc
    have := compose_bound48 (uniform : (Fin n → B) → ℚ) (v pc) hw (hv pc)
      (fun u => (fresh S (p pc.2) (fun _ => none) u (sharedContext S pc.1)).output) (gm pc)
      (fun u => Alias S p (pc.1, pc.2, u)) (collision pc) (badI pc)
      (fun u => PreAny S p d (pc.1, pc.2, u)) (fun u => Hit S p det d (pc.1, pc.2, u))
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
          · exact Or.inr (Or.inr h)
          · exact Or.inl (Or.inr (by by_contra hn; exact h (hcf pc u hn)))
        have := game_off56 S p mark det cf b1 d (pc.1, pc.2, u) hd
        exact Iff.of_eq (congrArg (fun b => b = true) this))
      eps (baseline pc) ((P:ℚ)/M) Coll30
      (mass (uniform : (Fin n → B) → ℚ) (fun u => PreAny S p d (pc.1, pc.2, u)))
      (mass (uniform : (Fin n → B) → ℚ) (fun u => Hit S p det d (pc.1, pc.2, u)))
      (aliasBound pc) (collisionBound pc) le_rfl le_rfl (approxUp pc) (approxLo pc)
    linarith
  rw [hop01K55 mu S p d, mass_spaceK55 mu (fun x => G1 S p d x = true)]
  set om : (A → B) × C → ℚ := fun pc => (uniform : (A → B) → ℚ) pc.1 * mu pc.2 with hom_def
  have h1 : |∑ pc, om pc * mass (uniform : (Fin n → B) → ℚ) (fun u => G1 S p d (pc.1, pc.2, u) = true) -
      ∑ pc, om pc * baseline pc| ≤
      ∑ pc, om pc * (((P:ℚ)/M + K*eps + Coll30) +
        (mass (uniform : (Fin n → B) → ℚ) (fun u => PreAny S p d (pc.1, pc.2, u)) +
         mass (uniform : (Fin n → B) → ℚ) (fun u => Hit S p det d (pc.1, pc.2, u)))) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun pc _ => ?_))
    rw [← mul_sub, abs_mul, abs_of_nonneg (hom pc)]
    exact mul_le_mul_of_nonneg_left (each pc) (hom pc)
  have h2 : ∑ pc, om pc * (((P:ℚ)/M + K*eps + Coll30) +
        (mass (uniform : (Fin n → B) → ℚ) (fun u => PreAny S p d (pc.1, pc.2, u)) +
         mass (uniform : (Fin n → B) → ℚ) (fun u => Hit S p det d (pc.1, pc.2, u)))) =
      ((P:ℚ)/M + K*eps + Coll30) +
      (mass (weightK51 (A := A) (B := B) (N := n) mu) (PreAny S p d) +
       mass (weightK51 (A := A) (B := B) (N := n) mu) (Hit S p det d)) := by
    rw [mass_spaceK55 mu (PreAny S p d), mass_spaceK55 mu (Hit S p det d)]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [omega_sum55 mu hmu]
    ring
  rw [h2] at h1
  linarith


end Game

end PTOP.AspisPrivacyCertificate56bP

#print axioms PTOP.AspisPrivacyCertificate56bP.B1cf_of_B1
#print axioms PTOP.AspisPrivacyCertificate56bP.game_off56
#print axioms PTOP.AspisPrivacyCertificate56bP.off_clause_contained56
#print axioms PTOP.AspisPrivacyCertificate56bP.game_final56
