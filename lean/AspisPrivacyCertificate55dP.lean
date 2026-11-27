import AspisPrivacyCertificate55bP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate55d.lean (sha256 24c890fc67759d27): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 8, part d (suffix 55): `game_final55`, the game-level bound with the key coin law.

Same objects as `game_final49` (PrivacyGame5 Space, G0 / G1 / G4, Alias / PreAny / Hit), but the coin
coordinate follows `mu` (`weightK51`: table and tape uniform).  The two real-side facts that used the
uniform weight are redone: hop01 (G0 and G1 have the same mass; it holds per coin value) and the
decomposition of a mass over the Space into a `mu`-weighted mixture of per-pc masses.  The mixture bound is
the pointwise `compose_bound48` summed with the weights `omega pc = uniform h * mu c`. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate55dP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open PTOP.LateRows hiding Endpoints Full Late Originals RepeatEquations Tail URecord aProject bProject balance_a balance_b baseOriginalBatch basePreparedParts baseSevenPrepared batch_functional batch_functional_lift batched batchedLift chartP circleL coefficient columnDot columnDotLift columnRecord column_complete complete_record earlyP endpoints equation_pack extraCoefficients extractU extract_full extract_inject fibreL fibre_lift foldResidual foldResidual_apply fullE fullL fullM fullN fullOffset fullRecord fullRhs fullU fullVP full_complete full_end_count full_end_support full_split functional_expansion functionals hom_two inactiveP injectLane injectU lateMap liftVec lineBasis_lift opened_compensation original_batch originals own_u_zero preparedParts queryOriginals queryOriginals_repeated rawVector raw_mle repeatV repeat_record restV restrict_inject row28_lift row28_zero seven_prepared slotsMap sourceColumns source_u source_value specified_slots transport_equation
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PVSim.Round23 PVSim.Round23.Provenance
open PrivacyGame PrivacyGame.Chain CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section Game
variable {A B Pi R C : Type} [Fintype A] [Fintype B] [Nonempty B] [Fintype Pi] [Fintype C]

/-- A mass over the Space is the mu-weighted mixture of the per-pc tape masses. -/
theorem mass_spaceK55 {N : Nat} [Nonempty C] (mu : C → ℚ) (e : Space A B C N → Prop) :
    mass (weightK51 (A := A) (B := B) (N := N) mu) e =
      ∑ pc : (A → B) × C, ((uniform : (A → B) → ℚ) pc.1 * mu pc.2) *
        mass (uniform : (Fin N → B) → ℚ) (fun u => e (pc.1, pc.2, u)) := by
  rw [massK51, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem omega_sum55 [Nonempty C] (mu : C → ℚ) (hmu : ∑ c, mu c = 1) :
    ∑ pc : (A → B) × C, ((uniform : (A → B) → ℚ) pc.1 * mu pc.2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, hmu, mul_one, sum_uniform51]

theorem average_swap55 {X Y : Type} [Fintype X] [Fintype Y] (F : X → Y → ℚ) :
    average (fun x => average (fun y => F x y)) = average (fun y => average (fun x => F x y)) := by
  unfold average
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  ring

/-- The weighted analogue of `common_output`. -/
theorem common_outputK55 {N : Nat} [Nonempty C] (mu : C → ℚ) (out : Space A B C N → Bool) :
    mass (weightK51 (A := A) (B := B) (N := N) mu) (fun x => out x = true) =
      ∑ c : C, mu c * average (fun u : Fin N → B => average (fun h : A → B => bit (out (h, c, u)))) := by
  rw [massK51]
  have inner : ∀ (h : A → B) (c : C), mass (uniform : (Fin N → B) → ℚ) (fun u => out (h, c, u) = true) =
      average (fun u : Fin N → B => bit (out (h, c, u))) := by
    intro h c
    rw [mass_uniform_average]
    apply congrArg average; funext u
    cases out (h, c, u) <;> simp [bit]
  simp only [inner]
  calc ∑ h : A → B, (uniform : (A → B) → ℚ) h *
        ∑ c : C, mu c * average (fun u : Fin N → B => bit (out (h, c, u)))
      = ∑ c : C, mu c * ∑ h : A → B, (uniform : (A → B) → ℚ) h *
          average (fun u : Fin N → B => bit (out (h, c, u))) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c _
        apply Finset.sum_congr rfl; intro h _
        ring
    _ = ∑ c : C, mu c * average (fun u : Fin N → B => average (fun h : A → B => bit (out (h, c, u)))) := by
        apply Finset.sum_congr rfl; intro c _
        congr 1
        rw [← average_swap55 (fun (h : A → B) (u : Fin N → B) => bit (out (h, c, u)))]
        unfold average uniform
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro h _
        ring

theorem hop01K55 {N Q1 Q2 : Nat} [Nonempty C] (mu : C → ℚ) (S : Finset A) (p : C → Tree A B Pi N)
    (d : TwoPhase A B Pi R Q1 Q2) :
    mass (weightK51 (A := A) (B := B) (N := N) mu) (fun x => G0 p d x = true) =
      mass (weightK51 (A := A) (B := B) (N := N) mu) (fun x => G1 S p d x = true) := by
  rw [common_outputK55, common_outputK55]
  apply Finset.sum_congr rfl; intro c _
  congr 1
  have he := prefix_expectation d.before (sharedTree S (p c)) (fun _ => none)
    (fun z => bit (real (d.after z.2.1 z.1) z.2.2))
  simpa only [G0, G1, complete_none, real_sharedTree, average_const] using he

/-- `game_final55`: the game-level bound on the game's own Space with the coin law `mu`.  Premises are
those of `game_final49` (law, alias, collision, one-sided model approximation), with the coin-averaged
quantities weighted by `mu` and the PreAny / Hit masses taken over the weighted Space. -/
theorem game_final55 {Y : Type} [Fintype Y] [Nonempty C] {n Q1 Q2 : Nat}
    (S : Finset A) (p : C → Tree A B Pi n)
    (mark : Pi → A → Prop) (det : Pi → A → Option B) (b1 : ∀ c, B1 S (p c) mark det)
    (d : TwoPhase A B Pi R Q1 Q2)
    (mu : C → ℚ) (hmu0 : ∀ c, 0 ≤ mu c) (hmu : ∑ c, mu c = 1)
    (v : ((A → B) × C) → Y → ℚ) (hv : ∀ pc y, 0 ≤ v pc y)
    (gm : ((A → B) × C) → Y → Pi) (badI : ((A → B) × C) → Y → Prop)
    (collision : ((A → B) × C) → (Fin n → B) → Prop)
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
        have := game_off49 S p mark det b1 d (pc.1, pc.2, u) (fun h => hoff (by tauto))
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

end PTOP.AspisPrivacyCertificate55dP

#print axioms PTOP.AspisPrivacyCertificate55dP.mass_spaceK55
#print axioms PTOP.AspisPrivacyCertificate55dP.omega_sum55
#print axioms PTOP.AspisPrivacyCertificate55dP.common_outputK55
#print axioms PTOP.AspisPrivacyCertificate55dP.hop01K55
#print axioms PTOP.AspisPrivacyCertificate55dP.game_final55
