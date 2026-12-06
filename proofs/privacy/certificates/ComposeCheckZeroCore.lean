import ComposeFinalWu

/-! epschk: pure cores, without an assumption that a reached check succeeds. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeCheckZero
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot
open PrivacyGame ComposeStop45P ComposeTerminal31P ComposeFactor38P ComposeWidths35P
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- ADDED environment premise: both callbacks succeed on every material.
It has no witness, tape, challenge law, or validity argument. -/
def allocation_total_added
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool) : Prop :=
  (∀ m k, allocateWeights m k = true) ∧ (∀ q, allocateEvaluation q = true)

theorem allocation_total_true :
    allocation_total_added (fun _ _ => true) (fun _ => true) := ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem allocation_false_not_total :
    ¬ allocation_total_added (fun _ _ => false) (fun _ => false) := by
  intro h
  have he := h.2 (fun _ => fun _ => 0)
  cases he

/-- These environment failures are inside the binding checked class. -/
theorem allocations_in_checked_class :
    arithmeticClass31 .weightsAllocation ∧ arithmeticClass31 .evaluationAllocation := by
  constructor <;> trivial

/-- The helper pole is a different outcome, so the two cut predicates are disjoint. -/
theorem checked_pole_disjoint {C D : Type} (s : CallInputs21 C D) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State) (j : Nat) (x : Slice38 s store) :
    ¬ (PoleCut45 s store sigma j x ∧ CheckedCut45 s store sigma j x) := by
  rintro ⟨hp,tag,ht,he⟩
  unfold PoleCut45 at hp
  rw [hp] at he
  cases he

/-- The exact finite uniform mass interface: zero means no tape fires. -/
theorem mass_uniform_zero_iff {X : Type} [Fintype X] [Nonempty X] (E : X → Prop) :
    mass (uniform : X → ℚ) E = 0 ↔ ∀ x, ¬ E x := by
  rw [mass_card45]
  have hc : (Fintype.card X : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [div_eq_zero_iff, or_iff_left hc, Nat.cast_eq_zero, Finset.card_eq_zero]
  constructor
  · intro h x hx
    have hm : x ∈ Finset.univ.filter E := by simp [hx]
    rw [h] at hm
    simpa using hm
  · intro h
    ext x
    simp [h x]

/-- Zero terminal makes the validity predicate true even at nonzero witnesses.
No coverage or helper-clearance hypothesis is added or used. -/
theorem validCov_zero_terminal
    {F E A B Ch C : Type*} [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    {n m nq : Nat} (pivot : Fin n → Bool) (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (issued : C → SpecAttempt.Public F E Ch n m nq)
    (cov : Prop) (clear : C → Prop) (W : C → Columns F n) :
    ComposeFinalW.validCov pivot base aSource bSource (fun _ _ _ => 0)
      bTyped issued cov clear W := by
  intro i _ _ _ a b
  change cube n (fun _ => (0 : F)) = 0
  rw [cube_const, mul_zero]

#print axioms allocation_total_true
#print axioms allocation_false_not_total
#print axioms allocations_in_checked_class
#print axioms checked_pole_disjoint
#print axioms mass_uniform_zero_iff
#print axioms validCov_zero_terminal
end PTOP.ComposeCheckZero
end
