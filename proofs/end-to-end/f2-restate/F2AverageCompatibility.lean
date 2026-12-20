import F2AverageFresh

/-! A batch can always be sampled as independent private reduction coins.
Only new hits outside the original collision event consume probability slack. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall ManySpend.FiniteLaw
open F2Keyed F2WitnessIdeal WitnessHardnessN1
open UtxoConservation (epsP2Coll)
open PTOP.T1AssemblyPivot (indicator)
open AspisV8R15.ExactTowerBase (M31Exact)
attribute [local irreducible] Finset.univ

structure Tuple where
  owner : Key
  value : Fin (2^30)
  asset : M31Exact

def Tuple.commit (a : Tuple) := R0P.noteCommitment a.owner a.value.val a.asset

abbrev Batch (n : Nat) := Fin n → Key

variable {I H : Type} {D : I → Type} (Phi : Law I) (L : ∀ i, Law (D i)) (n : Nat)
    (history : (Σ i, D i) → H) (note : H → Tuple) (Z F : (Σ i, D i) → Prop)

def withBatch (z : Tagged D (Batch n)) : Prop :=
  F (erase z) ∨ (Z (erase z) ∧ distinctCollision (note (history (erase z))).commit z.1.2)

def newMass : ℚ :=
  expectation (Law.sigmaD Phi L) fun a =>
    if Z a ∧ ¬ F a then (uniformLaw (Batch n)).mass
      (distinctCollision (note (history a)).commit) else 0

theorem withBatch_mass :
    (freshLaw Phi L (uniformLaw (Batch n))).mass (withBatch n history note Z F) =
      (Law.sigmaD Phi L).mass F + newMass Phi L n history note Z F := by
  unfold withBatch newMass
  rw [fresh_mass Phi L _ (fun a x => F a ∨ (Z a ∧
      distinctCollision (note (history a)).commit x)), mass_expectation, ← expectation_add]
  apply congrArg (expectation (Law.sigmaD Phi L))
  funext a
  by_cases f : F a
  · simp [f,indicator,mass_true]
  by_cases z : Z a
  · simp [f,z,indicator]
  · simp [f,z,indicator,Law.mass]

theorem withBatch_credit (h : H) :
    let U := uniformLaw (Batch n)
    let B := freshLaw Phi L U
    let hit := withBatch n history note Z F
    (Law.sigmaD Phi L).mass (fun a => Z a ∧ history a = h) *
      U.mass (distinctCollision (note h).commit) ≤
    B.mass (fun z => (Z (erase z) ∧ hit z) ∧ history (erase z) = h) := by
  intro U B hit
  let E := fun a => Z a ∧ history a = h
  let C := distinctCollision (n := n) (note h).commit
  have e : B.mass (fun z => E (erase z) ∧ C z.1.2) = (Law.sigmaD Phi L).mass E * U.mass C := by
    rw [fresh_mass Phi L U (fun a x => E a ∧ C x),mass_expectation,mul_comm,
      ← expectation_smul]
    apply congrArg (expectation (Law.sigmaD Phi L))
    funext a
    by_cases ha : E a
    · simp [ha,indicator]
    · simp [ha,indicator,Law.mass]
  rw [← e]
  apply AspisRR.RealDelivered.mass_mono_support
  rintro z _ ⟨⟨hz,he⟩,hc⟩
  refine ⟨⟨hz,Or.inr ⟨hz,?_⟩⟩,he⟩
  rw [he]
  exact hc

theorem withBatch_global (hF : ∀ a, F a → GlobalPoseidon2Collision4)
    (z : Tagged D (Batch n)) (hz : withBatch n history note Z F z) :
    GlobalPoseidon2Collision4 := by
  rcases hz with hf | ⟨_,hc⟩
  · exact hF _ hf
  let a := note (history (erase z))
  apply probe_global a.owner a.value a.asset z.1.2
  rw [probe_run]
  exact hc

theorem withBatch_CR_iff (N : Nat) (hF : ∀ a, F a → GlobalPoseidon2Collision4) :
    Poseidon2CR4Bound (freshLaw Phi L (uniformLaw (Batch n))).mass N epsP2Coll
      (withBatch n history note Z F) ↔
    newMass Phi L n history note Z F ≤ epsP2Coll N - (Law.sigmaD Phi L).mass F := by
  rw [le_sub_iff_add_le', ← withBatch_mass]
  refine ⟨fun h => h.2.2,fun h => ⟨?_,withBatch_global n history note Z F hF,h⟩⟩
  intro E E' he
  exact AspisRR.RealDelivered.mass_mono_support _ _ _ (fun a _ => he a)

#print axioms withBatch_mass
#print axioms withBatch_credit
#print axioms withBatch_global
#print axioms withBatch_CR_iff
end AspisE2E.F2Average
