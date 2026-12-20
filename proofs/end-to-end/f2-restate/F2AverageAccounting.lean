import F2AverageSchedule

/-! The old event and the private probe share one probability charge.
The balance is evaluated on the outer tape, before the conditional run. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall ManySpend.FiniteLaw
open F2Keyed WitnessHardnessN1
open PTOP.T1AssemblyPivot (indicator)
open UtxoConservation (epsP2Coll)
attribute [local irreducible] Finset.univ

variable {I : Type} {D : Record I → Type} (Phi : Law (Record I)) (L : ∀ i, Law (D i)) (n : Nat)

abbrev baseLaw := Law.sigmaD Phi L
abbrev augmented := freshLaw Phi L (uniformLaw (Batch n))
abbrev long (a : Σ i, D i) := marked a.1
abbrev combined (F : (Σ i, D i) → Prop) := withBatch n Sigma.fst tupleOf long F

theorem trigger_credit (F : (Σ i, D i) → Prop) :
    3/8 * (baseLaw Phi L).mass long - expectation Phi (balance n) ≤
      (augmented Phi L n).mass (fun z => long (erase z) ∧ combined n F z) := by
  let E := fun (a : Σ i, D i) (x : Batch n) =>
    long a ∧ distinctCollision (tupleOf a.1).commit x
  apply le_trans (b := (augmented Phi L n).mass (fun z => E (erase z) z.1.2))
  · rw [fresh_mass Phi L _ E,baseLaw,mass_expectation,tagged_expectation,tagged_expectation,
        ← expectation_smul,← expectation_sub]
    apply expectation_mono
    intro i
    simp only [E,long,expectation_const]
    by_cases h : marked i
    · simp [h,balance,indicator,chance]
    · simp [h,balance,indicator,Law.mass]
  · exact AspisRR.RealDelivered.mass_mono_support _ _ _
      (fun _ _ h => ⟨h.1,Or.inr h⟩)

theorem combined_charge (W G F : (Σ i, D i) → Prop)
    (step : ∀ a ∈ (baseLaw Phi L).weights.map Prod.fst, ¬ long a → W a → G a ∨ F a) :
    (baseLaw Phi L).mass (fun a => W a ∨ long a) ≤
      (baseLaw Phi L).mass G + 8/3 * (augmented Phi L n).mass (combined n F) +
      8/3 * expectation Phi (balance n) := by
  let U := uniformLaw (Batch n)
  let B := augmented Phi L n
  let C := combined n F
  let Z := fun z : Tagged D (Batch n) => long (erase z)
  have hz : B.mass Z = (baseLaw Phi L).mass long := erase_mass Phi L U long
  have hg : B.mass (fun z => G (erase z)) = (baseLaw Phi L).mass G := erase_mass Phi L U G
  have hw : (baseLaw Phi L).mass (fun a => W a ∨ long a) ≤
      B.mass (fun z => G (erase z) ∨ (C z ∨ Z z)) := by
    rw [← erase_mass Phi L U (fun a => W a ∨ long a)]
    apply AspisRR.RealDelivered.mass_mono_support
    intro z hz' h
    by_cases hL : long (erase z)
    · exact Or.inr (Or.inr hL)
    rcases step _ (erase_support Phi L U _ hz') hL (h.resolve_right hL) with a | a
    · exact Or.inl a
    · exact Or.inr (Or.inl (Or.inl a))
  have hu := AspisRR.RealComposition.mass_or_le B (fun z => G (erase z)) (fun z => C z ∨ Z z)
  have hi := covered_union B C Z C (fun _ _ h => h)
  have hm : B.mass (fun z => Z z ∧ C z) ≤ B.mass C :=
    AspisRR.RealDelivered.mass_mono_support _ _ _ (fun _ _ h => h.2)
  have hc : 3/8 * (baseLaw Phi L).mass long - expectation Phi (balance n) ≤
      B.mass (fun z => Z z ∧ C z) := trigger_credit Phi L n F
  change _ ≤ _ + 8/3 * B.mass C + _
  linarith only [hz,hg,hw,hu,hi,hm,hc]

def samplingError := max 0 (8/3 * expectation Phi (balance n) - 1/2^219)

def collisionError (F : (Σ i, D i) → Prop) (N : Nat) :=
  max 0 (newMass Phi L n Sigma.fst tupleOf long F -
    (epsP2Coll N - (baseLaw Phi L).mass F))

theorem zero_sampling {k m : Nat} (g : Generated k m Phi)
    (hk : k = 4096) (hn : n = 2^110) (hm : m ≤ 2^21) :
    samplingError Phi n = 0 := by
  exact max_eq_left (by linarith only [adaptive_residual g n hk hn hm])

theorem zero_collision_iff (F : (Σ i, D i) → Prop) (N : Nat)
    (hF : ∀ a, F a → GlobalPoseidon2Collision4) :
    collisionError Phi L n F N = 0 ↔
      Poseidon2CR4Bound (augmented Phi L n).mass N epsP2Coll (combined n F) := by
  rw [withBatch_CR_iff Phi L n Sigma.fst tupleOf long F N hF]
  exact max_eq_left_iff.trans sub_nonpos

theorem charged_budget (W G F : (Σ i, D i) → Prop)
    (step : ∀ a ∈ (baseLaw Phi L).weights.map Prod.fst, ¬ long a → W a → G a ∨ F a)
    (N QP e NH NU : Nat) (heq : N = QP + 8000*e + NH)
    (hp : QP ≤ 2^112) (he : e ≤ 2^20) (hb : NH ≤ 2^112) (hu : NU ≤ 2^32)
    (hg : (baseLaw Phi L).mass G ≤ epsB4 NU N) :
    (baseLaw Phi L).mass (fun a => W a ∨ long a) ≤
      (((N : ℚ)+1)/2^115 + 3*(N : ℚ)/2^34)/2^100 +
        samplingError Phi n + 8/3 * collisionError Phi L n F N := by
  have h := combined_charge Phi L n W G F step
  rw [withBatch_mass Phi L n Sigma.fst tupleOf long F] at h
  have ht : epsB4 NU N + 8/3 * epsP2Coll N + 1/2^219 ≤
      (((N : ℚ)+1)/2^115 + 3*(N : ℚ)/2^34)/2^100 :=
    component_budget N QP e NH NU heq hp he hb hu
  have hs : 8/3 * expectation Phi (balance n) - 1/2^219 ≤ samplingError Phi n :=
    le_max_right _ _
  have hc : newMass Phi L n Sigma.fst tupleOf long F -
      (epsP2Coll N - (baseLaw Phi L).mass F) ≤ collisionError Phi L n F N := le_max_right _ _
  linarith only [hg,h,ht,hs,hc]

#print axioms trigger_credit
#print axioms combined_charge
#print axioms zero_sampling
#print axioms zero_collision_iff
#print axioms charged_budget
end AspisE2E.F2Average
