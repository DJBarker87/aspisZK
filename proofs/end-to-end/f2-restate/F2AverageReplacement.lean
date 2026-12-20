import F2AverageSampled

/-! Exact CR4 compatibility at the original event and the replacement.
Hits of the old campaign on triggered paths are removed before charging
the batch. One averaged inequality remains. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall ManySpend.FiniteLaw
open F2Keyed WitnessHardnessN1
open UtxoConservation (epsP2Coll)
open PTOP.T1AssemblyPivot (indicator)

variable {I : Type} {D : Record I → Type} (Phi : Law (Record I)) (L : ∀ i, Law (D i)) (n : Nat)
    (F : (Σ i, D i) → Prop)

def triggerMass := expectation Phi (fun i => if marked i then chance n (tupleOf i) else 0)

theorem replacement_mass :
    newMass Phi L n Sigma.fst tupleOf long (outside F) = triggerMass Phi n := by
  unfold newMass triggerMass
  rw [tagged_expectation]
  apply congrArg (expectation Phi)
  funext i
  by_cases h : marked i <;> simp [long,outside,h,chance,expectation_const]

theorem old_split :
    (baseLaw Phi L).mass F = (baseLaw Phi L).mass (outside F) +
      (baseLaw Phi L).mass (fun a => F a ∧ long a) := by
  simp only [mass_expectation,← expectation_add]
  apply congrArg (expectation _)
  funext a
  by_cases h : long a <;> by_cases f : F a <;> simp [outside,indicator,h,f]

def unused (N : Nat) := epsP2Coll N - (baseLaw Phi L).mass F

def replacementError (N : Nat) := max 0 (triggerMass Phi n -
    ((baseLaw Phi L).mass (fun a => F a ∧ long a) + unused Phi L F N))

theorem replacement_error (N : Nat) :
    collisionError Phi L n (outside F) N = replacementError Phi L n F N := by
  unfold collisionError replacementError unused
  rw [replacement_mass,old_split Phi L F]
  congr 1
  ring

theorem old_to_combined_iff (N : Nat)
    (old : Poseidon2CR4Bound (baseLaw Phi L).mass N epsP2Coll F) :
    Poseidon2CR4Bound (augmented Phi L n).mass N epsP2Coll (combined n (outside F)) ↔
      triggerMass Phi n ≤ (baseLaw Phi L).mass (fun a => F a ∧ long a) +
        unused Phi L F N := by
  rw [← zero_collision_iff Phi L n (outside F) N (fun a h => old.2.1 a h.1),
    replacement_error]
  exact max_eq_left_iff.trans sub_nonpos

theorem replacement_le_of_old (N : Nat)
    (old : Poseidon2CR4Bound (baseLaw Phi L).mass N epsP2Coll F) :
    replacementError Phi L n F N ≤ max 0 (triggerMass Phi n -
      (baseLaw Phi L).mass (fun a => F a ∧ long a)) := by
  have h : 0 ≤ unused Phi L F N := sub_nonneg.mpr old.2.2
  exact max_le_max le_rfl (sub_le_sub_left (le_add_of_nonneg_right h) _)

theorem sampled_zero {S : Type} (p : Sampler S I) (s : S) (k m : Nat)
    (hk : k = 4096) (hn : n = 2^110) (hm : m ≤ 2^21) :
    samplingError (sampledLaw p k m s) n = 0 :=
  zero_sampling _ n (sampled_generated p k m s) hk hn hm

#print axioms replacement_mass
#print axioms old_split
#print axioms replacement_error
#print axioms old_to_combined_iff
#print axioms replacement_le_of_old
#print axioms sampled_zero
end AspisE2E.F2Average
