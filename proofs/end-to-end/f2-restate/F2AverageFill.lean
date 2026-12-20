import F2AverageGrouping

/-! Distribution and consumption on a single prospective fill tape.
The reference is explicit and independent. No property of OsRandom
is obtained by inspecting the source. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall ManySpend.FiniteLaw ManySpend.PublicSampler
open WitnessHardnessN1 F2Morning
open M31AcceptFiber (Word)
open PTOP.T1AssemblyPivot (indicator)
attribute [local irreducible] Finset.univ

theorem saltPrefix_consumed (c : Key → Key) (k : Nat) (t r : Raw)
    (h : saltPrefix c k t r) :
    r.IsSuffix t ∧ t.length + r.countP rejected =
      r.length + k*8 + t.countP rejected := by
  obtain ⟨_,e,_⟩ := (saltPrefix_iff c k t r).mp h
  exact readWords_consumption t _ _ r e

theorem saltPrefix_completed (c : Key → Key) (k : Nat) (t : Raw) :
    (∃ r, saltPrefix c k t r) ↔ completed (allReject (n := k) c) (readWords t (k*8)).1 := by
  simp_rw [saltPrefix_iff]
  constructor
  · rintro ⟨r,v,e,h⟩
    exact ⟨v,congrArg Prod.fst e,h⟩
  · rintro ⟨v,e,h⟩
    exact ⟨(readWords t (k*8)).2,v,Prod.ext e rfl,h⟩

theorem saltPrefix_cdf (fill : Law (Option Word)) (okMass : ℚ)
    (hu : ∀ E : Word → Prop, fill.mass (returnedWordEvent E) = okMass * (uniformLaw Word).mass E)
    (fuel k : Nat) (c : Key → Key) :
    (tapeLaw fill fuel).mass (fun t => ∃ r, saltPrefix c k (List.ofFn t) r) =
      (wordPrefix fill fuel k).mass (completed (fun _ : Fin k → Key => True)) *
        trigger c k := by
  rw [← native_trigger_mass fill okMass hu fuel k c,mass_expectation,mass_expectation]
  simp_rw [saltPrefix_completed]
  exact readWords_law fill fuel (k*8)
    (fun o => indicator (completed (allReject (n := k) c) o))

def referenceFill := push (uniformLaw Word) some

theorem available_prefix_le (fuel k : Nat) (c : Key → Key)
    (ok : (Fin fuel → Option Word) → Prop) :
    (tapeLaw referenceFill fuel).mass (fun t => (∃ r, saltPrefix c k (List.ofFn t) r) ∧ ok t)
      ≤ trigger c k := by
  have hu : ∀ E : Word → Prop, referenceFill.mass (returnedWordEvent E) =
      1 * (uniformLaw Word).mass E := by
    intro E
    rw [referenceFill,mass_push,one_mul]
    rfl
  apply (AspisRR.RealDelivered.mass_mono_support _ _
    (fun t => ∃ r, saltPrefix c k (List.ofFn t) r) (fun _ _ h => h.1)).trans
  rw [saltPrefix_cdf referenceFill 1 hu]
  exact mul_le_of_le_one_left (pow_nonneg (AspisRR.RealHidden.mass_nonneg _ _) _)
    (AspisRR.RealCoupling.mass_le_one _ _)

#print axioms saltPrefix_consumed
#print axioms saltPrefix_completed
#print axioms saltPrefix_cdf
#print axioms available_prefix_le
end AspisE2E.F2Average
