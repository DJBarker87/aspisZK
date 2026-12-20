import F2AverageScan
import F2Reduction

/-! Bound the mass of an event by counting the possible target keys
at each auxiliary input. The event may inspect the private tag. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall ManySpend.FiniteLaw
open WitnessHardnessN1 F2WitnessIdeal
open PTOP.T1AssemblyPivot (indicator)
attribute [local irreducible] Finset.univ

variable {Ω A : Type} (L : Law Ω) (key : Ω → Key) (aux : Ω → A)

theorem fibre_charge (hu : KeyUniformIndep L key aux) (S : A → Finset Key) :
    L.mass (fun w => key w ∈ S (aux w)) =
      expectation L (fun w => ((S (aux w)).card:ℚ)) / p8 := by
  rw [← sum_mass_partition L key]
  have e (k : Key) :
      L.mass (fun w => key w = k ∧ key w ∈ S (aux w)) =
      L.mass (fun w => k ∈ S (aux w)) / p8 := by
    rw [← hu k (fun a => k ∈ S a)]
    apply HonestCall.Rev2.mass_congr_support
    intro w _
    exact and_congr_right fun h => by rw [h]
  have f (T : Finset Key) :
      ∑ k ∈ T, L.mass (fun w => k ∈ S (aux w)) =
      expectation L (fun w => ∑ k ∈ T, indicator (k ∈ S (aux w))) := by
    induction T using Finset.induction_on with
    | empty => simp [expectation_const]
    | @insert k T h ih =>
      simp only [Finset.sum_insert h,expectation_add]
      rw [ih,mass_expectation]
  simp_rw [e]
  rw [← Finset.sum_div,f]
  congr 1
  apply congrArg (expectation L)
  funext w
  have h (T : Finset Key) : ∑ k : Key, indicator (k ∈ T) = (T.card:ℚ) := by
    calc
      _ = ∑ k ∈ T, indicator (k ∈ T) := by
        symm
        exact Finset.sum_subset (Finset.subset_univ _) (fun k _ hn => by simp [indicator,hn])
      _ = ∑ _k ∈ T, (1:ℚ) := Finset.sum_congr rfl fun k hk => by simp [indicator,hk]
      _ = _ := by simp
  exact h _

def fibre (E : Ω → Prop) (a : A) : Finset Key :=
  Finset.univ.filter fun k => ∃ w ∈ L.weights.map Prod.fst, aux w = a ∧ E w ∧ key w = k

theorem fibre_bound (hu : KeyUniformIndep L key aux) (E : Ω → Prop) :
    L.mass E ≤ expectation L (fun w => ((fibre L key aux E (aux w)).card:ℚ)) / p8 := by
  rw [← fibre_charge L key aux hu]
  apply AspisRR.RealDelivered.mass_mono_support
  intro w hw he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw,rfl,he,rfl⟩

theorem fibre_image {B : Type} (E : Ω → Prop) (a : A) (T : Finset B) (out : B → Key)
    (h : ∀ w ∈ L.weights.map Prod.fst, aux w = a → E w → ∃ t ∈ T, out t = key w) :
    (fibre L key aux E a).card ≤ T.card := by
  apply le_trans _ (Finset.card_image_le (s := T) (f := out))
  apply Finset.card_le_card
  intro k hk
  obtain ⟨w,hw,ha,he,rfl⟩ := (Finset.mem_filter.mp hk).2
  exact Finset.mem_image.mpr (h w hw ha he)

#print axioms fibre_charge
#print axioms fibre_bound
#print axioms fibre_image
end AspisE2E.F2Average
