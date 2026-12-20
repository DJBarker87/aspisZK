import F2AverageBudget
import F2AverageRaw

/-! Sum over reached histories with subprobability weights. The actual
law stays arbitrary. Two explicit differences price disagreement with
the raw reference experiment. No conditioning on a successful run. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall ManySpend.FiniteLaw
open AspisE2E.WitnessHardnessN1 (Key p8)
attribute [local irreducible] Finset.univ

variable {H Ω : Type}

def weighted (S : Finset H) (w : H → ℚ) (c : H → Key → Key)
    (n : Nat) (E : (Key → Key) → (Fin n → Key) → Prop) : ℚ :=
  ∑ h ∈ S, w h * (uniformLaw (Fin n → Key)).mass (E (c h))

theorem weighted_tail (S : Finset H) (w : H → ℚ) (c : H → Key → Key)
    (hw : ∀ h ∈ S, 0 ≤ w h) (hu : ∑ h ∈ S, w h ≤ 2^21)
    (n : Nat) (hn : n = threshold) :
    3/8 * weighted S w c n (fun f t => allReject f t) ≤ weighted S w c n (fun f t => hit f t) + 3/8 * (1/2^219) := by
  obtain ⟨hk, hr, hq⟩ := threshold_parameters
  rw [← hn] at hk hr hq
  have hres := threshold_residual _ (Finset.sum_nonneg hw) hu n
    (hn.symm ▸ (by norm_num [threshold] : 240 ≤ threshold))
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hres (by norm_num)))
  unfold weighted
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro h hh
  have ht := raw_tail (c h) n (19/50) (3/8) (by norm_num) hk hr hq (by norm_num)
  have hm := mul_le_mul_of_nonneg_left ht (hw h hh)
  linarith only [hm]

/-- Reuse a single collision event for both the previous reduction
and the long-prefix event. Only mass outside that prefix is added. -/
theorem covered_union (L : Law Ω) (X Z F : Ω → Prop)
    (hx : ∀ a ∈ L.weights.map Prod.fst, X a → F a) :
    L.mass (fun a => X a ∨ Z a) + L.mass (fun a => Z a ∧ F a) ≤
      L.mass Z + L.mass F := by
  unfold Law.mass
  have nn := L.nonnegative
  generalize L.weights = ws at *
  induction ws with
  | nil => simp
  | cons z ws ih =>
    have h := hx z.1 List.mem_cons_self
    have h0 := nn z List.mem_cons_self
    have hi := ih (fun a ha => hx a (List.mem_cons_of_mem z.1 ha))
      (fun a ha => nn a (List.mem_cons_of_mem z ha))
    simp only [List.map_cons, List.sum_cons]
    by_cases x : X z.1 <;> by_cases y : Z z.1 <;> by_cases f : F z.1 <;>
      simp only [x,y,f,true_or,false_or,true_and,false_and,ite_true,ite_false] <;>
      first | exact False.elim (f (h x)) | linarith only [hi,h0]

def excess (L : Law Ω) (Z : Ω → Prop) (A : ℚ) := max 0 (L.mass Z - A)
def deficit (L : Law Ω) (Z F : Ω → Prop) (C : ℚ) :=
  max 0 (C - L.mass (fun a => Z a ∧ F a))

theorem averaged_union (L : Law Ω) (X Z F : Ω → Prop)
    (hx : ∀ a ∈ L.weights.map Prod.fst, X a → F a)
    (S : Finset H) (w : H → ℚ) (c : H → Key → Key)
    (hw : ∀ h ∈ S, 0 ≤ w h) (hu : ∑ h ∈ S, w h ≤ 2^21)
    (n : Nat) (hn : n = threshold) :
    let A := weighted S w c n (fun f t => allReject f t)
    let C := weighted S w c n (fun f t => hit f t)
    L.mass (fun a => X a ∨ Z a) ≤ 8/3 * L.mass F + 1/2^219 +
      excess L Z A + 8/3 * deficit L Z F C := by
  intro A C
  have hu' := covered_union L X Z F hx
  have hp : L.mass (fun a => Z a ∧ F a) ≤ L.mass F :=
    AspisRR.RealDelivered.mass_mono_support _ _ _ (fun _ _ h => h.2)
  have ha : L.mass Z - A ≤ excess L Z A := le_max_right _ _
  have hc : C - L.mass (fun a => Z a ∧ F a) ≤ deficit L Z F C := le_max_right _ _
  have ht : 3/8 * A ≤ C + 3/8 * (1/2^219) := weighted_tail S w c hw hu n hn
  linarith only [hu', hp, ha, hc, ht]

#print axioms weighted_tail
#print axioms covered_union
#print axioms averaged_union
end AspisE2E.F2Average
