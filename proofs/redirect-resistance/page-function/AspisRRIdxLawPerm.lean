import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith

/-! Finite averaging lemma over permutations `Equiv.Perm α`: for any injective tuple
`p : ι → α`, the mean over `s : Equiv.Perm α` of `g (fun i => s⁻¹ (p i))` does not depend
on `p` and equals the mean of `g` over all injective tuples `ι → α`. -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace AspisRRIdxLaw

/-- Mean of a rational function over all permutations of a finite type `α`. -/
def permMean {α : Type} [Fintype α] (f : Equiv.Perm α → ℚ) : ℚ :=
  (∑ s : Equiv.Perm α, f s) / (Fintype.card (Equiv.Perm α) : ℚ)

/-- Finset of all injective tuples `ι → α`. -/
def injSet (ι α : Type) [Fintype ι] [Fintype α] : Finset (ι → α) :=
  Finset.univ.filter Function.Injective

/-- Mean of a rational function over all injective tuples `ι → α`. -/
def injMean {ι α : Type} [Fintype ι] [Fintype α] (g : (ι → α) → ℚ) : ℚ :=
  (∑ p ∈ injSet ι α, g p) / ((injSet ι α).card : ℚ)

/-- Any two injective tuples `p, q : ι → α` into a finite type `α` differ by a permutation. -/
theorem perm_exists_of_injective {α ι : Type} [Fintype α] [Fintype ι]
    (p q : ι → α) (hp : Function.Injective p) (hq : Function.Injective q) :
    ∃ σ : Equiv.Perm α, ∀ i, σ (q i) = p i := by
  let Sp : Finset α := Finset.univ.image p
  let Sq : Finset α := Finset.univ.image q
  let ep : ι ≃ {x : α // x ∈ Sp} :=
    Equiv.ofBijective
      (fun i => ⟨p i, Finset.mem_image_of_mem p (Finset.mem_univ i)⟩)
      ⟨fun i j h => hp (congrArg Subtype.val h),
       fun ⟨x, hx⟩ => by
         rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
         exact ⟨i, rfl⟩⟩
  let eq : ι ≃ {x : α // x ∈ Sq} :=
    Equiv.ofBijective
      (fun i => ⟨q i, Finset.mem_image_of_mem q (Finset.mem_univ i)⟩)
      ⟨fun i j h => hq (congrArg Subtype.val h),
       fun ⟨x, hx⟩ => by
         rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
         exact ⟨i, rfl⟩⟩
  let eIn : {x : α // x ∈ Sq} ≃ {x : α // x ∈ Sp} := eq.symm.trans ep
  have hcardIn : Fintype.card {x : α // x ∈ Sq} = Fintype.card {x : α // x ∈ Sp} :=
    Fintype.card_congr eIn
  have hcardOut : Fintype.card {x : α // x ∉ Sq} = Fintype.card {x : α // x ∉ Sp} := by
    have hqC := Fintype.card_subtype_compl (fun x : α => x ∈ Sq)
    have hpC := Fintype.card_subtype_compl (fun x : α => x ∈ Sp)
    omega
  let eOut : {x : α // x ∉ Sq} ≃ {x : α // x ∉ Sp} := Fintype.equivOfCardEq hcardOut
  let σ : Equiv.Perm α :=
    (Equiv.sumCompl (fun x : α => x ∈ Sq)).symm.trans
      ((Equiv.sumCongr eIn eOut).trans (Equiv.sumCompl (fun x : α => x ∈ Sp)))
  refine ⟨σ, fun i => ?_⟩
  have hqi : q i ∈ Sq := Finset.mem_image_of_mem q (Finset.mem_univ i)
  have h1 : (Equiv.sumCompl (fun x : α => x ∈ Sq)).symm (q i) = Sum.inl ⟨q i, hqi⟩ := by
    apply (Equiv.sumCompl (fun x : α => x ∈ Sq)).injective
    simp
  have h2 : eIn ⟨q i, hqi⟩ = ⟨p i, Finset.mem_image_of_mem p (Finset.mem_univ i)⟩ := by
    change ep (eq.symm (eq i)) = ep i
    rw [Equiv.symm_apply_apply]
  change (Equiv.sumCompl (fun x : α => x ∈ Sp))
    ((Equiv.sumCongr eIn eOut) ((Equiv.sumCompl (fun x : α => x ∈ Sq)).symm (q i))) = p i
  rw [h1, Equiv.sumCongr_apply, Sum.map_inl, h2]
  rfl

/-- The sum over `s : Equiv.Perm α` of `g (s⁻¹ ∘ p)` does not depend on the injective tuple `p`. -/
theorem perm_sum_inv_eq {α ι : Type} [Fintype α] [Fintype ι]
    (p q : ι → α) (hp : Function.Injective p) (hq : Function.Injective q)
    (g : (ι → α) → ℚ) :
    (∑ s : Equiv.Perm α, g (fun i => s⁻¹ (p i))) =
      ∑ s : Equiv.Perm α, g (fun i => s⁻¹ (q i)) := by
  obtain ⟨σ, hσ⟩ := perm_exists_of_injective p q hp hq
  have hfun : ∀ s : Equiv.Perm α,
      (fun i => s⁻¹ (p i)) = (fun i => (σ⁻¹ * s)⁻¹ (q i)) := by
    intro s
    funext i
    rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, hσ i]
  simp_rw [hfun]
  exact Equiv.sum_comp (Equiv.mulLeft σ⁻¹) (fun t : Equiv.Perm α => g (fun i => t⁻¹ (q i)))

/-- The mean over `s : Equiv.Perm α` of `g (s⁻¹ ∘ p)` does not depend on the injective tuple `p`. -/
theorem permMean_inv_eq {α ι : Type} [Fintype α] [Fintype ι]
    (p q : ι → α) (hp : Function.Injective p) (hq : Function.Injective q)
    (g : (ι → α) → ℚ) :
    permMean (fun s : Equiv.Perm α => g (fun i => s⁻¹ (p i))) =
      permMean (fun s : Equiv.Perm α => g (fun i => s⁻¹ (q i))) := by
  simp only [permMean]
  rw [perm_sum_inv_eq p q hp hq g]

/-- For every injective tuple `p : ι → α`, the mean over `s : Equiv.Perm α` of `g (s⁻¹ ∘ p)`
equals the mean of `g` over all injective tuples `ι → α`. -/
theorem permMean_inv_eq_injMean {α ι : Type} [Fintype α] [Fintype ι]
    (p : ι → α) (hp : Function.Injective p) (g : (ι → α) → ℚ) :
    permMean (fun s : Equiv.Perm α => g (fun i => s⁻¹ (p i))) = injMean g := by
  have hpMem : p ∈ injSet ι α := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
  have hInjPos : ((injSet ι α).card : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨p, hpMem⟩).ne'
  have hPermPos : (Fintype.card (Equiv.Perm α) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := Equiv.Perm α)
  have hdouble :
      ((injSet ι α).card : ℚ) * (∑ s : Equiv.Perm α, g (fun i => s⁻¹ (p i))) =
        (Fintype.card (Equiv.Perm α) : ℚ) * (∑ q ∈ injSet ι α, g q) := by
    calc
      ((injSet ι α).card : ℚ) * (∑ s : Equiv.Perm α, g (fun i => s⁻¹ (p i)))
          = ∑ _q ∈ injSet ι α, ∑ s : Equiv.Perm α, g (fun i => s⁻¹ (p i)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ q ∈ injSet ι α, ∑ s : Equiv.Perm α, g (fun i => s⁻¹ (q i)) := by
              refine Finset.sum_congr rfl fun q hq => ?_
              exact perm_sum_inv_eq p q hp (Finset.mem_filter.mp hq).2 g
      _ = ∑ s : Equiv.Perm α, ∑ q ∈ injSet ι α, g (fun i => s⁻¹ (q i)) := Finset.sum_comm
      _ = ∑ _s : Equiv.Perm α, ∑ q ∈ injSet ι α, g q := by
              refine Finset.sum_congr rfl fun s _ => ?_
              refine Finset.sum_bij (fun q _ => fun i => s⁻¹ (q i)) ?_ ?_ ?_ ?_
              · intro q hq
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  s⁻¹.injective.comp (Finset.mem_filter.mp hq).2⟩
              · intro q1 _ q2 _ heq
                funext i
                have hi := congrFun heq i
                exact s⁻¹.injective hi
              · intro r hr
                refine ⟨fun i => s (r i),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    s.injective.comp (Finset.mem_filter.mp hr).2⟩, ?_⟩
                funext i
                exact s.symm_apply_apply (r i)
              · intro _ _; rfl
      _ = (Fintype.card (Equiv.Perm α) : ℚ) * (∑ q ∈ injSet ι α, g q) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold permMean injMean
  rw [div_eq_div_iff hPermPos hInjPos]
  linarith

/-- Specialization to `Fin N → α`. -/
theorem permMean_inv_fin_eq_injMean {α : Type} [Fintype α] {N : ℕ}
    (p : Fin N → α) (hp : Function.Injective p) (g : (Fin N → α) → ℚ) :
    permMean (fun s : Equiv.Perm α => g (fun i => s⁻¹ (p i))) = injMean g :=
  permMean_inv_eq_injMean p hp g

#check @perm_exists_of_injective
#check @permMean_inv_eq
#check @permMean_inv_eq_injMean
#check @permMean_inv_fin_eq_injMean
#print axioms perm_exists_of_injective
#print axioms permMean_inv_eq
#print axioms permMean_inv_eq_injMean
#print axioms permMean_inv_fin_eq_injMean

end AspisRRIdxLaw
end
