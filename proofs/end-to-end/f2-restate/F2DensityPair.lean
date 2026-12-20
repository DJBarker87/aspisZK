import F2DensityCounting

/-! A sentinel rejection forces a commitment into the seven-limb range.
Two uniform probes suffice to turn rejection density into collision mass. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning
open Classical Finset HonestCall ManySpend.FiniteLaw
open AspisE2E.WitnessHardnessN1
open AspisV8R15.ExactTowerBase (M31Exact)
open AspisE2E.MerkleForest

attribute [local irreducible] Finset.univ

def saltPairCollision (c : Key → Key) (p : Key × Key) : Prop :=
  p.1 ≠ p.2 ∧ c p.1 = c p.2

theorem sentinel_pair_count (c : Key → Key) :
    (univ.filter fun s => c s 7 = 0).card ^ 2 ≤
      (2^31 - 1)^7 * ((univ.filter (saltPairCollision c)).card + Fintype.card Key) := by
  let s := univ.filter fun t => c t 7 = 0
  let f : Key → Fin 7 → M31Exact := fun t i => c t i.castSucc
  have hc : Fintype.card (Fin 7 → M31Exact) = (2^31 - 1)^7 := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    norm_num [AspisV8R15.ExactTowerBase.P]
  have h := restricted_pair_count s f
  rw [hc] at h
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  let d := univ.image (fun t : Key => (t,t))
  have hsub : ((s ×ˢ s).filter fun p => f p.1 = f p.2) ⊆
      (univ.filter (saltPairCollision c)) ∪ d := by
    rintro ⟨a,b⟩ hp
    obtain ⟨hab, he⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    by_cases e : a = b
    · subst b
      exact mem_union_right _ (mem_image.mpr ⟨a,mem_univ _,rfl⟩)
    refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, e, ?_⟩)
    change c a = c b
    funext i
    refine Fin.lastCases ?_ (fun j => congrFun he j) i
    exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  convert (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans (le_of_eq card_univ)) _)) using 1
  congr 2

private theorem scale_count (a b : ℚ)
    (h : a ^ 2 ≤ 2147483647^7 * (b + 2147483647^8)) :
    2147483647 * (a / 2147483647^8) ^ 2 ≤
      2147483647^8 * (b / (2147483647^8 * 2147483647^8)) + 1 := by
  field_simp
  linarith only [h]

theorem sentinel_pair_mass (c : Key → Key) :
    (2147483647 : ℚ) * ((uniformLaw Key).mass (fun s => c s 7 = 0)) ^ 2 ≤
      p8 * (uniformLaw (Key × Key)).mass (saltPairCollision c) + 1 := by
  rw [uniformLaw_mass_card, uniformLaw_mass_card, Fintype.card_prod,
      AspisE2E.F2WitnessIdeal.card_key]
  have h := sentinel_pair_count c
  rw [AspisE2E.F2WitnessIdeal.card_key] at h
  unfold p8 poseidon2DigestCard at *
  norm_num at *
  have hq := Nat.cast_le (α := ℚ) |>.mpr h
  push_cast at hq
  generalize ha : ((univ.filter fun s => c s 7 = 0).card : ℚ) = a at hq
  generalize hb : ((univ.filter (saltPairCollision c)).card : ℚ) = b at hq
  have hs := scale_count a b (by norm_num; exact hq)
  norm_num at hs
  rw [← ha] at hs
  convert hs using 1
  congr

#print axioms sentinel_pair_count
#print axioms sentinel_pair_mass
end AspisE2E.F2Morning
