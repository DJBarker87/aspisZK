import F2AverageRaw
import F2AverageBudget

/-! One fresh batch after the first sufficiently long retry prefix.
Only a single coordinate in each of two injective tapes must reject. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical Finset HonestCall ManySpend.FiniteLaw AspisRR.Round124
open F2Morning (uniformLaw_mass_card)
open WitnessHardnessN1 (Key p8)
open AspisV8R15.ExactTowerBase (M31Exact)
open AspisV8R19.OracleResampling (mean)
open PTOP.T1AssemblyPivot (indicator)
attribute [local irreducible] Finset.univ
private theorem filtered {A : Type} {p : A → Prop} {s : Finset A} {a : A}
    (h : a ∈ @Finset.filter A p (fun _ => Classical.propDecidable _) s) :
    a ∈ s ∧ p a := Finset.mem_filter.mp h

theorem batch_repeat (f : Key → Key) (n : Nat)
    (hr : 15/16 ≤ (uniformLaw Key).mass (rejects f))
    (hn : n = 2^110) :
    19/50 ≤ (uniformLaw (Fin n → Key)).mass (repeated f) := by
  by_contra! low
  let T := Fin n → Key
  let L := uniformLaw T
  let G := fun p : Pair n => univ.filter fun x : T =>
    ¬ repeated f x ∧ rejects f (x p.val.1)
  let D := univ.filter fun x : T => repeated f x
  let U := fun p : Pair n => univ.filter (uniquePair f p)
  have ht : 0 < (Fintype.card T : ℚ) := by positivity
  have hg (p : Pair n) : (15/16-19/50 : ℚ) * Fintype.card T ≤ (G p).card := by
    have coord : L.mass (fun x => rejects f (x p.val.1)) = (uniformLaw Key).mass (rejects f) := by
      rw [mass_expectation, mass_expectation, expectation_uniform, expectation_uniform]
      exact coordinate p.val.1 (fun a => indicator (rejects f a))
    have hx := AspisRR.RealDelivered.mass_mono_support L (fun x => rejects f (x p.val.1))
      (fun x => repeated f x ∨ (¬ repeated f x ∧ rejects f (x p.val.1)))
      (fun x _ h => or_iff_not_imp_left.mpr (fun ne => ⟨ne,h⟩))
    have ho := hx.trans (AspisRR.RealComposition.mass_or_le L _ _)
    rw [coord] at ho
    have bound : 15/16 - 19/50 ≤ L.mass (fun x => ¬ repeated f x ∧ rejects f (x p.val.1)) := by
      change L.mass (repeated f) < 19/50 at low
      linarith only [ho,hr,low]
    rw [uniformLaw_mass_card] at bound
    convert (le_div_iff₀ ht).mp bound using 1
    unfold G
    congr
  let b := fun (x : Key) (i : Fin 7) => f x i.castSucc
  have one (p : Pair n) : (G p).card ^ 2 ≤ Fintype.card (Fin 7 → M31Exact) *
      ((U p).card * Fintype.card T) := by
    apply (F2Morning.restricted_pair_count (G p) (fun x => b (x p.val.1))).trans
    apply Nat.mul_le_mul_left
    rw [← card_univ (α := T), ← card_product]
    apply card_le_card_of_injOn (exchange p) _ (exchange_inj p).injOn
    rintro ⟨x,y⟩ hz
    obtain ⟨hm,he⟩ := filtered hz
    obtain ⟨h,hx⟩ := (mem_filter.mp (mem_product.mp hm).1).2
    have hy := (mem_filter.mp (mem_product.mp hm).2).2.2
    have eq : f (x p.val.1) = f (y p.val.1) := by
      funext k
      refine Fin.lastCases ?_ (fun a => congrFun he a) k
      exact Eq.trans (show f (x p.val.1) 7 = 0 from hx) (show f (y p.val.1) 7 = 0 from hy).symm
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, exchange_unique f p x y ?_ eq⟩,mem_univ _⟩
    intro i j hij
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact h ⟨i,j,lt,hij⟩
    · exact h ⟨j,i,gt,hij.symm⟩
  have dis : (↑(univ : Finset (Pair n)) : Set (Pair n)).PairwiseDisjoint U := by
    intro p _ q _ ne
    apply disjoint_left.mpr
    intro x hp hq
    exact ne (((mem_filter.mp hq).2 p).mp (((mem_filter.mp hp).2 p).mpr rfl))
  have sub : univ.biUnion U ⊆ D := by
    intro x hx
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp hx
    exact mem_filter.mpr ⟨mem_univ _,p.val.1,p.val.2,p.property,
      ((mem_filter.mp hp).2 p).mpr rfl⟩
  have hm : (Fintype.card (Fin 7 → M31Exact) : ℚ) = 2147483647^7 := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    norm_num [AspisV8R15.ExactTowerBase.P]
  have hh (p : Pair n) : ((15/16-19/50 : ℚ) * Fintype.card T)^2 ≤
      2147483647^7 * ((U p).card * (Fintype.card T : ℚ)) := by
    apply (pow_le_pow_left₀ (mul_nonneg (by norm_num) ht.le) (hg p) 2).trans
    rw [← hm]
    exact_mod_cast one p
  have h := sum_le_sum (s := univ) (fun p _ => hh p)
  rw [sum_const, card_univ, pair_count, nsmul_eq_mul, ← mul_sum, ← sum_mul,
      ← Nat.cast_sum, ← card_biUnion dis] at h
  rw [uniformLaw_mass_card] at low
  have hd : ((univ.biUnion U).card : ℚ) < 19/50 * Fintype.card T :=
    lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card sub)) ((div_lt_iff₀ ht).mp low)
  have hk : (n.choose 2 : ℚ) * (15/16 - 19/50)^2 ≥ 2147483647^7 * (19/50) := by
    rw [hn,Nat.choose_two_right]
    norm_num
  have e := mul_le_mul_of_nonneg_right hk (sq_nonneg (Fintype.card T : ℚ))
  have lt := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hd ht)
    (by norm_num : (0:ℚ) < 2147483647^7)
  linarith only [e,h,lt]

#print axioms batch_repeat
end AspisE2E.F2Average
