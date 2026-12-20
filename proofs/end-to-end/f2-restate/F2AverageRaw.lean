import F2AverageRepeat

/-! Direct comparison on an unconditioned uniform salt vector. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical Finset HonestCall ManySpend.FiniteLaw
open AspisE2E.WitnessHardnessN1 (Key p8)
open AspisV8R15.ExactTowerBase (M31Exact)
open F2Morning (uniformLaw_mass_card)
attribute [local irreducible] Finset.univ

def rejects (c : Key → Key) (s : Key) := c s 7 = 0
abbrev R (c : Key → Key) := {s : Key // rejects c s}
def allReject (c : Key → Key) {n : Nat} (t : Fin n → Key) := ∀ i, rejects c (t i)
def hit (c : Key → Key) {n : Nat} (t : Fin n → Key) :=
  allReject c t ∧ distinctCollision c t

theorem raw_count (c : Key → Key) (n : Nat) :
    (univ.filter (allReject (n := n) c)).card = Fintype.card (Fin n → R c) := by
  let e : Equiv {t : Fin n → Key // allReject c t} (Fin n → R c) :=
    ⟨fun t i => ⟨t.val i,t.property i⟩,fun t => ⟨fun i => (t i).val,fun i => (t i).property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [← Fintype.card_congr e, Fintype.card_subtype]

def bucket (c : Key → Key) (s : R c) (j : Fin 7) : M31Exact := c s.val j.castSucc

theorem hit_count (c : Key → Key) (n : Nat) :
    (univ.filter (distinctCollision (n := n) (bucket c))).card ≤
      (univ.filter (hit (n := n) c)).card := by
  let g := fun (t : Fin n → R c) i => (t i).val
  have inj : Function.Injective g := by
    intro x y h
    exact funext (fun i => Subtype.ext (congrFun h i))
  apply card_le_card_of_injOn g _ inj.injOn
  intro t ht
  obtain ⟨i,j,lt,ne,e⟩ := (mem_filter.mp ht).2
  refine mem_filter.mpr ⟨mem_univ _,fun k => (t k).property,i,j,lt,
    fun h => ne (Subtype.ext h),?_⟩
  funext k
  refine Fin.lastCases ?_ (fun a => congrFun e a) k
  exact Eq.trans (show c (g t i) 7 = 0 from (t i).property)
    (show c (g t j) 7 = 0 from (t j).property).symm

theorem raw_tail (c : Key → Key) (n : Nat) (r q : ℚ) (hr : r ≤ 1)
    (hk : 0 < n.choose 2)
    (h : (2147483647 : ℚ)^7 * r ≤ (n.choose 2 : ℚ) * (1-r)^2)
    (hq : q ≤ r - 2 * (n.choose 2 : ℚ) / p8) (hq0 : 0 ≤ q) :
    let L := uniformLaw (Fin n → Key)
    q * L.mass (allReject c) ≤ L.mass (hit c) + q * (1/2 : ℚ)^n := by
  intro L
  have he : L.mass (allReject c) =
      (Fintype.card (Fin n → R c) : ℚ) / Fintype.card (Fin n → Key) := by
    rw [uniformLaw_mass_card,raw_count]
  rw [he]
  by_cases small : (Fintype.card (R c) : ℚ) ≤ p8/2
  · apply le_add_of_nonneg_of_le (AspisRR.RealHidden.mass_nonneg _ _)
    apply mul_le_mul_of_nonneg_left _ hq0
    rw [Fintype.card_fun, Fintype.card_fun, Nat.cast_pow, Nat.cast_pow, Fintype.card_fin,
      F2WitnessIdeal.card_key_q, ← div_pow]
    exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) WitnessHardnessN1.p8_pos.le)
      ((div_le_iff₀ WitnessHardnessN1.p8_pos).mpr (by linarith)) _
  apply le_add_of_le_of_nonneg _ (by positivity)
  have hp := WitnessHardnessN1.p8_pos
  have ht : 0 < (Fintype.card (R c) : ℚ) := by linarith
  let : Nonempty (R c) := Fintype.card_pos_iff.mp (by exact_mod_cast ht)
  have hb : (Fintype.card (Fin 7 → M31Exact) : ℚ) = 2147483647^7 := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    norm_num [AspisV8R15.ExactTowerBase.P]
  have hd := distinct_mass (bucket c) n r hr hk (by rw [hb]; exact h)
  have hs : (n.choose 2 : ℚ) / Fintype.card (R c) ≤ 2 * (n.choose 2 : ℚ) / p8 := by
    rw [div_le_div_iff₀ ht hp]
    nlinarith [Nat.cast_nonneg (α := ℚ) (n.choose 2)]
  have hu := (hq.trans (sub_le_sub_left hs r)).trans hd
  rw [uniformLaw_mass_card] at hu
  rw [uniformLaw_mass_card, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact ((le_div_iff₀ (by positivity)).mp hu).trans (Nat.cast_le.mpr (hit_count c n))

#print axioms raw_count
#print axioms hit_count
#print axioms raw_tail
end AspisE2E.F2Average
