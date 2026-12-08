import AspisRRIdxLawPerm
import AspisRRIdxLawTag

/-! Uniform nonces as an average of tagged nonces with birthday collision error:
for `g : (Fin calls × Fin 8 → State) → ℚ` with values in `[0, 1]`,
`unifNonceExpect calls g ≤ permMean (fun s => tagNonceExpect calls s g) + errIdx calls`,
and `errIdx calls ≤ calls / 2^190` for `calls ≤ 2^20`. -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace AspisRRIdxLaw

open AspisV8R19.SourceDuplexStep
attribute [local irreducible] Finset.univ Fintype.card

/-- Nonce tuples for `calls` calls with 8 attempts each. -/
abbrev NonceTuple (calls : ℕ) := Fin calls × Fin 8 → State

/-- Birthday collision error term for `N = 8 * calls`. -/
def errIdx (calls : ℕ) : ℚ :=
  ((8 * calls : ℚ) ^ 2) / (2 ^ 256 : ℚ) + 8 * (calls : ℚ) ^ 2 / (2 ^ 253 : ℚ)

theorem errIdx_nonneg (calls : ℕ) : 0 ≤ errIdx calls := by
  unfold errIdx
  positivity

/-- For `calls ≤ 2^20`, `errIdx calls ≤ calls / 2^190`. -/
theorem errIdx_le_calls_div_190 (calls : ℕ) (hcalls : calls ≤ 2 ^ 20) :
    errIdx calls ≤ (calls : ℚ) / (2 ^ 190 : ℚ) := by
  have hc0 : (0 : ℚ) ≤ (calls : ℚ) := Nat.cast_nonneg calls
  have hc20 : (calls : ℚ) ≤ (2 ^ 20 : ℚ) := by exact_mod_cast hcalls
  have h256 : (2 ^ 256 : ℚ) = 8 * (2 ^ 253 : ℚ) := by
    calc
      (2 ^ 256 : ℚ) = 2 ^ (3 + 253) := by norm_num
      _ = 2 ^ 3 * 2 ^ 253 := pow_add 2 3 253
      _ = 8 * 2 ^ 253 := by norm_num
  have h253 : (2 ^ 253 : ℚ) = 16 * (2 ^ 249 : ℚ) := by
    calc
      (2 ^ 253 : ℚ) = 2 ^ (4 + 249) := by norm_num
      _ = 2 ^ 4 * 2 ^ 249 := pow_add 2 4 249
      _ = 16 * 2 ^ 249 := by norm_num
  have h249 : (2 ^ 249 : ℚ) = (2 ^ 20 : ℚ) * (2 ^ 229 : ℚ) := by
    calc
      (2 ^ 249 : ℚ) = 2 ^ (20 + 229) := by norm_num
      _ = 2 ^ 20 * 2 ^ 229 := pow_add 2 20 229
  have hsimp : errIdx calls = (calls : ℚ) ^ 2 / (2 ^ 249 : ℚ) := by
    unfold errIdx
    rw [h256, h253]
    have hne : (2 ^ 249 : ℚ) ≠ 0 := by positivity
    field_simp [hne]
    ring
  rw [hsimp]
  calc
    (calls : ℚ) ^ 2 / (2 ^ 249 : ℚ)
        = ((calls : ℚ) * (calls : ℚ)) / (2 ^ 249 : ℚ) := by rw [sq]
    _ ≤ ((calls : ℚ) * (2 ^ 20 : ℚ)) / (2 ^ 249 : ℚ) := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc20 hc0) (by positivity)
    _ = (calls : ℚ) / (2 ^ 229 : ℚ) := by
          rw [h249]
          have h20ne : (2 ^ 20 : ℚ) ≠ 0 := by positivity
          have h229ne : (2 ^ 229 : ℚ) ≠ 0 := by positivity
          field_simp [h20ne, h229ne]
    _ ≤ (calls : ℚ) / (2 ^ 190 : ℚ) := by
          exact div_le_div_of_nonneg_left hc0 (by positivity)
            (pow_le_pow_right₀ (by norm_num) (by omega))

/-- Independent uniform expectation over `NonceTuple calls`. -/
def unifNonceExpect (calls : ℕ) (g : NonceTuple calls → ℚ) : ℚ :=
  (∑ x : NonceTuple calls, g x) / (Fintype.card (NonceTuple calls) : ℚ)

/-- Finset of tagged nonce tuples under permutation `s`. -/
def tagTupleSet (calls : ℕ) (s : Equiv.Perm State) : Finset (NonceTuple calls) :=
  Finset.univ.filter (fun x => ∀ i k, tag s (x (i, k)) = k)

/-- Finset of injective tagged nonce tuples under permutation `s`. -/
def tagInjSet (calls : ℕ) (s : Equiv.Perm State) : Finset (NonceTuple calls) :=
  (tagTupleSet calls s).filter Function.Injective

/-- Uniform expectation over `tagTupleSet calls s`. -/
def tagNonceExpect (calls : ℕ) (s : Equiv.Perm State) (g : NonceTuple calls → ℚ) : ℚ :=
  (∑ x ∈ tagTupleSet calls s, g x) / ((tagTupleSet calls s).card : ℚ)

theorem state_card_eq_pow : Fintype.card State = 2 ^ 256 := by
  rw [AspisV8R19.UniformStateFirstHit.state_card]
  calc
    256 ^ 32 = (2 ^ 8) ^ 32 := by norm_num
    _ = 2 ^ (8 * 32) := by rw [← pow_mul]
    _ = 2 ^ 256 := by norm_num

/-- Cardinality of `tagTupleSet calls s` is `(2^253)^(8 * calls)`. -/
theorem tagTupleSet_card (calls : ℕ) (s : Equiv.Perm State) :
    (tagTupleSet calls s).card = (2 ^ 253) ^ (8 * calls) := by
  have hsub : (tagTupleSet calls s).card =
      Fintype.card {x : NonceTuple calls // ∀ i k, tag s (x (i, k)) = k} := by
    rw [tagTupleSet, Fintype.card_subtype]
  let e : _root_.Equiv
      {x : NonceTuple calls // ∀ i k, tag s (x (i, k)) = k}
      (∀ p : Fin calls × Fin 8, {b : State // tag s b = p.2}) :=
    { toFun := fun ⟨x, hx⟩ p => ⟨x p, hx p.1 p.2⟩
      invFun := fun f => ⟨fun p => (f p).1, fun i k => (f (i, k)).2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [hsub, Fintype.card_congr e, Fintype.card_pi]
  have hfac : ∀ p : Fin calls × Fin 8, Fintype.card {b : State // tag s b = p.2} = 2 ^ 253 := by
    intro p
    rw [Fintype.card_subtype]
    exact tagClass_card s p.2
  simp_rw [hfac]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Nat.mul_comm]

theorem tagTupleSet_card_pos (calls : ℕ) (s : Equiv.Perm State) :
    0 < (tagTupleSet calls s).card := by
  rw [tagTupleSet_card]
  positivity

/-- Uniform collision count for a single distinct pair `u ≠ v`. -/
theorem unif_pair_coll_card (calls : ℕ) {u v : Fin calls × Fin 8} (huv : u ≠ v) :
    (Finset.univ.filter (fun x : NonceTuple calls => x u = x v)).card * Fintype.card State =
      Fintype.card (NonceTuple calls) := by
  have hsub : (Finset.univ.filter (fun x : NonceTuple calls => x u = x v)).card =
      Fintype.card {x : NonceTuple calls // x u = x v} := by
    rw [Fintype.card_subtype]
  let e : _root_.Equiv ({x : NonceTuple calls // x u = x v} × State) (NonceTuple calls) :=
    { toFun := fun (⟨x, _⟩, b) => Function.update x u b
      invFun := fun y =>
        (⟨Function.update y u (y v), by
          simp only [Function.update_self, Function.update_of_ne huv.symm]⟩, y u)
      left_inv := fun (⟨x, hx⟩, b) => by
        apply Prod.ext
        · apply Subtype.ext
          dsimp only
          rw [Function.update_of_ne huv.symm, Function.update_idem, ← hx, Function.update_eq_self]
        · dsimp only
          exact Function.update_self u b x
      right_inv := fun y => by
        dsimp only
        rw [Function.update_idem, Function.update_eq_self] }
  rw [hsub, ← Fintype.card_prod, Fintype.card_congr e]

/-- Birthday bound for non-injectivity under independent uniform nonces. -/
theorem unif_noninj_frac_le (calls : ℕ) :
    ((Finset.univ.filter (fun x : NonceTuple calls => ¬ Function.Injective x)).card : ℚ) /
      (Fintype.card (NonceTuple calls) : ℚ) ≤ ((8 * calls : ℚ) ^ 2) / (2 ^ 256 : ℚ) := by
  let S := Finset.univ.filter (fun x : NonceTuple calls => ¬ Function.Injective x)
  let I := (Finset.univ : Finset ((Fin calls × Fin 8) × (Fin calls × Fin 8)))
  let B (uv : (Fin calls × Fin 8) × (Fin calls × Fin 8)) : Finset (NonceTuple calls) :=
    if uv.1 ≠ uv.2 then Finset.univ.filter (fun x : NonceTuple calls => x uv.1 = x uv.2) else ∅
  have hsub : S ⊆ I.biUnion B := by
    intro x hx
    have hnot : ¬ Function.Injective x := (Finset.mem_filter.mp hx).2
    rw [Function.Injective] at hnot
    push_neg at hnot
    rcases hnot with ⟨u, v, heq, hne⟩
    refine Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_univ _, ?_⟩
    dsimp only [B]
    rw [if_pos hne]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
  have hcard : S.card * Fintype.card State ≤ (8 * calls) ^ 2 * Fintype.card (NonceTuple calls) := by
    calc
      S.card * Fintype.card State
          ≤ (I.biUnion B).card * Fintype.card State :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ (∑ uv ∈ I, (B uv).card) * Fintype.card State :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ uv ∈ I, (B uv).card * Fintype.card State := Finset.sum_mul _ _ _
      _ ≤ ∑ _uv ∈ I, Fintype.card (NonceTuple calls) := by
            refine Finset.sum_le_sum fun uv _ => ?_
            dsimp only [B]
            split_ifs with hne
            · exact (unif_pair_coll_card calls hne).le
            · simp only [Finset.card_empty, zero_mul]
              exact Nat.zero_le _
      _ = I.card * Fintype.card (NonceTuple calls) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = (8 * calls) ^ 2 * Fintype.card (NonceTuple calls) := by
            congr 1
            simp only [I, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
            ring
  have hcardQ : (S.card : ℚ) * (2 ^ 256 : ℚ) ≤
      ((8 * calls : ℚ) ^ 2) * (Fintype.card (NonceTuple calls) : ℚ) := by
    have h := (Nat.cast_le (α := ℚ)).mpr hcard
    rw [state_card_eq_pow] at h
    push_cast at h
    linarith
  have hNpos : (0 : ℚ) < (Fintype.card (NonceTuple calls) : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := NonceTuple calls)
  rw [div_le_div_iff₀ hNpos (by positivity)]
  exact hcardQ

/-- Tagged collision count for a single tag `k` and distinct call indices `i₁ ≠ i₂`. -/
theorem tag_pair_coll_card (calls : ℕ) (k : Fin 8) {i₁ i₂ : Fin calls} (hne : i₁ ≠ i₂) :
    ((tagTupleSet calls (Equiv.refl State)).filter
      (fun x : NonceTuple calls => x (i₁, k) = x (i₂, k))).card * 2 ^ 253 =
      (tagTupleSet calls (Equiv.refl State)).card := by
  let s1 := Equiv.refl State
  have hnePair : ((i₁, k) : Fin calls × Fin 8) ≠ (i₂, k) := fun h => hne (congrArg Prod.fst h)
  have hL : ((tagTupleSet calls s1).filter
      (fun x : NonceTuple calls => x (i₁, k) = x (i₂, k))).card =
      Fintype.card {x : NonceTuple calls // (∀ i k', tag s1 (x (i, k')) = k') ∧
        x (i₁, k) = x (i₂, k)} := by
    rw [tagTupleSet, Finset.filter_filter, Fintype.card_subtype]
  have hR : (tagTupleSet calls s1).card =
      Fintype.card {x : NonceTuple calls // ∀ i k', tag s1 (x (i, k')) = k'} := by
    rw [tagTupleSet, Fintype.card_subtype]
  have hC : 2 ^ 253 = Fintype.card {b : State // tag s1 b = k} := by
    rw [Fintype.card_subtype]
    exact (tagClass_card s1 k).symm
  let e : _root_.Equiv
      ({x : NonceTuple calls // (∀ i k', tag s1 (x (i, k')) = k') ∧ x (i₁, k) = x (i₂, k)} ×
        {b : State // tag s1 b = k})
      {x : NonceTuple calls // ∀ i k', tag s1 (x (i, k')) = k'} :=
    { toFun := fun (⟨x, hx, _⟩, ⟨b, hb⟩) =>
        ⟨Function.update x (i₁, k) b, fun i k' => by
          by_cases h : (i, k') = (i₁, k)
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            rw [Function.update_self]; exact hb
          · rw [Function.update_of_ne h]; exact hx i k'⟩
      invFun := fun ⟨y, hy⟩ =>
        (⟨Function.update y (i₁, k) (y (i₂, k)),
          ⟨fun i k' => by
            by_cases h : (i, k') = (i₁, k)
            · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
              rw [Function.update_self]; exact hy i₂ k'
            · rw [Function.update_of_ne h]; exact hy i k',
           by simp only [Function.update_self, Function.update_of_ne hnePair.symm]⟩⟩,
         ⟨y (i₁, k), hy i₁ k⟩)
      left_inv := fun (⟨x, _, hEq⟩, ⟨b, _⟩) => by
        apply Prod.ext
        · apply Subtype.ext
          dsimp only
          rw [Function.update_of_ne hnePair.symm, Function.update_idem, ← hEq,
            Function.update_eq_self]
        · apply Subtype.ext
          dsimp only
          exact Function.update_self (i₁, k) b x
      right_inv := fun ⟨y, _⟩ => by
        apply Subtype.ext
        dsimp only
        rw [Function.update_idem, Function.update_eq_self] }
  rw [hL, hC, hR, ← Fintype.card_prod, Fintype.card_congr e]

/-- Birthday bound for non-injectivity inside `tagTupleSet calls 1`. -/
theorem tag_noninj_frac_le (calls : ℕ) :
    (((tagTupleSet calls (Equiv.refl State)).filter
        (fun x : NonceTuple calls => ¬ Function.Injective x)).card : ℚ) /
      ((tagTupleSet calls (Equiv.refl State)).card : ℚ) ≤
      8 * (calls : ℚ) ^ 2 / (2 ^ 253 : ℚ) := by
  let s1 := Equiv.refl State
  let S := (tagTupleSet calls s1).filter (fun x : NonceTuple calls => ¬ Function.Injective x)
  let I := (Finset.univ : Finset (Fin 8 × (Fin calls × Fin calls)))
  let B (t : Fin 8 × (Fin calls × Fin calls)) : Finset (NonceTuple calls) :=
    if t.2.1 ≠ t.2.2 then
      (tagTupleSet calls s1).filter (fun x : NonceTuple calls => x (t.2.1, t.1) = x (t.2.2, t.1))
    else ∅
  have hsub : S ⊆ I.biUnion B := by
    intro x hx
    have hxTag : x ∈ tagTupleSet calls s1 := (Finset.mem_filter.mp hx).1
    have hxProp : ∀ i k, tag s1 (x (i, k)) = k := (Finset.mem_filter.mp hxTag).2
    have hnot : ¬ Function.Injective x := (Finset.mem_filter.mp hx).2
    rw [Function.Injective] at hnot
    push_neg at hnot
    rcases hnot with ⟨⟨i₁, k₁⟩, ⟨i₂, k₂⟩, heq, hne⟩
    have hk : k₁ = k₂ := by
      have h1 := hxProp i₁ k₁
      have h2 := hxProp i₂ k₂
      rw [heq] at h1
      exact h1.symm.trans h2
    subst hk
    have hi : i₁ ≠ i₂ := fun h => hne (by rw [h])
    refine Finset.mem_biUnion.mpr ⟨(k₁, (i₁, i₂)), Finset.mem_univ _, ?_⟩
    dsimp only [B]
    rw [if_pos hi]
    exact Finset.mem_filter.mpr ⟨hxTag, heq⟩
  have hcard : S.card * 2 ^ 253 ≤ 8 * calls ^ 2 * (tagTupleSet calls s1).card := by
    calc
      S.card * 2 ^ 253
          ≤ (I.biUnion B).card * 2 ^ 253 :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ (∑ t ∈ I, (B t).card) * 2 ^ 253 :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ t ∈ I, (B t).card * 2 ^ 253 := Finset.sum_mul _ _ _
      _ ≤ ∑ _t ∈ I, (tagTupleSet calls s1).card := by
            refine Finset.sum_le_sum fun t _ => ?_
            dsimp only [B]
            split_ifs with hne
            · exact (tag_pair_coll_card calls t.1 hne).le
            · simp only [Finset.card_empty, zero_mul]
              exact Nat.zero_le _
      _ = I.card * (tagTupleSet calls s1).card := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = 8 * calls ^ 2 * (tagTupleSet calls s1).card := by
            congr 1
            simp only [I, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
            ring
  have hcardQ : (S.card : ℚ) * (2 ^ 253 : ℚ) ≤
      (8 * (calls : ℚ) ^ 2) * ((tagTupleSet calls s1).card : ℚ) := by
    have h := (Nat.cast_le (α := ℚ)).mpr hcard
    push_cast at h
    linarith
  have hTpos : (0 : ℚ) < ((tagTupleSet calls s1).card : ℚ) := by
    exact_mod_cast tagTupleSet_card_pos calls s1
  rw [div_le_div_iff₀ hTpos (by positivity)]
  exact hcardQ

/-- Main nonce-averaging inequality: independent uniform nonces are bounded above by the
permutation average of tagged nonces plus `errIdx calls`. -/
theorem unifNonceExpect_le_permMean_tagNonceExpect (calls : ℕ)
    (g : NonceTuple calls → ℚ)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    unifNonceExpect calls g ≤
      permMean (fun s : Equiv.Perm State => tagNonceExpect calls s g) + errIdx calls := by
  let s1 := Equiv.refl State
  have hNpos : (0 : ℚ) < (Fintype.card (NonceTuple calls) : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := NonceTuple calls)
  have hTpos : (0 : ℚ) < ((tagTupleSet calls s1).card : ℚ) := by
    exact_mod_cast tagTupleSet_card_pos calls s1
  have hunif_le_one : unifNonceExpect calls g ≤ 1 := by
    unfold unifNonceExpect
    rw [div_le_one hNpos]
    calc
      ∑ x : NonceTuple calls, g x ≤ ∑ _x : NonceTuple calls, (1 : ℚ) :=
        Finset.sum_le_sum fun x _ => hg1 x
      _ = (Fintype.card (NonceTuple calls) : ℚ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hmean_nonneg : 0 ≤ permMean (fun s : Equiv.Perm State => tagNonceExpect calls s g) := by
    unfold permMean
    refine div_nonneg (Finset.sum_nonneg fun s _ => ?_) (Nat.cast_nonneg _)
    unfold tagNonceExpect
    exact div_nonneg (Finset.sum_nonneg fun x _ => hg0 x) (Nat.cast_nonneg _)
  by_cases hEmpty : (tagInjSet calls s1).card = 0
  · -- If no tagged tuple is injective, the tagged collision probability is 1 ≤ errIdx calls.
    have hsplit := Finset.card_filter_add_card_filter_not (s := tagTupleSet calls s1)
      (p := Function.Injective)
    have hEqInj : (tagTupleSet calls s1).filter Function.Injective = tagInjSet calls s1 := by
      ext x
      simp only [tagInjSet, Finset.mem_filter]
    have hnotEq : ((tagTupleSet calls s1).filter (fun x => ¬ Function.Injective x)).card =
        (tagTupleSet calls s1).card := by
      rw [hEqInj, hEmpty, zero_add] at hsplit
      exact hsplit
    have h1le : (1 : ℚ) ≤ 8 * (calls : ℚ) ^ 2 / (2 ^ 253 : ℚ) := by
      have h := tag_noninj_frac_le calls
      rw [hnotEq, div_self hTpos.ne'] at h
      exact h
    have herr : (1 : ℚ) ≤ errIdx calls := by
      unfold errIdx
      have : (0 : ℚ) ≤ ((8 * calls : ℚ) ^ 2) / (2 ^ 256 : ℚ) := by positivity
      linarith
    linarith
  · -- Nonempty `tagInjSet calls s1` implies nonempty `injSet`.
    have hInjEq : injSet (Fin calls × Fin 8) State =
        Finset.univ.filter (fun x : NonceTuple calls => Function.Injective x) := by
      ext x
      simp only [injSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hTagInjPos : 0 < (tagInjSet calls s1).card := Nat.pos_of_ne_zero hEmpty
    obtain ⟨p0, hp0⟩ := Finset.card_pos.mp hTagInjPos
    have hp0Inj : Function.Injective p0 := (Finset.mem_filter.mp hp0).2
    have hp0Mem : p0 ∈ injSet (Fin calls × Fin 8) State := by
      rw [hInjEq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p0, hp0Inj⟩
    have hInjPos : (0 : ℚ) < ((injSet (Fin calls × Fin 8) State).card : ℚ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨p0, hp0Mem⟩
    -- Step 1: `unifNonceExpect calls g ≤ injMean g + (8*calls)^2 / 2^256`.
    have hStep1 : unifNonceExpect calls g ≤
        injMean g + ((8 * calls : ℚ) ^ 2) / (2 ^ 256 : ℚ) := by
      have hsumSplit :
          (∑ x : NonceTuple calls, g x) =
            (∑ x ∈ injSet (Fin calls × Fin 8) State, g x) +
            (∑ x ∈ Finset.univ.filter (fun x : NonceTuple calls => ¬ Function.Injective x), g x) := by
        rw [hInjEq]
        exact (Finset.sum_filter_add_sum_filter_not Finset.univ Function.Injective g).symm
      have hpart1 :
          (∑ x ∈ injSet (Fin calls × Fin 8) State, g x) / (Fintype.card (NonceTuple calls) : ℚ) ≤
            injMean g := by
        unfold injMean
        refine div_le_div_of_nonneg_left (Finset.sum_nonneg fun x _ => hg0 x) hInjPos ?_
        rw [hInjEq]
        exact_mod_cast Finset.card_le_univ _
      have hpart2 :
          (∑ x ∈ Finset.univ.filter (fun x : NonceTuple calls => ¬ Function.Injective x), g x) /
            (Fintype.card (NonceTuple calls) : ℚ) ≤ ((8 * calls : ℚ) ^ 2) / (2 ^ 256 : ℚ) := by
        calc
          (∑ x ∈ Finset.univ.filter (fun x : NonceTuple calls => ¬ Function.Injective x), g x) /
              (Fintype.card (NonceTuple calls) : ℚ)
              ≤ (∑ _x ∈ Finset.univ.filter (fun x : NonceTuple calls => ¬ Function.Injective x),
                  (1 : ℚ)) / (Fintype.card (NonceTuple calls) : ℚ) :=
                div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hg1 x) hNpos.le
          _ = ((Finset.univ.filter (fun x : NonceTuple calls => ¬ Function.Injective x)).card : ℚ) /
                (Fintype.card (NonceTuple calls) : ℚ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ ((8 * calls : ℚ) ^ 2) / (2 ^ 256 : ℚ) := unif_noninj_frac_le calls
      unfold unifNonceExpect
      rw [hsumSplit, add_div]
      linarith
    -- Step 2: lower bound `permMean (tagNonceExpect calls · g)` by `(|tagInjSet 1| / |tagTupleSet 1|) * injMean g`.
    have hStep2 :
        (((tagInjSet calls s1).card : ℚ) / ((tagTupleSet calls s1).card : ℚ)) * injMean g ≤
          permMean (fun s : Equiv.Perm State => tagNonceExpect calls s g) := by
      have hpt : ∀ s : Equiv.Perm State,
          (∑ p ∈ tagInjSet calls s1, g (fun u => s⁻¹ (p u))) / ((tagTupleSet calls s1).card : ℚ) ≤
            tagNonceExpect calls s g := by
        intro s
        have hcardEq : (tagTupleSet calls s).card = (tagTupleSet calls s1).card := by
          rw [tagTupleSet_card calls s, tagTupleSet_card calls s1]
        unfold tagNonceExpect
        rw [hcardEq]
        refine div_le_div_of_nonneg_right ?_ hTpos.le
        have hbij :
            (∑ p ∈ tagInjSet calls s1, g (fun u => s⁻¹ (p u))) =
              ∑ x ∈ tagInjSet calls s, g x := by
          refine Finset.sum_bij (fun p _ => fun u => s⁻¹ (p u)) ?_ ?_ ?_ ?_
          · intro p hp
            have hpTag : ∀ i k, baseTag (p (i, k)) = k :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            have hpInj : Function.Injective p := (Finset.mem_filter.mp hp).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              s⁻¹.injective.comp hpInj⟩
            intro i k
            change baseTag (s (s.symm (p (i, k)))) = k
            rw [s.apply_symm_apply]
            exact hpTag i k
          · intro p1 _ p2 _ heq
            funext u
            exact s⁻¹.injective (congrFun heq u)
          · intro x hx
            have hxTag : ∀ i k, tag s (x (i, k)) = k :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
            have hxInj : Function.Injective x := (Finset.mem_filter.mp hx).2
            refine ⟨fun u => s (x u),
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i k => hxTag i k⟩,
                s.injective.comp hxInj⟩, ?_⟩
            funext u
            exact s.symm_apply_apply (x u)
          · intro _ _; rfl
        rw [hbij]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ => hg0 x)
      have hPermPos : (0 : ℚ) < (Fintype.card (Equiv.Perm State) : ℚ) := by
        exact_mod_cast Fintype.card_pos (α := Equiv.Perm State)
      calc
        (((tagInjSet calls s1).card : ℚ) / ((tagTupleSet calls s1).card : ℚ)) * injMean g
            = (∑ _p ∈ tagInjSet calls s1, injMean g) / ((tagTupleSet calls s1).card : ℚ) := by
                rw [Finset.sum_const, nsmul_eq_mul, div_mul_eq_mul_div]
        _ = (∑ p ∈ tagInjSet calls s1, permMean (fun s : Equiv.Perm State => g (fun u => s⁻¹ (p u)))) /
              ((tagTupleSet calls s1).card : ℚ) := by
                congr 1
                refine Finset.sum_congr rfl fun p hp => ?_
                exact (permMean_inv_eq_injMean p (Finset.mem_filter.mp hp).2 g).symm
        _ = permMean (fun s : Equiv.Perm State =>
              (∑ p ∈ tagInjSet calls s1, g (fun u => s⁻¹ (p u))) / ((tagTupleSet calls s1).card : ℚ)) := by
                unfold permMean
                rw [← Finset.sum_div, Finset.sum_comm]
                simp_rw [Finset.sum_div]
                exact Finset.sum_congr rfl fun s _ =>
                  Finset.sum_congr rfl fun p _ => div_right_comm _ _ _
        _ ≤ permMean (fun s : Equiv.Perm State => tagNonceExpect calls s g) := by
                unfold permMean
                exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => hpt s)
                  (Nat.cast_nonneg _)
    -- Step 3: `injMean g - (|tagInjSet 1| / |tagTupleSet 1|) * injMean g ≤ 8 * calls^2 / 2^253`.
    have hInjLe1 : injMean g ≤ 1 := by
      unfold injMean
      rw [div_le_one hInjPos]
      calc
        ∑ p ∈ injSet (Fin calls × Fin 8) State, g p
            ≤ ∑ _p ∈ injSet (Fin calls × Fin 8) State, (1 : ℚ) :=
              Finset.sum_le_sum fun p _ => hg1 p
        _ = ((injSet (Fin calls × Fin 8) State).card : ℚ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hStep3 :
        injMean g - (((tagInjSet calls s1).card : ℚ) / ((tagTupleSet calls s1).card : ℚ)) * injMean g ≤
          8 * (calls : ℚ) ^ 2 / (2 ^ 253 : ℚ) := by
      have hsplit := Finset.card_filter_add_card_filter_not (s := tagTupleSet calls s1)
        (p := Function.Injective)
      have hEqInj : (tagTupleSet calls s1).filter Function.Injective = tagInjSet calls s1 := by
        ext x
        simp only [tagInjSet, Finset.mem_filter]
      rw [hEqInj] at hsplit
      have hsplitQ : ((tagInjSet calls s1).card : ℚ) +
          (((tagTupleSet calls s1).filter (fun x => ¬ Function.Injective x)).card : ℚ) =
          ((tagTupleSet calls s1).card : ℚ) := by
        exact_mod_cast hsplit
      have hcompl :
          1 - ((tagInjSet calls s1).card : ℚ) / ((tagTupleSet calls s1).card : ℚ) =
            (((tagTupleSet calls s1).filter (fun x => ¬ Function.Injective x)).card : ℚ) /
              ((tagTupleSet calls s1).card : ℚ) := by
        rw [one_sub_div hTpos.ne']
        congr 1
        linarith
      have hcomplNonneg :
          0 ≤ 1 - ((tagInjSet calls s1).card : ℚ) / ((tagTupleSet calls s1).card : ℚ) := by
        rw [hcompl]
        positivity
      calc
        injMean g - (((tagInjSet calls s1).card : ℚ) / ((tagTupleSet calls s1).card : ℚ)) * injMean g
            = (1 - ((tagInjSet calls s1).card : ℚ) / ((tagTupleSet calls s1).card : ℚ)) * injMean g := by
                ring
        _ ≤ (1 - ((tagInjSet calls s1).card : ℚ) / ((tagTupleSet calls s1).card : ℚ)) * 1 :=
              mul_le_mul_of_nonneg_left hInjLe1 hcomplNonneg
        _ = (((tagTupleSet calls s1).filter (fun x => ¬ Function.Injective x)).card : ℚ) /
              ((tagTupleSet calls s1).card : ℚ) := by
                rw [mul_one, hcompl]
        _ ≤ 8 * (calls : ℚ) ^ 2 / (2 ^ 253 : ℚ) := tag_noninj_frac_le calls
    unfold errIdx
    linarith

#check @errIdx_le_calls_div_190
#check @tagTupleSet_card
#check @unifNonceExpect_le_permMean_tagNonceExpect
#print axioms errIdx_le_calls_div_190
#print axioms tagTupleSet_card
#print axioms unifNonceExpect_le_permMean_tagNonceExpect

end AspisRRIdxLaw
end
