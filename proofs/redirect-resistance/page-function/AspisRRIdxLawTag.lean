import SatWallet
import AspisPublicCampaignLaw

/-! Tagged nonce classes of size `2^253` for any permutation `s : Equiv.Perm State`,
tagged wallet coordinate law `nuTag s nu` and product law `muTag s nu`,
`KeysProduct55` preservation, and support tagging. -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace AspisRRIdxLaw

open AspisV8R19.SourceDuplexStep
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate62 PTOP.Satisfier

/-- Top three bits of the first byte of a 32-byte state (`Fin 32 → Fin 256`). -/
def baseTag (b : State) : Fin 8 :=
  ⟨(b 0).val / 32, by have := (b 0).isLt; omega⟩

/-- Permuted 3-bit tag of a state under `s : Equiv.Perm State`. -/
def tag (s : Equiv.Perm State) (b : State) : Fin 8 :=
  baseTag (s b)

/-- The class of states with tag `k` under permutation `s`. -/
def tagClass (s : Equiv.Perm State) (k : Fin 8) : Finset State :=
  Finset.univ.filter (fun b => tag s b = k)

/-- Explicit bijection between `{b : State // baseTag b = k}` and `Fin 32 × (Fin 31 → Fin 256)`. -/
def baseTagClassEquiv (k : Fin 8) :
    _root_.Equiv {b : State // baseTag b = k} (Fin 32 × (Fin 31 → Fin 256)) where
  toFun := fun ⟨b, _⟩ => (⟨(b 0).val % 32, by omega⟩, fun i : Fin 31 => b i.succ)
  invFun := fun (r, rest) =>
    ⟨Fin.cons ⟨k.val * 32 + r.val, by have := k.isLt; have := r.isLt; omega⟩ rest, by
      apply Fin.ext
      simp only [baseTag, Fin.cons_zero]
      have := r.isLt
      omega⟩
  left_inv := fun ⟨b, hb⟩ => by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · apply Fin.ext
      simp only [Fin.cons_zero]
      have hdiv : (b 0).val / 32 = k.val := congrArg Fin.val hb
      omega
    · simp only [Fin.cons_succ]
  right_inv := fun (r, rest) => by
    apply Prod.ext
    · apply Fin.ext
      simp only [Fin.cons_zero]
      have := r.isLt
      omega
    · funext i
      simp only [Fin.cons_succ]

theorem baseTag_class_card (k : Fin 8) :
    (tagClass (Equiv.refl State) k).card = 2 ^ 253 := by
  have hsub : (tagClass (Equiv.refl State) k).card =
      Fintype.card {b : State // baseTag b = k} := by
    rw [tagClass, Fintype.card_subtype]
    rfl
  rw [hsub, Fintype.card_congr (baseTagClassEquiv k), Fintype.card_prod,
    Fintype.card_fin, Fintype.card_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    32 * 256 ^ 31 = 2 ^ 5 * (2 ^ 8) ^ 31 := by norm_num
    _ = 2 ^ 5 * 2 ^ (8 * 31) := by rw [← pow_mul]
    _ = 2 ^ (5 + 8 * 31) := by rw [← pow_add]
    _ = 2 ^ 253 := by norm_num

/-- Every tag class `tagClass s k` has cardinality exactly `2^253`. -/
theorem tagClass_card (s : Equiv.Perm State) (k : Fin 8) :
    (tagClass s k).card = 2 ^ 253 := by
  have h1 : (tagClass s k).card = Fintype.card {b : State // tag s b = k} := by
    rw [tagClass, Fintype.card_subtype]
  have h2 : (tagClass (Equiv.refl State) k).card = Fintype.card {b : State // baseTag b = k} := by
    rw [tagClass, Fintype.card_subtype]
    rfl
  let e : _root_.Equiv {b : State // tag s b = k} {b : State // baseTag b = k} :=
    { toFun := fun ⟨b, hb⟩ => ⟨s b, hb⟩
      invFun := fun ⟨y, hy⟩ => ⟨s.symm y, by change baseTag (s (s.symm y)) = k; rw [s.apply_symm_apply, hy]⟩
      left_inv := fun ⟨b, _⟩ => Subtype.ext (s.symm_apply_apply b)
      right_inv := fun ⟨y, _⟩ => Subtype.ext (s.apply_symm_apply y) }
  rw [h1, Fintype.card_congr e, ← h2, baseTag_class_card k]

/-- Coordinate law with attempt-`k` nonce drawn uniformly from `tagClass s k` and all
non-nonce coordinates unchanged from `nu`. -/
def nuTag (s : Equiv.Perm State) (nu : CoinCoord50 → State → ℚ)
    (cn : CoinCoord50) (b : State) : ℚ :=
  if nonceKey63 cn then
    if tag s b = cn.1 then 1 / (2 ^ 253 : ℚ) else 0
  else
    nu cn b

/-- Product wallet law induced by `nuTag s nu`. -/
def muTag (s : Equiv.Perm State) (nu : CoinCoord50 → State → ℚ) (pc : PC50) : ℚ :=
  ∏ cn : CoinCoord50, nuTag s nu cn (pc cn)

/-- Characterization of `nonceKey63` coordinates as `(k, .nonce)` for `k : Fin 8`. -/
theorem nonceKey63_filter_eq_image :
    (Finset.univ : Finset CoinCoord50).filter nonceKey63 =
      (Finset.univ : Finset (Fin 8)).image (fun k => ((k, .nonce) : CoinCoord50)) := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro cn hcn
    rcases Finset.mem_image.mp hcn with ⟨k, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  · rw [nonceKey_card63, Finset.card_image_of_injective]
    · simp
    · intro k1 k2 h
      exact congrArg Prod.fst h

theorem nonceKey63_iff (cn : CoinCoord50) :
    nonceKey63 cn ↔ cn = (cn.1, .nonce) := by
  constructor
  · intro h
    have hmem : cn ∈ (Finset.univ : Finset CoinCoord50).filter nonceKey63 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [nonceKey63_filter_eq_image] at hmem
    rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩
    rfl
  · intro h
    rw [h]
    rfl

/-- Every tagged law `(muTag s nu, nuTag s nu)` satisfies `KeysProduct55` with 190-bit
nonce min-entropy whenever `(mu, nu)` does. -/
theorem keysTag (s : Equiv.Perm State)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu) :
    KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 (muTag s nu) 190 (nuTag s nu) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro cn b
    by_cases h : nonceKey63 cn
    · simp only [nuTag, if_pos h]
      split_ifs <;> positivity
    · simp only [nuTag, if_neg h]
      exact keys.nonneg cn b
  · intro cn
    by_cases h : nonceKey63 cn
    · simp only [nuTag, if_pos h]
      rw [← Finset.sum_filter]
      change ∑ _b ∈ tagClass s cn.1, (1 / (2 ^ 253 : ℚ)) = 1
      rw [Finset.sum_const, tagClass_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact mul_one_div_cancel (by positivity)
    · simp only [nuTag, if_neg h]
      exact keys.total cn
  · intro pc
    rfl
  · intro cn h b
    simp only [nuTag, if_neg h]
    exact keys.coinUniform cn h b
  · intro cn h b
    simp only [nuTag, if_pos h]
    split_ifs
    · exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    · positivity

/-- Specialization of `keysTag` to the uniform wallet law `(walletMu, walletNu)`. -/
theorem wallet_keysTag (s : Equiv.Perm State) :
    KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63
      (muTag s walletNu) 190 (nuTag s walletNu) :=
  keysTag s wallet_product

/-- Every coin vector in the support of `muTag s nu` has attempt-`k` nonce tagged by `k`. -/
theorem muTag_support_tagged (s : Equiv.Perm State) (nu : CoinCoord50 → State → ℚ)
    (pc : PC50) (hpos : muTag s nu pc ≠ 0) (k : Fin 8) :
    tag s (pc (k, .nonce)) = k := by
  by_contra hne
  apply hpos
  unfold muTag
  refine Finset.prod_eq_zero (Finset.mem_univ ((k, .nonce) : CoinCoord50)) ?_
  have hnk : nonceKey63 (k, .nonce) := rfl
  simp only [nuTag, hnk, hne, ite_true, ite_false]

/-- Every coin vector in the support of `walletLaw (muTag s nu) (nuTag s nu)` is tagged. -/
theorem walletLawTag_support_tagged (s : Equiv.Perm State)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (pc : PC50) (w : ℚ)
    (hmem : (pc, w) ∈ (ManySpend.PublicCampaign.walletLaw (muTag s nu) (nuTag s nu)
      (keysTag s keys)).weights)
    (hw : w ≠ 0) (k : Fin 8) :
    tag s (pc (k, .nonce)) = k := by
  simp only [ManySpend.PublicCampaign.walletLaw, ManySpend.FiniteLaw.ofWeights,
    List.mem_map] at hmem
  rcases hmem with ⟨pc', _, heq⟩
  cases heq
  exact muTag_support_tagged s nu pc hw k

#check @tagClass_card
#check @keysTag
#check @wallet_keysTag
#check @muTag_support_tagged
#check @walletLawTag_support_tagged
#print axioms tagClass_card
#print axioms keysTag
#print axioms wallet_keysTag
#print axioms muTag_support_tagged
#print axioms walletLawTag_support_tagged

end AspisRRIdxLaw
end
