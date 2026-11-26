import AspisPrivacyCertificate63_68n

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Decode the unique block of every non-binding semantic site. -/
def blockOfSite68 : Site33 → Block33
  | .statement => .statement | .precommit => .precommit | .maskSeed => .maskSeed
  | .maskBlock _ => .maskStream | .sourceSeed => .sourceBinding | .poolBinding => .sourceBinding
  | .dSeed => .dSeed | .dBlock _ => .dStream
  | .salt tree _ => if tree = 0 then .c1Salts else if tree = 1 then .c2Salts else .opening
  | .leaf tree _ | .internal tree _ => if tree = 2 then .opening else .prefixTranscript
  | .semanticStart => .prefixTranscript
  | .semantic row _ => if row < 15 then .prefixTranscript else .arithmetic
  | .openingStart | .opening _ _ | .queryAbsorb | .queryPair _ _ => .opening

theorem prefix_row_bound68 (i : Nat)
    (lower_added : 4*2^18+5 ≤ i) (upper_added : i < 4*2^18+44) :
    2 + (i-(4*2^18+5))/3 < 15 := by omega

/-- Pure decoding core; no native execution premise is asserted. -/
theorem blockOfSite_correct68 (b : Block33) (i : Nat)
    (valid_added : ValidOrdinal68 b i) (nonbinding_added : site33 b i ≠ .poolBinding) :
    blockOfSite68 (site33 b i) = b := by
  cases b <;>
    simp only [ValidOrdinal68] at valid_added <;>
    simp only [site33,saltSite33,prefixSite33,treeSite33,openingSite33] at nonbinding_added ⊢ <;>
    (repeat' split_ifs at nonbinding_added) <;>
    simp_all [blockOfSite68] <;> (repeat' split_ifs) <;> simp_all <;> omega

/-- Same-block inversion consumes the separately compiled pure cores. -/
theorem within_block_site68 (b : Block33) (i j : Nat)
    (valid_left_added : ValidOrdinal68 b i) (valid_right_added : ValidOrdinal68 b j)
    (site_equal_added : site33 b i = site33 b j) : i = j ∨ site33 b i = .poolBinding := by
  cases b with
  | statement | precommit | maskSeed | dSeed =>
    exact Or.inl (valid_left_added.trans valid_right_added.symm)
  | maskStream => exact Or.inl (Site33.maskBlock.inj site_equal_added)
  | dStream => exact Or.inl (Site33.dBlock.inj site_equal_added)
  | sourceBinding =>
    simp only [ValidOrdinal68] at valid_left_added valid_right_added
    simp only [site33] at site_equal_added ⊢
    split_ifs at site_equal_added <;> simp_all <;> omega
  | c1Salts =>
    rcases salt_site_key68 0 0 i j site_equal_added with same_added | binding_added
    · exact Or.inl same_added.2
    · exact Or.inr binding_added
  | c2Salts =>
    rcases salt_site_key68 1 1 i j site_equal_added with same_added | binding_added
    · exact Or.inl same_added.2
    · exact Or.inr binding_added
  | prefixTranscript => exact Or.inl (prefix_site_injective68 site_equal_added)
  | arithmetic =>
    have parts_added := Site33.semantic.inj site_equal_added
    exact Or.inl (by omega)
  | opening => exact opening_site_key68 i j site_equal_added

/-- Complete pure block/ordinal inversion, with native validity still to be
supplied. This replaces the failed unsplit 144-case attempt. -/
theorem site_key68 (b c : Block33) (i j : Nat)
    (valid_left_added : ValidOrdinal68 b i) (valid_right_added : ValidOrdinal68 c j)
    (site_equal_added : site33 b i = site33 c j) :
    (b = c ∧ i = j) ∨ site33 b i = .poolBinding := by
  by_cases binding_added : site33 b i = .poolBinding
  · exact Or.inr binding_added
  · have nonbinding_right_added : site33 c j ≠ .poolBinding := by rwa [← site_equal_added]
    have block_equal_added : b = c := by
      rw [← blockOfSite_correct68 b i valid_left_added binding_added,
        site_equal_added,blockOfSite_correct68 c j valid_right_added nonbinding_right_added]
    subst c
    rcases within_block_site68 b i j valid_left_added valid_right_added site_equal_added with same_added | impossible_added
    · exact Or.inl ⟨rfl,same_added⟩
    · exact False.elim (binding_added impossible_added)

#print axioms prefix_row_bound68
#print axioms blockOfSite_correct68
#print axioms within_block_site68
#print axioms site_key68
end PTOP.AspisPrivacyCertificate62
