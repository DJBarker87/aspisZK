import AspisPrivacyCertificate63_68e

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Pure ordinal conditions; the native supplier is a separate obligation.
The prefix bound ends at semantic row fourteen, before arithmetic rows. -/
def ValidOrdinal68 (b : Block33) (i : Nat) : Prop := match b with
  | .statement | .precommit | .maskSeed | .dSeed => i = 0
  | .sourceBinding => i < 2
  | .prefixTranscript => i < 4*2^18+44
  | _ => True

/-- Pure salt-key inversion. The only repeated branch is pool binding. -/
theorem salt_site_key68 (tree other i j : Nat)
    (site_equal_added : saltSite33 tree i = saltSite33 other j) :
    (tree = other ∧ i = j) ∨ saltSite33 tree i = .poolBinding := by
  unfold saltSite33 at site_equal_added ⊢
  split_ifs at site_equal_added <;> simp_all <;> omega

/-- Leaf/internal numbering retains tree and ordinal. -/
theorem tree_site_key68 (tree other i j : Nat)
    (site_equal_added : treeSite33 tree i = treeSite33 other j) : tree = other ∧ i = j := by
  unfold treeSite33 at site_equal_added
  split_ifs at site_equal_added <;> simp_all <;> omega

/-- Prefix ordinals have no structural duplication. -/
theorem prefix_site_injective68 : Function.Injective prefixSite33 := by
  intro i j site_equal_added
  unfold prefixSite33 treeSite33 at site_equal_added
  (repeat' split_ifs at site_equal_added) <;> simp_all <;> omega

/-- Opening ordinals duplicate only their even salt-loop binding reads. -/
theorem opening_site_key68 (i j : Nat)
    (site_equal_added : openingSite33 i = openingSite33 j) :
    i = j ∨ openingSite33 i = .poolBinding := by
  unfold openingSite33 saltSite33 treeSite33 at site_equal_added ⊢
  (repeat' split_ifs at site_equal_added) <;> simp_all <;> omega

#print axioms salt_site_key68
#print axioms tree_site_key68
#print axioms prefix_site_injective68
#print axioms opening_site_key68
end PTOP.AspisPrivacyCertificate62
