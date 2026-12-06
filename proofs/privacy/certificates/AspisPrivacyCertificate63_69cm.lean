import AspisPrivacyCertificate63_69cl
import AspisPrivacyCertificate63_69ba
import AspisPrivacyCertificate63_69y

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- The full nonce-selection component is class invariant on ALL distinct-key
native branches. All reach, entropy, publication and hiddenness suppliers
are applied. ADDED facts are precheck, both distinctness facts and class
equality; no stability, Good or complementary-coordinate premise remains. -/
theorem nonce_same_class69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (precheck_added : publicPrecheck21 s0 = true)
    (left_distinct_added : NonceDistinct65 (jointCoins62 u))
    (right_distinct_added : NonceDistinct65 (jointCoins62 v))
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v) :
    ∀ k : Fin 8, Sum.inr (k,CoinField50.nonce) ∈ commonInventory69 s0 store publish0 x u ↔
      Sum.inr (k,CoinField50.nonce) ∈ commonInventory69 s0 store publish0 x v := by
  intro k
  rw [nonce_iff_live_unpublished69 s0 store publish0 x u k precheck_added left_distinct_added,
    nonce_iff_live_unpublished69 s0 store publish0 x v k precheck_added right_distinct_added]
  apply and_congr (native_live_same_class69 s0 store x u v k precheck_added class_added)
  constructor
  · intro notpublished_added p published_added
    obtain ⟨q,left_added⟩ := published_same_class69 s0 store x v u k p class_added.symm published_added
    exact notpublished_added q left_added
  · intro notpublished_added p published_added
    obtain ⟨q,right_added⟩ := published_same_class69 s0 store x u v k p class_added published_added
    exact notpublished_added q right_added

#print axioms nonce_same_class69
end PTOP.AspisPrivacyCertificate62
