import AspisPrivacyCertificate63_64u

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisRR.Round150.StableSelection
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Full-cylinder form of the actual same-class stability obligation. -/
theorem stable_rest64 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57)
    (ext : (↥(AD57 s0 store) → State) → GuardedClass21 s0 → (J57 → State) → Finset J57)
    (stable_added : StableRemaining62 s0 store actual ext)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (rest_added : ∀ j, j ∉ actual x u → v j = u j) : actual x v = actual x u := by
  rw [← stable_added.2 x v, ← class_added]
  exact (cylinder_stable _ (stable_added.1 x (classMap62 s0 store x u)) u v
    (by simpa only [stable_added.2] using rest_added)).trans (stable_added.2 x u)

/-- A nonzero replacement preserving the original nonce preserves successful
entropy, regardless of which other selected coins were used. This is the
pure core needed before testing any alternative stable inventory. -/
theorem patch_entropy64 {C D : Type} (s0 : CallInputs21 C D)
    (u : J57 → State) (selected : Finset J57) (z : State) (sec : Secrets)
    (nonzero_added : nonzero z)
    (nonce_rest_added : Sum.inr (0,CoinField50.nonce) ∉ selected)
    (entropy_added : getSecrets (coinsOf50 (jointCoins62 u) 0) (s0.data 0).available = .ok sec) :
    ∃ sec', getSecrets (coinsOf50 (jointCoins62 (patch u selected (fun _ => z))) 0)
        (s0.data 0).available = .ok sec' ∧ sec'.nonce = sec.nonce := by
  apply getSecrets_preserve_usable64 _ _ _ sec entropy_added
  · simp only [coinsOf50,jointCoins62,patch,if_neg nonce_rest_added]
  · intro i usable_added
    constructor
    · by_cases member_added : Sum.inr (0,CoinField50.root i) ∈ selected
      · simpa only [coinsOf50,jointCoins62,patch,if_pos member_added] using nonzero_added
      · simpa only [coinsOf50,jointCoins62,patch,if_neg member_added] using usable_added.1
    · by_cases member_added : Sum.inr (0,CoinField50.saltSeed i) ∈ selected
      · simpa only [coinsOf50,jointCoins62,patch,if_pos member_added] using nonzero_added
      · simpa only [coinsOf50,jointCoins62,patch,if_neg member_added] using usable_added.2

#print axioms stable_rest64
#print axioms patch_entropy64
end PTOP.AspisPrivacyCertificate62
