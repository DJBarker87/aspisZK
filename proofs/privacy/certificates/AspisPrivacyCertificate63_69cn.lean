import AspisPrivacyCertificate63_69cm
import AspisPrivacyCertificate63_69bz

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Every coin coordinate of the fixed inventory is class invariant on all
distinct-key native branches. ADDED facts are public precheck, both
nonce-distinctness facts and actual class equality. Tape-selection invariance
and global compatibility are not asserted by this coin-component supplier. -/
theorem coin_same_class69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (precheck_added : publicPrecheck21 s0 = true)
    (left_distinct_added : NonceDistinct65 (jointCoins62 u))
    (right_distinct_added : NonceDistinct65 (jointCoins62 v))
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v) :
    ∀ cn : CoinCoord50, Sum.inr cn ∈ commonInventory69 s0 store publish0 x u ↔
      Sum.inr cn ∈ commonInventory69 s0 store publish0 x v := by
  rintro ⟨k,field⟩
  cases field with
  | nonce =>
    exact nonce_same_class69 s0 store publish0 x u v precheck_added
      left_distinct_added right_distinct_added class_added k
  | root i =>
    simpa only [commonInventory69,taggedClosedInventory65,closed_root69] using
      fill_same_class69 s0 store publish0 x u v precheck_added class_added k
  | saltSeed i =>
    simpa only [commonInventory69,taggedClosedInventory65,closed_salt69,closed_root69] using
      fill_same_class69 s0 store publish0 x u v precheck_added class_added k

#print axioms coin_same_class69
end PTOP.AspisPrivacyCertificate62
