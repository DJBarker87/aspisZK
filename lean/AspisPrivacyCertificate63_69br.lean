import AspisPrivacyCertificate63_69bo
import AspisPrivacyCertificate63_69bq

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- The fill-selection component of compatibility on ALL nonpublishing
same-class endpoints. Good, distinctness and complementary-coordinate
agreement are unnecessary here. All material-entry/selection suppliers are applied;
ADDED facts are precheck, class equality and left native nonpublication. -/
theorem nonpublished_fill_same_class69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (precheck_added : publicPrecheck21 s0 = true)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (nonpublished_added : ∀ j p, (eval (nativeHash68 s0 store x u)
      (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome ≠ .published j p) :
    ∀ k : Fin 8, Sum.inr (k,CoinField50.root 0) ∈ commonInventory69 s0 store publish0 x u ↔
      Sum.inr (k,CoinField50.root 0) ∈ commonInventory69 s0 store publish0 x v := by
  have right_nonpublished_added := nonpublished_same_class69 s0 store x u v class_added nonpublished_added
  intro k
  rw [nonpublished_fill_iff_material69 s0 store publish0 x u k precheck_added nonpublished_added,
    nonpublished_fill_iff_material69 s0 store publish0 x v k precheck_added right_nonpublished_added]
  exact native_material_same_class69 s0 store x u v k precheck_added class_added

#print axioms nonpublished_fill_same_class69
end PTOP.AspisPrivacyCertificate62
