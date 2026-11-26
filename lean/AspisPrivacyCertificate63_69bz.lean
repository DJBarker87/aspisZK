import AspisPrivacyCertificate63_69by
import AspisPrivacyCertificate63_69bo

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Exact fill selection on ALL native branches: precisely reached material
entries. The only ADDED fact is public precheck. -/
theorem fill_iff_material69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (k : Fin 8) (precheck_added : publicPrecheck21 s0 = true) :
    Sum.inr (k,CoinField50.root 0) ∈ commonInventory69 s0 store publish0 x u ↔
      ∃ target, Reached35 (nativeHash68 s0 store x u)
        (withCoins50 s0 (jointCoins62 u)) 8 0 store k.val target ∧
        Nonempty (MaterialEntry35 (nativeHash68 s0 store x u)
          (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k.val target) s0.publicInput) := by
  constructor
  · exact common_fill_material69 s0 store publish0 x u k
  · rintro ⟨target,reached_added,⟨entry_added⟩⟩
    exact hidden_root_fill_selected69 s0 store publish0 x u k target
      (Bool.and_eq_true_iff.mp precheck_added).2 reached_added entry_added
      (reached_root_hidden69 s0 store publish0 x u k target precheck_added reached_added entry_added)

/-- The full non-nonce fill component is class invariant on ALL native
branches. The ADDED facts are precheck and class equality; Good and
complementary-coordinate agreement are unnecessary. -/
theorem fill_same_class69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (precheck_added : publicPrecheck21 s0 = true)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v) :
    ∀ k : Fin 8, Sum.inr (k,CoinField50.root 0) ∈ commonInventory69 s0 store publish0 x u ↔
      Sum.inr (k,CoinField50.root 0) ∈ commonInventory69 s0 store publish0 x v := by
  intro k
  rw [fill_iff_material69 s0 store publish0 x u k precheck_added,
    fill_iff_material69 s0 store publish0 x v k precheck_added]
  exact native_material_same_class69 s0 store x u v k precheck_added class_added

#print axioms fill_iff_material69
#print axioms fill_same_class69
end PTOP.AspisPrivacyCertificate62
