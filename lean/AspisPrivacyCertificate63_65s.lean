import AspisPrivacyCertificate63_65a

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate55gP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Bind the natural nonce-distinct predicate to the existing Distinct55.
No assumption that an arbitrary parameter Dc equals this set is introduced. -/
theorem nonceDistinct_binding65 (c : PC50) :
    NonceDistinct65 c ↔ Distinct55 (_root_.Equiv.refl PC50)
      ((Finset.univ : Finset CoinCoord50).filter nonceKey63) c := by
  constructor
  · intro h i hi j hj different_added
    obtain ⟨i,fi⟩ := i
    obtain ⟨j,fj⟩ := j
    have hfi : fi = .nonce := (Finset.mem_filter.mp hi).2
    have hfj : fj = .nonce := (Finset.mem_filter.mp hj).2
    subst fi; subst fj
    exact h i j (fun same_added => different_added (by rw [same_added]))
  · intro h i j different_added
    exact h (i,.nonce) (by simp [nonceKey63]) (j,.nonce) (by simp [nonceKey63])
      (fun same_added => different_added (congrArg Prod.fst same_added))

/-- Necessary update identity for any Good stable extension. Both endpoint
Good conditions and the class identity are explicitly named ADDED. -/
theorem stable_good_update65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57)
    (ext : (↥(AD57 s0 store) → State) → GuardedClass21 s0 → (J57 → State) → Finset J57)
    (stable_good_added : StableGood65 s0 store publish0 Dc actual ext)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (j : J57) (z : State)
    (good_u_added : Good65 s0 store publish0 Dc x u)
    (good_v_added : Good65 s0 store publish0 Dc x (Function.update u j z))
    (selected_added : j ∈ actual x u)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x (Function.update u j z)) :
    actual x (Function.update u j z) = actual x u := by
  have mem : j ∈ ext x (classMap62 s0 store x u) u := by
    rw [stable_good_added.2 x u good_u_added]
    exact selected_added
  have update := stable_good_added.1 x (classMap62 s0 store x u) u j mem z
  rw [class_added] at update
  rw [stable_good_added.2 x _ good_v_added] at update
  rw [← class_added,stable_good_added.2 x u good_u_added] at update
  exact update

#print axioms nonceDistinct_binding65
#print axioms stable_good_update65
end PTOP.AspisPrivacyCertificate62
