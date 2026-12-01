import CarrierTransport
import AspisPrivacyCertificate56bP
noncomputable section
open Classical
namespace PTOP.PrivacyGame.Chain.Carrier
open PTOP.AspisPrivacyCertificate56bP
variable {A U B Z V : Type} [Fintype A] [Fintype U] [Fintype B] [Nonempty B]
  [Fintype Z] [Fintype V]
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false

theorem b1_lift (e : A → U) (he : Function.Injective e) (f : Z → V)
    (S : Finset A) {n : Nat} (p : Tree A B Z n)
    (mark : Z → A → Prop) (detA : Z → A → Option B) (detU : V → U → Option B)
    (cf : (↥S → B) → (Fin n → B) → Prop)
    (localB1 : B1cf56 S p mark detA cf)
    (inside : ∀ o a, detU (f o) (e a) = detA o a)
    (supported : ∀ sigma u, cf (pullShared e S sigma) u → ∀ x b,
      detU (f (fresh S p (fun _ => none) u (pullShared e S sigma)).output) x = some b →
      ∃ a, e a = x) :
    B1cf56 (S.image e) (lift e f p) (fun o x => ∃ b, detU o x = some b) detU
      (fun sigma u => cf (pullShared e S sigma) u) := by
  intro sigma u hcf x b hd
  have run := fresh_lift e he f S p (fun _ => none) u sigma
  rw [push_none] at run
  rw [run] at hd ⊢
  change detU (f _) x = some b at hd
  obtain ⟨a,rfl⟩ := supported sigma u hcf x b hd
  refine ⟨⟨b,hd⟩,?_⟩
  change pushCache e _ (e a) = some b
  rw [push_apply e he]
  rw [inside] at hd
  exact (localB1 _ u hcf a b hd).2

#print axioms b1_lift
end PTOP.PrivacyGame.Chain.Carrier
