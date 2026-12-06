import AspisSemBTensorLoop
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open Aeneas.Data.Coinductive

unseal Result in
/-- A total library specification entails an actual successful Result. The
Rust-effect WP rejects every failure effect; this is a proof, not a contract. -/
theorem semB_result_success {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ v, m=.ok v ∧ p v := by
  exact DWP.induction (P := fun m _ => ∃ v, m=ITree.ret v ∧ p v)
    (fun v _ hp => ⟨v,rfl,hp⟩)
    (fun e _ _ he => by cases e; exact False.elim he) h

#check semB_result_success
#print axioms semB_result_success
end AspisRefine.Semantic
