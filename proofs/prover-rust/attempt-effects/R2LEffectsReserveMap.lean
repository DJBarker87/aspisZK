import R2LEffectsOpenMap

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Map only the returned store, leaving the complete source outcome intact. -/
def storeResultMap {S T A : Type} (f : S → T) (out : Result (A × S)) : Result (A × T) := do
  let (a,s) ← out
  ok (a,f s)

/-- A generic bind congruence keeps opaque arithmetic callbacks symbolic. -/
theorem effect_bind_congr {A B : Type} (out : Result A) (f g : A → Result B)
    (eq : ∀ a, f a = g a) : Aeneas.Std.bind out f = Aeneas.Std.bind out g := by
  exact congrArg (fun k => Aeneas.Std.bind out k) (funext eq)

/-- Every reserve-and-build path is natural in the store callback, including
context rejection, failed reservation, mask errors and outer outcomes. -/
theorem forest_reservation_map {H S T : Type} (digest : aspis_core.digest.Digest32 H)
    (source : StateOnlyMaskNonceStore S) (target : StateOnlyMaskNonceStore T) (f : S → T)
    (law : ∀ s d n, target.reserve (f s) d n = storeResultMap f (source.reserve s d n))
    (secret : StateOnlyAttemptSecrets) (hash : H) (binding : Array U8 32#usize)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext) (initial : S) :
    StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
      digest target secret hash binding context (f initial) =
    storeResultMap f (StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
      digest source secret hash binding context initial) := by
  simp only [StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest,
    law,storeResultMap,bind_tc_eq,Std.bind_assoc]
  apply effect_bind_congr
  intro guard
  cases guard <;> simp only [Bool.false_eq_true,Bool.true_eq,ite_false,ite_true,bind_ok,Aeneas.Std.uncurry]
  split <;> try simp only [bind_ok,Aeneas.Std.uncurry]
  split <;> try simp only [bind_ok,Aeneas.Std.uncurry]
  repeat' (first
    | (apply effect_bind_congr; intro x)
    | (simp only [Aeneas.Std.uncurry,bind_ok,Std.bind_assoc])
    | split
    | rfl)

#print axioms effect_bind_congr
#print axioms forest_reservation_map
end PTOP.R2L
end
