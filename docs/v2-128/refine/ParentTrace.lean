import JoinedOpenings
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

theorem into_cons {H : Bytes → Block} (h : SHA H) {α : Type} (s : SolanaDigest)
    (p : Parts) (o : Block) (f : Block → Plan α) (b : α) (k : Bytes) (ks : List Bytes) :
    Returns H (askInto s p o >>= f) b (k :: ks) ↔
      keyBytes p = k ∧ Returns H (f (H (keyBytes p))) b ks := by
  have call : Returns H (askInto s p o) (H (keyBytes p)) [keyBytes p] :=
    ⟨h p,identify_calls (askDigest s p) H _ (.ok (H (keyBytes p))) 0 (fun _ _ => rfl)⟩
  constructor
  · intro run
    obtain ⟨ts,rest,eq⟩ := take_call h call run
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    exact ⟨rfl,rest⟩
  · rintro ⟨rfl,rest⟩
    exact returns_seq h call rest

theorem plan_lift_ok {α : Type} (x : α) :
    (monadLift (Result.ok x) : Plan α) = pure x := rfl

#print axioms into_cons
#print axioms plan_lift_ok
end
end V2.Refine
