import AspisPrivacyCertificate63_70av

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Every window value of an original salt read has the address-specific
salt-seed coin origin. No safety or value separation premise is required. -/
theorem salt_window_coin70 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (guard_added : sourcePublicCheck s.publicInput = true) (e : SourceEntry36s H s store)
    (tree : TreeFlavour36s) (i : Nat) (bound_added : i < 2^32) (w : State)
    (window_added : w ∈ windows56 s.publicInput.pubBytes.length
      (preludePointFrame36s (PreludePoint36s.salt e tree i bound_added)).address) :
    ∃ cn, CoinReadOrigin65 H s store
      (preludePointFrame36s (PreludePoint36s.salt e tree i bound_added)).address w cn := by
  rw [windows56_frame s.publicInput guard_added _ (prelude_point_operands36s H s store _)] at window_added
  have value_added : w = e.entry.sec.saltSeed := by
    simpa only [preludePointFrame36s,designated50,Option.toList_some,List.mem_singleton] using window_added
  subst w
  have range_added : e.attempt < 8 := by
    have := reached_range50 H s 8 0 store e.attempt e.target e.reached
    omega
  obtain ⟨fill,chosen,_,_,_⟩ := getSecrets_exact_fill65 (s.data e.attempt).coins
    (s.data e.attempt).available e.entry.sec e.entry.secrets
  exact ⟨_,CoinReadOrigin65.salt e range_added tree i bound_added fill chosen⟩

/-- Every window value of the opening's binding reread has its actual
nonce coin origin, including the repeated native binding address. -/
theorem binding_window_coin70 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (guard_added : sourcePublicCheck s.publicInput = true) (e : SourceEntry36s H s store) (w : State)
    (window_added : w ∈ windows56 s.publicInput.pubBytes.length
      (preludePointFrame36s (PreludePoint36s.poolBinding e)).address) :
    ∃ cn, CoinReadOrigin65 H s store (preludePointFrame36s (PreludePoint36s.poolBinding e)).address w cn := by
  rw [windows56_frame s.publicInput guard_added _ (prelude_point_operands36s H s store _)] at window_added
  have value_added : w = e.entry.sec.nonce := by
    simpa only [preludePointFrame36s,bindingFrame,entryContext35,PTOP.ComposeObligations26P.preludeContext26,designated50,Option.toList_some,List.mem_singleton] using window_added
  subst w
  have range_added : e.attempt < 8 := by
    have := reached_range50 H s 8 0 store e.attempt e.target e.reached
    omega
  exact ⟨_,CoinReadOrigin65.binding e range_added⟩

#print axioms salt_window_coin70
#print axioms binding_window_coin70
end PTOP.AspisPrivacyCertificate62
