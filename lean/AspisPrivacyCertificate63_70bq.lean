import AspisPrivacyCertificate63_70bm

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- Every address in the exact carried publishing replay is nonhidden.
Only the literal pair membership is a local attachment; Good and global
stability are not required. -/
theorem published_replay_not_hidden70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (k : Fin 8) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub)
    (e : Bytes × State)
    (replay_added : e ∈ replayLogX s0.publicInput pub s0.variant
      (nativeHash68 s0 store x u s0.publicInput.pubBytes) (u (.inr (k,.nonce)))
      (nativeReader62 (nativeHistory68 s0 store x u) k.val)
      (nativeReader62 (nativeHistory68 s0 store x u) k.val)) :
    ¬hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) e.1 := by
  intro hidden_added
  have absent_added := hidden_added.2.2
  rw [sim_published_replay69 s0 store publish0 x u k pub published_added] at absent_added
  exact absent_added e replay_added rfl

#print axioms published_replay_not_hidden70
end PTOP.AspisPrivacyCertificate62
